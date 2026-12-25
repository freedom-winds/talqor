//! Direct Cranelift lowering from verified `LowModule` / `LowFunction` (Milestone 3C).
//!
//! Consumes `LowModule` directly (zero `MirFunction` fallback, zero `StackStructAnalysis`,
//! zero `emit_arc_cleanup`, zero Cranelift `Variable` SSA reconstruction):
//! - `LowBlock.params` lower directly to Cranelift block parameters in Reverse Post-Order.
//! - `LowStackSlot` / `LowOp::StackSlotAddr` / `LowOp::ReleaseStackSlot` lower directly to
//!   prologue-allocated 8-byte-aligned `StackSlot`s.
//! - `LowOp::ArcRelease` lowers directly to pure-acyclic decref under `CycleCollectorMode::Sscc`
//!   (zero `+16 vtable_ptr` / `+40 flags` load, avoiding bit-4 alias) or purple-safe fast-dec
//!   under `BrFixed` / `BrAdaptive`.
//! - Non-witnessed `acyclic_store_site`s emit inline-guarded SSCC store barriers under
//!   `CycleCollectorMode::Sscc` (and zero instructions under `BrFixed` / `BrAdaptive`), plus
//!   optional `--sscc-compress-scc` old-value guards and `--sscc-diag-cycles` `.rodata`
//!   `TalqorWitnessSiteDesc` tables.

use std::collections::{HashMap, HashSet};

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::types::{F64, I64};
use cranelift_codegen::ir::{
    AbiParam, Block, BlockArg, FuncRef, GlobalValue, InstBuilder, MemFlags, StackSlot,
    StackSlotData, StackSlotKind, TrapCode, Type, Value,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{DataDescription, DataId, FuncId, Linkage, Module};

use crate::hir::TyKind;
use crate::mir::low::{
    LowBlock, LowBlockParam, LowCallee, LowEffectKind, LowFunction, LowInstruction, LowModule,
    LowOp, LowOperand, LowOperandKind, LowPointerKind, LowPrintKind, LowScalarKind, LowScalarType,
    LowStackSlot, LowTerminator, LowType, LowValueDefinition, LowValueId, LowWitnessSiteDesc,
    SsccCompileStats, TaskOp, TextOp,
};
use crate::mir::{BlockId, MirTypeLayout};
use crate::runtime;

use super::{
    backend_runtime_fast_path, coerce_cl, emit_binary, emit_buffer_load_unchecked,
    emit_buffer_push_unchecked, emit_clif_ptr_load, emit_clif_ptr_store,
    emit_clif_retain_if_nonnull, emit_clif_stack_load, emit_clif_stack_store,
    emit_clif_typed_list_bounds_check, emit_clif_typed_list_elem_ptr, emit_guarded_list_i64_load,
    emit_guarded_vector_load, emit_nullable_i64_header_load, emit_unary,
    emit_unchecked_vector_load, jump_with_value, BackendRuntimeFastPath, TypedBufferElement,
    TALQOR_CONTAINER_LEN_OFFSET, TALQOR_LIST_DATA_PTR_OFFSET, TALQOR_LIST_FLAGS_OFFSET,
    TALQOR_OBJ_VTABLE_PTR_OFFSET,
};

/// Extra Milestone 3C SSCC codegen toggles (threaded from `CodegenRuntimeConfig` in 3C).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct LowSsccCodegenFlags {
    pub compress_scc: bool,
    pub diag_cycles: bool,
    pub site_profile: bool,
    pub hazard_shadow: bool,
}

/// Module-level deduplicated `.rodata` UTF-8 string bytes and writable 8-byte lazy caches
/// for `LowOp::ImmortalStringLiteral` (matching `low_llvm.rs:emit_global_str_lit`).
#[derive(Default)]
pub(super) struct LowClifStringPool {
    bytes_by_text: HashMap<String, DataId>,
    immortal_cache_by_text: HashMap<String, DataId>,
}

impl LowClifStringPool {
    fn intern_bytes<M: Module>(&mut self, module: &mut M, text: &str) -> Result<DataId, String> {
        if let Some(&id) = self.bytes_by_text.get(text) {
            return Ok(id);
        }
        let sym = format!("__talqor_str_lit_{}", self.bytes_by_text.len());
        let id = module
            .declare_data(&sym, Linkage::Local, false, false)
            .map_err(|e| format!("declare string literal {}: {}", sym, e))?;
        let mut dd = DataDescription::new();
        dd.set_align(1);
        // Always emit at least 1 byte (`[0u8]` for empty `""`) so the pointer is non-null
        // (`talqor_str_lit_immortal` returns NULL when `ptr.is_null()`).
        let payload = if text.is_empty() {
            vec![0u8]
        } else {
            text.as_bytes().to_vec()
        };
        dd.define(payload.into_boxed_slice());
        module
            .define_data(id, &dd)
            .map_err(|e| format!("define string literal {}: {}", sym, e))?;
        self.bytes_by_text.insert(text.to_string(), id);
        Ok(id)
    }

    fn intern_immortal_cache<M: Module>(
        &mut self,
        module: &mut M,
        text: &str,
    ) -> Result<DataId, String> {
        if let Some(&id) = self.immortal_cache_by_text.get(text) {
            return Ok(id);
        }
        let sym = format!(
            "__talqor_immortal_str_cache_{}",
            self.immortal_cache_by_text.len()
        );
        let id = module
            .declare_data(&sym, Linkage::Local, true, false)
            .map_err(|e| format!("declare immortal string cache {}: {}", sym, e))?;
        let mut dd = DataDescription::new();
        dd.set_align(8);
        dd.define_zeroinit(8);
        module
            .define_data(id, &dd)
            .map_err(|e| format!("define immortal string cache {}: {}", sym, e))?;
        self.immortal_cache_by_text.insert(text.to_string(), id);
        Ok(id)
    }
}

/// Map `LowType` to Cranelift's 64-bit physical value type (`F64` or `I64`).
#[inline]
pub(super) fn low_ty_to_cl(ty: LowType) -> Type {
    match ty {
        LowType::Scalar(LowScalarType::F64) => F64,
        LowType::Scalar(LowScalarType::I1 | LowScalarType::I64)
        | LowType::Void
        | LowType::Unit
        | LowType::Pointer(_) => I64,
    }
}

/// Declare a read-only `.rodata` `TalqorWitnessSiteDesc` table (`64 B` `#[repr(C)]` entries)
/// for `--sscc-diag-cycles` registration at `__talqor_main` entry.
pub(super) fn declare_witness_site_table<M: Module>(
    module: &mut M,
    sites: &[LowWitnessSiteDesc],
) -> Result<Option<(DataId, usize)>, String> {
    if sites.is_empty() {
        return Ok(None);
    }
    const DESC_BYTES: usize = 64;
    let mut table_bytes = vec![0u8; sites.len() * DESC_BYTES];
    let mut string_ids: HashMap<String, DataId> = HashMap::new();
    let mut relocs: Vec<(u32, DataId)> = Vec::new();
    let mut intern_str = |module: &mut M, text: &str| -> Result<Option<(DataId, usize)>, String> {
        if text.is_empty() {
            return Ok(None);
        }
        if let Some(&id) = string_ids.get(text) {
            return Ok(Some((id, text.len())));
        }
        let sym = format!("__talqor_sscc_site_str_{}", string_ids.len());
        let id = module
            .declare_data(&sym, Linkage::Local, false, false)
            .map_err(|e| format!("declare witness site string {}: {}", sym, e))?;
        let mut dd = DataDescription::new();
        dd.set_align(1);
        dd.define(text.as_bytes().to_vec().into_boxed_slice());
        module
            .define_data(id, &dd)
            .map_err(|e| format!("define witness site string {}: {}", sym, e))?;
        string_ids.insert(text.to_string(), id);
        Ok(Some((id, text.len())))
    };

    for (idx, site) in sites.iter().enumerate() {
        let base = idx * DESC_BYTES;
        let owner = site.owner_type.as_deref().unwrap_or("");
        if let Some((did, len)) = intern_str(module, owner)? {
            relocs.push((base as u32, did));
            table_bytes[base + 8..base + 16].copy_from_slice(&(len as u64).to_ne_bytes());
        }
        if let Some((did, len)) = intern_str(module, &site.field_or_op)? {
            relocs.push(((base + 16) as u32, did));
            table_bytes[base + 24..base + 32].copy_from_slice(&(len as u64).to_ne_bytes());
        }
        if let Some((did, len)) = intern_str(module, &site.file)? {
            relocs.push(((base + 32) as u32, did));
            table_bytes[base + 40..base + 48].copy_from_slice(&(len as u64).to_ne_bytes());
        }
        table_bytes[base + 48..base + 52].copy_from_slice(&site.line.to_ne_bytes());
        table_bytes[base + 52..base + 56].copy_from_slice(&site.col.to_ne_bytes());
        table_bytes[base + 56] = if site.suggest_weak { 1 } else { 0 };
    }

    let table_id = module
        .declare_data("__talqor_sscc_witness_sites", Linkage::Local, false, false)
        .map_err(|e| format!("declare witness site table: {}", e))?;
    let mut table_desc = DataDescription::new();
    table_desc.set_align(8);
    table_desc.define(table_bytes.into_boxed_slice());
    for (offset, target_id) in relocs {
        let gv = module.declare_data_in_data(target_id, &mut table_desc);
        table_desc.write_data_addr(offset, gv, 0);
    }
    module
        .define_data(table_id, &table_desc)
        .map_err(|e| format!("define witness site table: {}", e))?;
    Ok(Some((table_id, sites.len())))
}

/// Declare a writable zero-initialized `[N x u64]` per-site counter buffer for
/// instrumentation-only `--sscc-site-profile`.
pub(super) fn declare_site_profile_table<M: Module>(
    module: &mut M,
    site_count: usize,
) -> Result<Option<(DataId, usize)>, String> {
    if site_count == 0 {
        return Ok(None);
    }
    let table_id = module
        .declare_data("__talqor_sscc_site_counts", Linkage::Local, true, false)
        .map_err(|e| format!("declare site profile table: {}", e))?;
    let mut desc = DataDescription::new();
    desc.set_align(8);
    desc.define_zeroinit(site_count.saturating_mul(8));
    module
        .define_data(table_id, &desc)
        .map_err(|e| format!("define site profile table: {}", e))?;
    Ok(Some((table_id, site_count)))
}

/// Declare a read-only `[N x u64]` table of static hazard site bitmasks for `--sscc-hazard-shadow`.
pub(super) fn declare_hazard_site_table<M: Module>(
    module: &mut M,
    flags: &[u64],
) -> Result<Option<(DataId, usize)>, String> {
    if flags.is_empty() {
        return Ok(None);
    }
    let mut bytes = Vec::with_capacity(flags.len().saturating_mul(8));
    for &f in flags {
        bytes.extend_from_slice(&f.to_ne_bytes());
    }
    let table_id = module
        .declare_data("__talqor_sscc_hazard_sites", Linkage::Local, false, false)
        .map_err(|e| format!("declare hazard site table: {}", e))?;
    let mut desc = DataDescription::new();
    desc.set_align(8);
    desc.define(bytes.into_boxed_slice());
    module
        .define_data(table_id, &desc)
        .map_err(|e| format!("define hazard site table: {}", e))?;
    Ok(Some((table_id, flags.len())))
}

/// Declare a user `LowFunction` in a Cranelift `Module`.
pub(super) fn declare_low_function<M: Module>(
    module: &mut M,
    func: &LowFunction,
) -> Result<FuncId, String> {
    let mut sig = module.make_signature();
    for &param_ty in &func.signature.params {
        sig.params.push(AbiParam::new(low_ty_to_cl(param_ty)));
    }
    if func.signature.return_ty != LowType::Void {
        sig.returns
            .push(AbiParam::new(low_ty_to_cl(func.signature.return_ty)));
    }
    let linkage = if func.name == "__talqor_main" {
        Linkage::Export
    } else {
        Linkage::Local
    };
    module
        .declare_function(&func.name, linkage, &sig)
        .map_err(|e| format!("declare low function '{}': {}", func.name, e))
}

/// Compile one verified `LowFunction` directly to Cranelift IR and define it in `module`.
#[allow(clippy::too_many_arguments)]
pub(super) fn define_low_function<M: Module>(
    module: &mut M,
    func: &LowFunction,
    low_mod: &LowModule,
    func_id: FuncId,
    compiled_funcs: &HashMap<String, FuncId>,
    runtime_funcs: &HashMap<String, FuncId>,
    type_meta: &HashMap<i64, DataId>,
    string_pool: &mut LowClifStringPool,
    witness_site_table: Option<(DataId, usize)>,
    site_profile_table: Option<(DataId, usize)>,
    hazard_site_table: Option<(DataId, usize)>,
    is_jit: bool,
    codegen_cfg: crate::CodegenRuntimeConfig,
    sscc_flags: LowSsccCodegenFlags,
    sscc_compile_stats: SsccCompileStats,
) -> Result<(), String> {
    let mut ctx = module.make_context();
    for &param_ty in &func.signature.params {
        ctx.func
            .signature
            .params
            .push(AbiParam::new(low_ty_to_cl(param_ty)));
    }
    if func.signature.return_ty != LowType::Void {
        ctx.func
            .signature
            .returns
            .push(AbiParam::new(low_ty_to_cl(func.signature.return_ty)));
    }

    let mut fb_ctx = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);

    // Map dense BlockId -> index in func.blocks.
    let block_index_by_id: HashMap<BlockId, usize> = func
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect();

    // Allocate 8-byte-aligned stack slots for headerless value structs (`LowStackSlot`).
    let mut stack_slots: HashMap<u32, (StackSlot, LowStackSlot)> = HashMap::new();
    for &slot in &func.stack_slots {
        let ss = builder.create_sized_stack_slot(StackSlotData::new(
            StackSlotKind::ExplicitSlot,
            slot.aligned_bytes(),
            3,
        ));
        stack_slots.insert(slot.slot_id, (ss, slot));
    }

    // Allocate 8-byte-aligned stack buffers for non-escaping fixed-capacity scalar lists.
    let stack_list_plan =
        collect_stack_scalar_lists(func, low_mod, codegen_cfg.stack_scalar_lists);
    let mut stack_list_slots: Vec<StackSlot> = Vec::with_capacity(stack_list_plan.lists.len());
    for desc in &stack_list_plan.lists {
        let bytes = desc.total_bytes() as u32;
        let ss = builder.create_sized_stack_slot(StackSlotData::new(
            StackSlotKind::ExplicitSlot,
            bytes,
            3,
        ));
        stack_list_slots.push(ss);
    }

    // Compute Reverse Post-Order and backward liveness so unpruned dead `LowBlockParam`s
    // and dead pure instructions are omitted before Cranelift regalloc2 sees them.
    let rpo_indices = compute_low_rpo(&func.blocks, &block_index_by_id);
    let live_values = compute_live_values(func, &rpo_indices);

    // Create prologue and one Cranelift block per LowBlock, appending live native block params.
    let prologue = builder.create_block();
    let mut cl_blocks: Vec<Block> = Vec::with_capacity(func.blocks.len());
    for low_block in &func.blocks {
        let cl_bb = builder.create_block();
        for bp in &low_block.params {
            if live_values.contains(&bp.value) {
                builder.append_block_param(cl_bb, low_ty_to_cl(bp.ty));
            }
        }
        cl_blocks.push(cl_bb);
    }

    // Populate SSA value map indexed by LowValueId.
    let mut values: Vec<Option<Value>> = vec![None; func.values.len()];

    builder.append_block_params_for_function_params(prologue);
    builder.switch_to_block(prologue);

    let entry_params: Vec<Value> = builder.block_params(prologue).to_vec();
    for val_meta in &func.values {
        if let LowValueDefinition::Parameter { index } = val_meta.definition {
            if let Some(&param_val) = entry_params.get(index) {
                values[val_meta.id as usize] = Some(param_val);
            }
        }
    }

    // Bind live LowBlockParam Cranelift block parameters upfront so dominated uses resolve in O(1).
    for (b_idx, low_block) in func.blocks.iter().enumerate() {
        let bb_params: Vec<Value> = builder.block_params(cl_blocks[b_idx]).to_vec();
        let mut p_idx = 0usize;
        for bp in &low_block.params {
            if live_values.contains(&bp.value) {
                values[bp.value as usize] = Some(bb_params[p_idx]);
                p_idx += 1;
            }
        }
    }

    // Zero-store every 8-byte word of each stack struct slot ONCE in prologue.
    if !func.stack_slots.is_empty() {
        let zero_i64 = builder.ins().iconst(I64, 0);
        for slot in &func.stack_slots {
            let (ss, _) = stack_slots[&slot.slot_id];
            for word_idx in 0..slot.num_words() {
                builder
                    .ins()
                    .stack_store(zero_i64, ss, (word_idx * 8) as i32);
            }
        }
    }

    // Import all user + runtime functions and static data references.
    let mut func_refs: HashMap<String, FuncRef> = HashMap::new();
    for (name, &fid) in compiled_funcs {
        func_refs.insert(name.clone(), module.declare_func_in_func(fid, builder.func));
    }
    for (name, &fid) in runtime_funcs {
        func_refs.insert(name.clone(), module.declare_func_in_func(fid, builder.func));
    }
    let mut type_meta_gvs: HashMap<i64, GlobalValue> = HashMap::new();
    for (&type_id, &did) in type_meta {
        type_meta_gvs.insert(type_id, module.declare_data_in_func(did, builder.func));
    }

    let site_profile_gv: Option<(GlobalValue, usize)> = site_profile_table
        .map(|(did, count)| (module.declare_data_in_func(did, builder.func), count));

    // `__talqor_main` startup hooks (after AOT wrapper/JIT enabled counters & configured RT).
    if func.name == "__talqor_main" {
        if sscc_flags.diag_cycles {
            if let Some(&reg_ref) = func_refs.get("talqor_sscc_register_witness_sites") {
                if let Some((table_id, site_count)) = witness_site_table {
                    let gv = module.declare_data_in_func(table_id, builder.func);
                    let ptr = builder.ins().global_value(I64, gv);
                    let cnt = builder.ins().iconst(I64, site_count as i64);
                    builder.ins().call(reg_ref, &[ptr, cnt]);
                } else {
                    // Always clear any prior JIT module's witness-site table when `sites.is_empty()`.
                    let zero = builder.ins().iconst(I64, 0);
                    builder.ins().call(reg_ref, &[zero, zero]);
                }
            }
        }
        if sscc_flags.site_profile {
            if let Some(&reg_ref) = func_refs.get("talqor_sscc_register_site_profile") {
                if let Some((gv, site_count)) = site_profile_gv {
                    let ptr = builder.ins().global_value(I64, gv);
                    let cnt = builder.ins().iconst(I64, site_count as i64);
                    builder.ins().call(reg_ref, &[ptr, cnt]);
                } else {
                    let zero = builder.ins().iconst(I64, 0);
                    builder.ins().call(reg_ref, &[zero, zero]);
                }
            }
        }
        if sscc_flags.hazard_shadow {
            if let Some(&reg_ref) = func_refs.get("talqor_sscc_register_hazard_sites") {
                if let Some((table_id, site_count)) = hazard_site_table {
                    let gv = module.declare_data_in_func(table_id, builder.func);
                    let ptr = builder.ins().global_value(I64, gv);
                    let cnt = builder.ins().iconst(I64, site_count as i64);
                    builder.ins().call(reg_ref, &[ptr, cnt]);
                } else {
                    let zero = builder.ins().iconst(I64, 0);
                    builder.ins().call(reg_ref, &[zero, zero]);
                }
            }
        }
        if !codegen_cfg.inline_arc_fast_paths && sscc_compile_stats.total() > 0 {
            if let Some(&stats_ref) = func_refs.get("talqor_rt_record_sscc_compile_stats") {
                let clamp = |v: u64| v.min(i64::MAX as u64) as i64;
                let args = [
                    builder.ins().iconst(I64, clamp(sscc_compile_stats.emitted)),
                    builder
                        .ins()
                        .iconst(I64, clamp(sscc_compile_stats.eliminated_diffscc)),
                    builder
                        .ins()
                        .iconst(I64, clamp(sscc_compile_stats.eliminated_fresh)),
                    builder
                        .ins()
                        .iconst(I64, clamp(sscc_compile_stats.eliminated_unique)),
                    builder
                        .ins()
                        .iconst(I64, clamp(sscc_compile_stats.eliminated_leaf)),
                ];
                builder.ins().call(stats_ref, &args);
            }
        }
    }

    if !cl_blocks.is_empty() {
        builder.ins().jump(cl_blocks[0], &[]);
    } else if func.signature.return_ty == LowType::Void {
        builder.ins().return_(&[]);
    } else if low_ty_to_cl(func.signature.return_ty) == F64 {
        let z = builder.ins().f64const(0.0);
        builder.ins().return_(&[z]);
    } else {
        let z = builder.ins().iconst(I64, 0);
        builder.ins().return_(&[z]);
    }

    // Build reverse lookup for type layouts by type_id (for `ReleaseStackSlot`).
    let layout_by_id: HashMap<i64, &MirTypeLayout> = low_mod
        .type_layouts
        .values()
        .map(|l| (l.type_id, l))
        .collect();

    // Direct StackSlot provenance (`LowValueId -> slot_id`) and non-heap base provenance
    // (`StructSlot` / `Weak` / `StackSlotAddr` / `PtrOffset`, propagated across Copy + BlockParam).
    let direct_slot_of = collect_direct_stack_slot_values(func);
    let non_heap_base_values = collect_non_heap_base_values(func);

    let mut env = LowClifEnv {
        func,
        module,
        func_refs: &func_refs,
        type_meta_gvs: &type_meta_gvs,
        string_pool,
        local_data_gvs: HashMap::new(),
        live_values: &live_values,
        stack_slots: &stack_slots,
        stack_list_plan: &stack_list_plan,
        stack_list_slots: &stack_list_slots,
        direct_slot_of: &direct_slot_of,
        non_heap_base_values: &non_heap_base_values,
        layout_by_id: &layout_by_id,
        values: &mut values,
        is_jit,
        codegen_cfg,
        sscc_flags,
        site_profile_gv,
    };

    for b_idx in rpo_indices {
        let low_block = &func.blocks[b_idx];
        builder.switch_to_block(cl_blocks[b_idx]);

        for (inst_idx, inst) in low_block.instructions.iter().enumerate() {
            if !inst_is_must_keep(func, low_block.id, inst_idx, inst)
                && !env.live_values.contains(&inst.result)
            {
                continue;
            }
            let emitted = env.emit_low_op(
                &mut builder,
                low_block.id,
                inst_idx,
                inst.result,
                inst.ty,
                &inst.op,
            )?;
            let expected_ty = low_ty_to_cl(inst.ty);
            let coerced = coerce_cl(&mut builder, emitted, expected_ty);
            env.values[inst.result as usize] = Some(coerced);
        }

        // Emit terminator with native Cranelift block-param arguments.
        match &low_block.terminator {
            LowTerminator::Return(op) => {
                if func.signature.return_ty == LowType::Void {
                    builder.ins().return_(&[]);
                } else {
                    let expected = low_ty_to_cl(func.signature.return_ty);
                    let val = env.load_operand_as(&mut builder, op, expected);
                    builder.ins().return_(&[val]);
                }
            }
            LowTerminator::ReturnVoid => {
                builder.ins().return_(&[]);
            }
            LowTerminator::Goto(target_id) => {
                let target_idx = block_index_by_id[target_id];
                let edge_args =
                    env.collect_edge_args(&mut builder, low_block.id, &func.blocks[target_idx]);
                builder.ins().jump(cl_blocks[target_idx], &edge_args);
            }
            LowTerminator::Branch {
                cond,
                then_block,
                else_block,
            } => {
                let cond_val = env.load_operand_as(&mut builder, cond, I64);
                let then_idx = block_index_by_id[then_block];
                let else_idx = block_index_by_id[else_block];
                let then_args =
                    env.collect_edge_args(&mut builder, low_block.id, &func.blocks[then_idx]);
                let else_args =
                    env.collect_edge_args(&mut builder, low_block.id, &func.blocks[else_idx]);
                builder.ins().brif(
                    cond_val,
                    cl_blocks[then_idx],
                    &then_args,
                    cl_blocks[else_idx],
                    &else_args,
                );
            }
        }
    }

    builder.seal_all_blocks();
    builder.finalize();

    module
        .define_function(func_id, &mut ctx)
        .map_err(|e| format!("define low function '{}': {}", func.name, e))?;
    module.clear_context(&mut ctx);
    Ok(())
}

// ---------------------------------------------------------------------------
// Per-function Cranelift lowering environment
// ---------------------------------------------------------------------------

struct LowClifEnv<'a, M: Module> {
    func: &'a LowFunction,
    module: &'a mut M,
    func_refs: &'a HashMap<String, FuncRef>,
    type_meta_gvs: &'a HashMap<i64, GlobalValue>,
    string_pool: &'a mut LowClifStringPool,
    local_data_gvs: HashMap<DataId, GlobalValue>,
    live_values: &'a HashSet<LowValueId>,
    stack_slots: &'a HashMap<u32, (StackSlot, LowStackSlot)>,
    stack_list_plan: &'a StackScalarListPlan,
    stack_list_slots: &'a [StackSlot],
    direct_slot_of: &'a HashMap<LowValueId, u32>,
    non_heap_base_values: &'a HashSet<LowValueId>,
    layout_by_id: &'a HashMap<i64, &'a MirTypeLayout>,
    values: &'a mut [Option<Value>],
    is_jit: bool,
    codegen_cfg: crate::CodegenRuntimeConfig,
    sscc_flags: LowSsccCodegenFlags,
    site_profile_gv: Option<(GlobalValue, usize)>,
}

impl<'a, M: Module> LowClifEnv<'a, M> {
    fn load_operand(&self, builder: &mut FunctionBuilder, op: &LowOperand) -> Value {
        match op.kind {
            LowOperandKind::ConstInt(v) => builder.ins().iconst(I64, v),
            LowOperandKind::ConstFloat(v) => builder.ins().f64const(v),
            LowOperandKind::ConstBool(v) => builder.ins().iconst(I64, if v { 1 } else { 0 }),
            LowOperandKind::Value(vid) => {
                if let Some(val) = self.values[vid as usize] {
                    val
                } else {
                    match self.func.values[vid as usize].definition {
                        LowValueDefinition::ZeroInit => {
                            if low_ty_to_cl(self.func.values[vid as usize].ty) == F64 {
                                builder.ins().f64const(0.0)
                            } else {
                                builder.ins().iconst(I64, 0)
                            }
                        }
                        other => panic!(
                            "low_clif: use of unmaterialized value v{} ({:?}) in '{}'",
                            vid, other, self.func.name
                        ),
                    }
                }
            }
        }
    }

    fn load_operand_as(
        &self,
        builder: &mut FunctionBuilder,
        op: &LowOperand,
        expected: Type,
    ) -> Value {
        let v = self.load_operand(builder, op);
        coerce_cl(builder, v, expected)
    }

    fn collect_edge_args(
        &self,
        builder: &mut FunctionBuilder,
        pred_id: BlockId,
        target: &LowBlock,
    ) -> Vec<BlockArg> {
        let mut out = Vec::with_capacity(target.params.len());
        for bp in &target.params {
            if !self.live_values.contains(&bp.value) {
                continue;
            }
            let expected = low_ty_to_cl(bp.ty);
            let incoming_op = bp
                .incoming
                .iter()
                .find(|(p, _)| *p == pred_id)
                .map(|(_, op)| op)
                .unwrap_or_else(|| {
                    panic!(
                        "low_clif: missing incoming edge b{} -> b{} for block param v{}",
                        pred_id, target.id, bp.value
                    )
                });
            let val = self.load_operand_as(builder, incoming_op, expected);
            out.push(BlockArg::Value(val));
        }
        out
    }

    fn emit_low_op(
        &mut self,
        builder: &mut FunctionBuilder,
        block_id: BlockId,
        inst_idx: usize,
        result_vid: LowValueId,
        result_ty: LowType,
        op: &LowOp,
    ) -> Result<Value, String> {
        match op {
            LowOp::Copy(operand) => Ok(self.load_operand(builder, operand)),

            LowOp::Binary { op, left, right } => {
                let l = self.load_operand(builder, left);
                let r = self.load_operand(builder, right);
                let ty = if left.ty == LowType::F64 || right.ty == LowType::F64 {
                    TyKind::Float64
                } else {
                    TyKind::Int64
                };
                Ok(emit_binary(builder, *op, l, r, ty, self.func_refs))
            }

            LowOp::Unary { op, operand } => {
                let v = self.load_operand(builder, operand);
                let ty = if operand.ty == LowType::F64 {
                    TyKind::Float64
                } else {
                    TyKind::Int64
                };
                Ok(emit_unary(builder, *op, v, ty))
            }

            LowOp::Load {
                address,
                loaded_ty,
                ..
            } => {
                let addr = self.load_operand_as(builder, address, I64);
                let cl_ty = low_ty_to_cl(*loaded_ty);
                Ok(builder.ins().load(cl_ty, MemFlags::new(), addr, 0))
            }

            LowOp::Store {
                address,
                value,
                stored_ty,
                ..
            } => {
                let addr = self.load_operand_as(builder, address, I64);
                let cl_ty = low_ty_to_cl(*stored_ty);
                let val = self.load_operand_as(builder, value, cl_ty);
                builder.ins().store(MemFlags::new(), val, addr, 0);
                Ok(builder.ins().iconst(I64, 0))
            }

            LowOp::Guard { condition, .. } => {
                let cond = self.load_operand_as(builder, condition, I64);
                builder.ins().trapz(cond, TrapCode::unwrap_user(1));
                Ok(builder.ins().iconst(I64, 0))
            }

            LowOp::Assume { .. } => Ok(builder.ins().iconst(I64, 0)),

            LowOp::StackSlotAddr { slot_id } => {
                let &(ss, _) = self.stack_slots.get(slot_id).ok_or_else(|| {
                    format!("low_clif: unknown LowStackSlot {}", slot_id)
                })?;
                Ok(builder.ins().stack_addr(I64, ss, 0))
            }

            LowOp::ArcRelease { tag, value } => {
                if !is_const_zero_low(value) && !self.stack_list_plan.is_stack_list_operand(value) {
                    let ptr = self.load_operand_as(builder, value, I64);
                    let skip_purple_on_br = self.codegen_cfg.br_live_root_filter
                        && !self.codegen_cfg.cycle_collector.is_sscc_family()
                        && self
                            .func
                            .br_live_root_filtered_releases
                            .contains(&(block_id, inst_idx));
                    emit_low_clif_release_if_nonnull_filtered(
                        builder,
                        self.func_refs,
                        *tag,
                        ptr,
                        self.is_jit,
                        self.codegen_cfg,
                        skip_purple_on_br,
                    );
                }
                Ok(builder.ins().iconst(I64, 0))
            }

            LowOp::ReleaseStackSlot { slot_id } => {
                if let Some(&(ss, slot_desc)) = self.stack_slots.get(slot_id) {
                    if let Some(&layout) = self.layout_by_id.get(&slot_desc.type_id) {
                        for (byte_offset, tag_or_dyn) in layout.arc_and_dynamic_slot_byte_offsets()
                        {
                            let byte_offset = i64::try_from(byte_offset)
                                .expect("valid stack struct slot byte offset");
                            let is_dyn = tag_or_dyn == runtime::SLOT_TAG_DYNAMIC_PAYLOAD;
                            if !is_dyn && !runtime::is_arc_tag(tag_or_dyn) {
                                continue;
                            }
                            let inner_ptr = emit_clif_stack_load(
                                builder,
                                I64,
                                ss,
                                slot_desc.aligned_bytes(),
                                byte_offset,
                            );
                            if !is_dyn {
                                emit_low_clif_release_if_nonnull(
                                    builder,
                                    self.func_refs,
                                    tag_or_dyn,
                                    inner_ptr,
                                    self.is_jit,
                                    self.codegen_cfg,
                                );
                            } else {
                                let zero = builder.ins().iconst(I64, 0);
                                let nonnull =
                                    builder.ins().icmp(IntCC::NotEqual, inner_ptr, zero);
                                let rel_bb = builder.create_block();
                                let cont_bb = builder.create_block();
                                builder
                                    .ins()
                                    .brif(nonnull, rel_bb, &[], cont_bb, &[]);
                                builder.switch_to_block(rel_bb);
                                let dyn_tag = emit_clif_stack_load(
                                    builder,
                                    I64,
                                    ss,
                                    slot_desc.aligned_bytes(),
                                    byte_offset + 8,
                                );
                                let rel_ref = self.func_refs["talqor_arc_release"];
                                builder.ins().call(rel_ref, &[dyn_tag, inner_ptr]);
                                builder.ins().jump(cont_bb, &[]);
                                builder.switch_to_block(cont_bb);
                            }
                        }
                    }
                }
                Ok(builder.ins().iconst(I64, 0))
            }

            LowOp::SliceGuard {
                base, start, end, ..
            } => {
                let b = self.load_operand_as(builder, base, I64);
                let s = self.load_operand_as(builder, start, I64);
                let e = self.load_operand_as(builder, end, I64);
                let fref = self.func_refs["talqor_list_slice"];
                let inst = builder.ins().call(fref, &[b, s, e]);
                Ok(builder.inst_results(inst)[0])
            }

            LowOp::SliceLoadUnchecked {
                slice,
                index,
                element_ty,
                ..
            } => {
                let s = self.load_operand_as(builder, slice, I64);
                let i = self.load_operand_as(builder, index, I64);
                let fref = if *element_ty == LowType::F64 {
                    self.func_refs["talqor_list_get_data_f64"]
                } else {
                    self.func_refs["talqor_list_get_data"]
                };
                let inst = builder.ins().call(fref, &[s, i]);
                Ok(builder.inst_results(inst)[0])
            }

            LowOp::VectorGetChecked { vector, index, .. } => {
                let ptr = self.load_operand_as(builder, vector, I64);
                let idx = self.load_operand_as(builder, index, I64);
                Ok(emit_guarded_vector_load(builder, ptr, idx))
            }

            LowOp::VectorLoadUnchecked { vector, index, .. } => {
                let ptr = self.load_operand_as(builder, vector, I64);
                let idx = self.load_operand_as(builder, index, I64);
                Ok(emit_unchecked_vector_load(builder, ptr, idx))
            }

            LowOp::ListGetChecked {
                list,
                index,
                element_ty,
            } => {
                let l = self.load_operand_as(builder, list, I64);
                let i = self.load_operand_as(builder, index, I64);
                if *element_ty == LowType::F64 {
                    let fref = self.func_refs["talqor_list_get_data_f64"];
                    let inst = builder.ins().call(fref, &[l, i]);
                    Ok(builder.inst_results(inst)[0])
                } else {
                    Ok(emit_guarded_list_i64_load(builder, l, i))
                }
            }

            LowOp::ListLoadUnchecked {
                list,
                index,
                element_ty,
                ..
            } => {
                let l = self.load_operand_as(builder, list, I64);
                let i = self.load_operand_as(builder, index, I64);
                if self.stack_list_plan.is_packed_bool_operand(list) {
                    let elem_ptr = emit_clif_packed_bool_elem_ptr(builder, l, i);
                    Ok(builder.ins().uload8(I64, MemFlags::new(), elem_ptr, 0))
                } else {
                    let elem_ptr = emit_clif_typed_list_elem_ptr(builder, l, i);
                    Ok(builder
                        .ins()
                        .load(low_ty_to_cl(*element_ty), MemFlags::new(), elem_ptr, 0))
                }
            }

            LowOp::BufferAlloc {
                capacity,
                element_ty,
            } => {
                let cap = self.load_operand_as(builder, capacity, I64);
                let name = match *element_ty {
                    LowType::F64 => "talqor_intrinsic_buffer_f64_new",
                    LowType::I1 => "talqor_intrinsic_buffer_bool_new",
                    _ => "talqor_intrinsic_buffer_i64_new",
                };
                let fref = self.func_refs[name];
                let inst = builder.ins().call(fref, &[cap]);
                Ok(builder.inst_results(inst)[0])
            }

            LowOp::BufferPushUnchecked { buffer, value, .. } => {
                let elem = match value.ty {
                    LowType::F64 => TypedBufferElement::F64,
                    LowType::I1 => TypedBufferElement::Bool,
                    _ => TypedBufferElement::I64,
                };
                let ptr = self.load_operand_as(builder, buffer, I64);
                let mut val = self.load_operand_as(builder, value, elem.clif_ty());
                if elem == TypedBufferElement::Bool {
                    let zero = builder.ins().iconst(I64, 0);
                    let truthy = builder.ins().icmp(IntCC::NotEqual, val, zero);
                    val = builder.ins().uextend(I64, truthy);
                }
                emit_buffer_push_unchecked(builder, ptr, val);
                Ok(builder.ins().iconst(I64, 0))
            }

            LowOp::BufferLoadUnchecked {
                buffer,
                index,
                element_ty,
                ..
            } => {
                let elem = match *element_ty {
                    LowType::F64 => TypedBufferElement::F64,
                    LowType::I1 => TypedBufferElement::Bool,
                    _ => TypedBufferElement::I64,
                };
                let ptr = self.load_operand_as(builder, buffer, I64);
                let idx = self.load_operand_as(builder, index, I64);
                let val = emit_buffer_load_unchecked(builder, ptr, idx, elem.clif_ty());
                if elem == TypedBufferElement::Bool {
                    let zero = builder.ins().iconst(I64, 0);
                    let truthy = builder.ins().icmp(IntCC::NotEqual, val, zero);
                    Ok(builder.ins().uextend(I64, truthy))
                } else {
                    Ok(val)
                }
            }

            LowOp::BufferMaterialize { buffer, .. } => {
                Ok(self.load_operand_as(builder, buffer, I64))
            }

            LowOp::Text(text_op) => self.emit_text_op(builder, text_op),
            LowOp::Task(task_op) => self.emit_task_op(builder, block_id, inst_idx, task_op),

            LowOp::FunctionAddress(name) => {
                let fref = self
                    .func_refs
                    .get(name.as_str())
                    .ok_or_else(|| format!("low_clif: undefined FuncAddr '{}'", name))?;
                Ok(builder.ins().func_addr(I64, *fref))
            }

            LowOp::Print { kind, value } => {
                let (rt_name, arg_ty) = match kind {
                    LowPrintKind::Int => ("talqor_print_int", I64),
                    LowPrintKind::Float => ("talqor_print_float", F64),
                    LowPrintKind::Bool => ("talqor_print_bool", I64),
                    LowPrintKind::Str => ("talqor_print_str", I64),
                };
                let val = self.load_operand_as(builder, value, arg_ty);
                let fref = self.func_refs[rt_name];
                builder.ins().call(fref, &[val]);
                Ok(builder.ins().iconst(I64, 0))
            }

            LowOp::StringFrom { kind, value } => {
                let (rt_name, arg_ty) = match kind {
                    LowScalarKind::Int => ("talqor_str_from_int", I64),
                    LowScalarKind::Float => ("talqor_str_from_float", F64),
                };
                let val = self.load_operand_as(builder, value, arg_ty);
                let fref = self.func_refs[rt_name];
                let inst = builder.ins().call(fref, &[val]);
                Ok(builder.inst_results(inst)[0])
            }

            LowOp::StringConcat { left, right } => {
                let a = self.load_operand_as(builder, left, I64);
                let b = self.load_operand_as(builder, right, I64);
                let fref = self.func_refs["talqor_str_concat"];
                let inst = builder.ins().call(fref, &[a, b]);
                Ok(builder.inst_results(inst)[0])
            }

            LowOp::StringLiteral(text) => self.emit_static_str_lit(builder, text, false),

            LowOp::ImmortalStringLiteral(text) => self.emit_static_str_lit(builder, text, true),

            LowOp::Power { kind, left, right } => {
                let (rt_name, arg_ty) = match kind {
                    LowScalarKind::Int => ("talqor_pow_int", I64),
                    LowScalarKind::Float => ("talqor_pow_float", F64),
                };
                let l = self.load_operand_as(builder, left, arg_ty);
                let r = self.load_operand_as(builder, right, arg_ty);
                let fref = self.func_refs[rt_name];
                let inst = builder.ins().call(fref, &[l, r]);
                Ok(builder.inst_results(inst)[0])
            }

            LowOp::Call { callee, args, abi } => {
                if let Some(&list_idx) = self.stack_list_plan.by_root.get(&result_vid) {
                    return Ok(self.emit_stack_scalar_list_init(builder, list_idx, args));
                }
                if let LowCallee::Runtime(name) = callee {
                    if name == "talqor_arc_release"
                        && args
                            .get(1)
                            .is_some_and(|v| self.stack_list_plan.is_stack_list_operand(v))
                    {
                        return Ok(builder.ins().iconst(I64, 0));
                    }
                }
                self.emit_call(
                    builder,
                    block_id,
                    inst_idx,
                    callee,
                    args,
                    &abi.params,
                    result_ty,
                )
            }
        }
    }

    fn emit_stack_scalar_list_init(
        &self,
        builder: &mut FunctionBuilder,
        list_idx: usize,
        args: &[LowOperand],
    ) -> Value {
        let desc = self.stack_list_plan.lists[list_idx];
        let ss = self.stack_list_slots[list_idx];
        let hdr_addr = builder.ins().stack_addr(I64, ss, 0);
        let data_addr = builder.ins().iadd_imm(hdr_addr, 56);

        let initial_len = match desc.kind {
            StackScalarListInitKind::WithCapacity => 0i64,
            StackScalarListInitKind::FillI64 | StackScalarListInitKind::FillF64 => desc.cap as i64,
        };
        let rc_immortal = builder.ins().iconst(I64, i64::MAX / 4);
        let len_val = builder.ins().iconst(I64, initial_len);
        let cap_val = builder.ins().iconst(I64, desc.cap as i64);
        let elem_tag_val = builder.ins().iconst(I64, desc.elem_tag);
        let flags_bits = (runtime::LIST_FLAG_STATIC_TYPED
            | runtime::LIST_FLAG_INLINE_BUF
            | runtime::LIST_FLAG_ACYCLIC) as i64;
        let flags_val = builder.ins().iconst(I64, flags_bits);
        let zero_i64 = builder.ins().iconst(I64, 0);

        let mf = MemFlags::new();
        builder.ins().store(mf, rc_immortal, hdr_addr, 0);
        builder.ins().store(mf, len_val, hdr_addr, 8);
        builder.ins().store(mf, data_addr, hdr_addr, 16);
        builder.ins().store(mf, cap_val, hdr_addr, 24);
        builder.ins().store(mf, elem_tag_val, hdr_addr, 32);
        builder.ins().store(mf, flags_val, hdr_addr, 40);
        builder.ins().store(mf, zero_i64, hdr_addr, 48);

        if desc.cap > 0
            && matches!(
                desc.kind,
                StackScalarListInitKind::FillI64 | StackScalarListInitKind::FillF64
            )
        {
            let (fill_val, fill_words) = match desc.kind {
                StackScalarListInitKind::FillI64 => {
                    let raw = self.load_operand_as(builder, &args[1], I64);
                    if desc.is_packed_bool() {
                        let nz = builder.ins().icmp_imm(IntCC::NotEqual, raw, 0);
                        let byte_i64 = builder.ins().uextend(I64, nz);
                        let splat = builder
                            .ins()
                            .imul_imm(byte_i64, 0x0101_0101_0101_0101_u64 as i64);
                        (splat, (desc.payload_bytes() / 8) as i64)
                    } else {
                        (raw, desc.cap as i64)
                    }
                }
                StackScalarListInitKind::FillF64 => {
                    (self.load_operand_as(builder, &args[0], F64), desc.cap as i64)
                }
                StackScalarListInitKind::WithCapacity => unreachable!(),
            };
            let loop_bb = builder.create_block();
            let done_bb = builder.create_block();
            builder.append_block_param(loop_bb, I64);
            builder.ins().jump(loop_bb, &[BlockArg::Value(zero_i64)]);

            builder.switch_to_block(loop_bb);
            let idx = builder.block_params(loop_bb)[0];
            let byte_off = builder.ins().ishl_imm(idx, 3);
            let elem_addr = builder.ins().iadd(data_addr, byte_off);
            builder.ins().store(mf, fill_val, elem_addr, 0);
            let next_idx = builder.ins().iadd_imm(idx, 1);
            let cont = builder
                .ins()
                .icmp_imm(IntCC::UnsignedLessThan, next_idx, fill_words);
            builder.ins().brif(
                cont,
                loop_bb,
                &[BlockArg::Value(next_idx)],
                done_bb,
                &[],
            );

            builder.switch_to_block(done_bb);
        }

        hdr_addr
    }

    fn data_gv(&mut self, builder: &mut FunctionBuilder, data_id: DataId) -> GlobalValue {
        if let Some(&gv) = self.local_data_gvs.get(&data_id) {
            return gv;
        }
        let gv = self.module.declare_data_in_func(data_id, builder.func);
        self.local_data_gvs.insert(data_id, gv);
        gv
    }

    fn emit_static_str_lit(
        &mut self,
        builder: &mut FunctionBuilder,
        text: &str,
        immortal: bool,
    ) -> Result<Value, String> {
        let bytes_id = self.string_pool.intern_bytes(self.module, text)?;
        let bytes_gv = self.data_gv(builder, bytes_id);
        let ptr_val = builder.ins().global_value(I64, bytes_gv);
        let len_val = builder.ins().iconst(I64, text.len() as i64);
        if !immortal {
            let fref = self.func_refs["talqor_str_lit"];
            let inst = builder.ins().call(fref, &[ptr_val, len_val]);
            return Ok(builder.inst_results(inst)[0]);
        }
        // Module-level deduplicated lazy immortal handle cache (allocates once per process,
        // mirroring `low_llvm.rs:emit_global_str_lit`).
        let cache_id = self.string_pool.intern_immortal_cache(self.module, text)?;
        let cache_gv = self.data_gv(builder, cache_id);
        let cache_addr = builder.ins().global_value(I64, cache_gv);
        let cached = builder.ins().load(I64, MemFlags::new(), cache_addr, 0);
        let is_init = builder.ins().icmp_imm(IntCC::NotEqual, cached, 0);
        let init_bb = builder.create_block();
        let done_bb = builder.create_block();
        builder.append_block_param(done_bb, I64);
        builder.ins().brif(
            is_init,
            done_bb,
            &[BlockArg::Value(cached)],
            init_bb,
            &[],
        );

        builder.switch_to_block(init_bb);
        let fref = self.func_refs["talqor_str_lit_immortal"];
        let inst = builder.ins().call(fref, &[ptr_val, len_val]);
        let created = builder.inst_results(inst)[0];
        builder.ins().store(MemFlags::new(), created, cache_addr, 0);
        builder.ins().jump(done_bb, &[BlockArg::Value(created)]);

        builder.switch_to_block(done_bb);
        Ok(builder.block_params(done_bb)[0])
    }

    fn emit_text_op(&mut self, builder: &mut FunctionBuilder, op: &TextOp) -> Result<Value, String> {
        match op {
            TextOp::New { capacity } => {
                let cap = self.load_operand_as(builder, capacity, I64);
                let inst = builder
                    .ins()
                    .call(self.func_refs["talqor_intrinsic_string_builder_new"], &[cap]);
                Ok(builder.inst_results(inst)[0])
            }
            TextOp::AppendBytes { sink, bytes } => {
                let s = self.load_operand_as(builder, sink, I64);
                let len = bytes.len();
                let ptr = if len == 0 {
                    builder.ins().iconst(I64, 0)
                } else {
                    let bytes_id = self.string_pool.intern_bytes(self.module, bytes)?;
                    let bytes_gv = self.data_gv(builder, bytes_id);
                    builder.ins().global_value(I64, bytes_gv)
                };
                let len_val = builder.ins().iconst(I64, len as i64);
                let inst = builder.ins().call(
                    self.func_refs["talqor_intrinsic_string_builder_append_literal"],
                    &[s, ptr, len_val],
                );
                Ok(builder.inst_results(inst)[0])
            }
            TextOp::AppendInt { sink, value } => {
                let s = self.load_operand_as(builder, sink, I64);
                let v = self.load_operand_as(builder, value, I64);
                let inst = builder.ins().call(
                    self.func_refs["talqor_intrinsic_string_builder_append_int"],
                    &[s, v],
                );
                Ok(builder.inst_results(inst)[0])
            }
            TextOp::AppendFloat { sink, value } => {
                let s = self.load_operand_as(builder, sink, I64);
                let v = self.load_operand_as(builder, value, F64);
                let inst = builder.ins().call(
                    self.func_refs["talqor_intrinsic_string_builder_append_float"],
                    &[s, v],
                );
                Ok(builder.inst_results(inst)[0])
            }
            TextOp::AppendBool { sink, value } => {
                let s = self.load_operand_as(builder, sink, I64);
                let v = self.load_operand_as(builder, value, I64);
                let inst = builder.ins().call(
                    self.func_refs["talqor_intrinsic_string_builder_append_bool"],
                    &[s, v],
                );
                Ok(builder.inst_results(inst)[0])
            }
            TextOp::Len { sink } => {
                let s = self.load_operand_as(builder, sink, I64);
                let inst = builder
                    .ins()
                    .call(self.func_refs["talqor_intrinsic_string_builder_len"], &[s]);
                Ok(builder.inst_results(inst)[0])
            }
            TextOp::Clear { sink } => {
                let s = self.load_operand_as(builder, sink, I64);
                let inst = builder.ins().call(
                    self.func_refs["talqor_intrinsic_string_builder_clear"],
                    &[s],
                );
                Ok(builder.inst_results(inst)[0])
            }
            TextOp::Finish { sink } => {
                let s = self.load_operand_as(builder, sink, I64);
                let inst = builder.ins().call(
                    self.func_refs["talqor_intrinsic_string_builder_finish"],
                    &[s],
                );
                Ok(builder.inst_results(inst)[0])
            }
        }
    }

    fn emit_task_op(
        &self,
        builder: &mut FunctionBuilder,
        block_id: BlockId,
        inst_idx: usize,
        op: &TaskOp,
    ) -> Result<Value, String> {
        match op {
            TaskOp::ReadyValue { value } => Ok(self.load_operand(builder, value)),
            TaskOp::Poll { task } => {
                let t = self.load_operand_as(builder, task, I64);
                let inst = builder
                    .ins()
                    .call(self.func_refs["talqor_task_poll"], &[t]);
                Ok(builder.inst_results(inst)[0])
            }
            TaskOp::FrameLoad {
                frame,
                slot,
                loaded_ty,
                ..
            } => {
                let f = self.load_operand_as(builder, frame, I64);
                let s = self.load_operand_as(builder, slot, I64);
                let name = match *loaded_ty {
                    LowType::F64 => "talqor_task_get_local_f64",
                    LowType::Pointer(kind) => {
                        if low_pointer_kind_to_tag(kind).is_none() {
                            return Err(format!(
                                "low_clif: TaskOp::FrameLoad unsupported non-ARC/untagged pointer kind {:?}",
                                kind
                            ));
                        }
                        "talqor_task_get_local_ptr"
                    }
                    _ => "talqor_task_get_local_i64",
                };
                let inst = builder.ins().call(self.func_refs[name], &[f, s]);
                Ok(builder.inst_results(inst)[0])
            }
            TaskOp::FrameStore {
                frame,
                slot,
                value,
                ..
            } => {
                let f = self.load_operand_as(builder, frame, I64);
                let s = self.load_operand_as(builder, slot, I64);
                match value.ty {
                    LowType::F64 => {
                        let v = self.load_operand_as(builder, value, F64);
                        builder
                            .ins()
                            .call(self.func_refs["talqor_task_set_local_f64"], &[f, s, v]);
                    }
                    LowType::Pointer(kind) => {
                        let Some(tag) = low_pointer_kind_to_tag(kind) else {
                            return Err(format!(
                                "low_clif: TaskOp::FrameStore requires a concrete ARC tag; unsupported pointer kind {:?}",
                                kind
                            ));
                        };
                        let tag_v = builder.ins().iconst(I64, tag);
                        let v = self.load_operand_as(builder, value, I64);
                        builder.ins().call(
                            self.func_refs["talqor_task_set_local_ptr"],
                            &[f, s, tag_v, v],
                        );
                        if !is_const_zero_low(value) && is_cycle_capable_store_tag(tag) {
                            if let Some((sid, hflags)) =
                                self.hazard_shadow_site_meta(block_id, inst_idx)
                            {
                                self.emit_low_clif_hazard_shadow_probe(
                                    builder,
                                    runtime::TAG_TASK,
                                    f,
                                    tag_v,
                                    v,
                                    sid,
                                    hflags,
                                );
                            }
                            if let Some(site_id) = self.site_needs_sscc_barrier(block_id, inst_idx)
                            {
                                emit_low_clif_sscc_store_barrier_null_guarded(
                                    builder,
                                    self.func_refs,
                                    runtime::TAG_TASK,
                                    f,
                                    site_id,
                                    self.sscc_flags.diag_cycles,
                                    false,
                                    self.site_profile_gv,
                                );
                            }
                        }
                    }
                    _ => {
                        let v = self.load_operand_as(builder, value, I64);
                        builder
                            .ins()
                            .call(self.func_refs["talqor_task_set_local_i64"], &[f, s, v]);
                    }
                }
                Ok(builder.ins().iconst(I64, 0))
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_call(
        &mut self,
        builder: &mut FunctionBuilder,
        block_id: BlockId,
        inst_idx: usize,
        callee: &LowCallee,
        args: &[LowOperand],
        abi_params: &[LowType],
        result_ty: LowType,
    ) -> Result<Value, String> {
        let inline_barriers = self
            .codegen_cfg
            .cycle_collector
            .emits_sscc_store_barriers()
            .then(|| self.func.inline_struct_barriers.get(&(block_id, inst_idx)))
            .flatten()
            .filter(|bs| !bs.is_empty());

        if let Some(barriers) = inline_barriers {
            let enter_ref = *self.func_refs.get("talqor_sscc_enter_inline_mut").ok_or_else(
                || {
                    "low_clif: missing required runtime hook 'talqor_sscc_enter_inline_mut'"
                        .to_string()
                },
            )?;
            for b in barriers {
                let root_op = LowOperand {
                    ty: LowType::Pointer(LowPointerKind::Object),
                    kind: LowOperandKind::Value(b.root),
                };
                let root_val = self.load_operand_as(builder, &root_op, I64);
                let slot_off = builder.ins().iconst(I64, i64::from(b.slot_offset));
                let num_slots = builder.ins().iconst(I64, i64::from(b.num_slots));
                builder
                    .ins()
                    .call(enter_ref, &[root_val, slot_off, num_slots]);
            }
        }

        let call_res = match callee {
            LowCallee::Direct(name) => {
                let fref = *self
                    .func_refs
                    .get(name.as_str())
                    .ok_or_else(|| format!("low_clif: undefined direct callee '{}'", name))?;
                let call_args: Vec<Value> = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| {
                        let expected = abi_params
                            .get(i)
                            .copied()
                            .map(low_ty_to_cl)
                            .unwrap_or_else(|| low_ty_to_cl(a.ty));
                        self.load_operand_as(builder, a, expected)
                    })
                    .collect();
                let inst = builder.ins().call(fref, &call_args);
                if result_ty == LowType::Void || builder.inst_results(inst).is_empty() {
                    builder.ins().iconst(I64, 0)
                } else {
                    builder.inst_results(inst)[0]
                }
            }

            LowCallee::Virtual {
                receiver,
                base_class: _,
                vtable_slot,
            } => {
                let rx_val = self.load_operand_as(builder, receiver, I64);
                let ret_cl_ty = if result_ty == LowType::Void {
                    I64
                } else {
                    low_ty_to_cl(result_ty)
                };
                let is_null = builder.ins().icmp_imm(IntCC::Equal, rx_val, 0);
                let null_bb = builder.create_block();
                let dispatch_bb = builder.create_block();
                let done_bb = builder.create_block();
                builder.append_block_param(done_bb, ret_cl_ty);
                builder.ins().brif(is_null, null_bb, &[], dispatch_bb, &[]);

                builder.switch_to_block(null_bb);
                builder
                    .ins()
                    .call(self.func_refs["talqor_null_obj_error"], &[]);
                let zero_res = if ret_cl_ty == F64 {
                    builder.ins().f64const(0.0)
                } else if ret_cl_ty == cranelift_codegen::ir::types::I8 {
                    builder.ins().iconst(cranelift_codegen::ir::types::I8, 0)
                } else {
                    builder.ins().iconst(I64, 0)
                };
                jump_with_value(builder, done_bb, zero_res);

                builder.switch_to_block(dispatch_bb);
                // Non-invariant load of `[receiver + 16]` (`vtable_ptr | GC/weak low 3 bits`),
                // mandatory `& !7` (`HDR_VTABLE_PTR_MASK`), then immutable `.rodata` loads of
                // `num_slots` (`[meta + 8]`) and `vtable_fn_ptrs[slot]` (`[meta + 32 + 8*num_slots + 8*slot]`).
                let raw_vt = builder.ins().load(I64, MemFlags::trusted(), rx_val, 16);
                let meta_ptr = builder
                    .ins()
                    .band_imm(raw_vt, runtime::HDR_VTABLE_PTR_MASK);
                let num_slots = builder
                    .ins()
                    .load(I64, MemFlags::trusted().with_readonly(), meta_ptr, 8);
                let word_idx = builder
                    .ins()
                    .iadd_imm(num_slots, (4 + *vtable_slot) as i64);
                let byte_off = builder.ins().ishl_imm(word_idx, 3);
                let fn_slot_addr = builder.ins().iadd(meta_ptr, byte_off);
                let fn_ptr = builder.ins().load(
                    I64,
                    MemFlags::trusted().with_readonly(),
                    fn_slot_addr,
                    0,
                );

                let mut sig = self.module.make_signature();
                for (i, a) in args.iter().enumerate() {
                    let ty = abi_params.get(i).copied().unwrap_or(a.ty);
                    sig.params.push(AbiParam::new(low_ty_to_cl(ty)));
                }
                if result_ty != LowType::Void {
                    sig.returns.push(AbiParam::new(low_ty_to_cl(result_ty)));
                }
                let sig_ref = builder.import_signature(sig);
                let call_args: Vec<Value> = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| {
                        let expected = abi_params
                            .get(i)
                            .copied()
                            .map(low_ty_to_cl)
                            .unwrap_or_else(|| low_ty_to_cl(a.ty));
                        self.load_operand_as(builder, a, expected)
                    })
                    .collect();
                let inst = builder.ins().call_indirect(sig_ref, fn_ptr, &call_args);
                let call_val =
                    if result_ty == LowType::Void || builder.inst_results(inst).is_empty() {
                        builder.ins().iconst(I64, 0)
                    } else {
                        builder.inst_results(inst)[0]
                    };
                jump_with_value(builder, done_bb, call_val);

                builder.switch_to_block(done_bb);
                builder.block_params(done_bb)[0]
            }

            LowCallee::Closure(closure_op) => {
                let closure_ptr = self.load_operand_as(builder, closure_op, I64);
                let get_fn = self.func_refs["talqor_closure_get_func"];
                let fn_inst = builder.ins().call(get_fn, &[closure_ptr]);
                let fn_ptr = builder.inst_results(fn_inst)[0];

                let mut sig = self.module.make_signature();
                sig.params.push(AbiParam::new(I64));
                for (i, a) in args.iter().enumerate() {
                    let ty = abi_params.get(i).copied().unwrap_or(a.ty);
                    sig.params.push(AbiParam::new(low_ty_to_cl(ty)));
                }
                if result_ty != LowType::Void {
                    sig.returns.push(AbiParam::new(low_ty_to_cl(result_ty)));
                }
                let sig_ref = builder.import_signature(sig);
                let mut call_args = Vec::with_capacity(1 + args.len());
                call_args.push(closure_ptr);
                for (i, a) in args.iter().enumerate() {
                    let expected = abi_params
                        .get(i)
                        .copied()
                        .map(low_ty_to_cl)
                        .unwrap_or_else(|| low_ty_to_cl(a.ty));
                    call_args.push(self.load_operand_as(builder, a, expected));
                }
                let inst = builder.ins().call_indirect(sig_ref, fn_ptr, &call_args);
                if result_ty == LowType::Void || builder.inst_results(inst).is_empty() {
                    builder.ins().iconst(I64, 0)
                } else {
                    builder.inst_results(inst)[0]
                }
            }

            LowCallee::Runtime(name) => {
                if let Some(val) =
                    self.try_emit_low_runtime_fast_path(builder, block_id, inst_idx, name, args)
                {
                    val
                } else {
                    let resolved_name = if name == "talqor_arc_release"
                        && self.codegen_cfg.br_live_root_filter
                        && !self.codegen_cfg.cycle_collector.is_sscc_family()
                        && self
                            .func
                            .br_live_root_filtered_releases
                            .contains(&(block_id, inst_idx))
                    {
                        "talqor_arc_release_live_root_filtered"
                    } else {
                        name.as_str()
                    };
                    let fref = *self
                        .func_refs
                        .get(resolved_name)
                        .ok_or_else(|| {
                            format!("low_clif: undefined runtime callee '{}'", resolved_name)
                        })?;
                    let mut call_args: Vec<Value> = args
                        .iter()
                        .enumerate()
                        .map(|(i, a)| {
                            let expected = abi_params
                                .get(i)
                                .copied()
                                .map(low_ty_to_cl)
                                .unwrap_or_else(|| low_ty_to_cl(a.ty));
                            self.load_operand_as(builder, a, expected)
                        })
                        .collect();
                    // `#126` R1 / `#171` B1: mark non-heap `StructSlot`/`Weak`/`PtrOffset`/`__sret`
                    // receivers on fallback `obj_store_{ptr,any}` calls so runtime never reads `+16` OOB.
                    if matches!(
                        name.as_str(),
                        "talqor_intrinsic_obj_store_ptr" | "talqor_intrinsic_obj_store_any"
                    ) && call_args.len() > 4
                        && args.first().is_some_and(|a| self.is_non_heap_base_operand(a))
                    {
                        call_args[4] = builder
                            .ins()
                            .bor_imm(call_args[4], runtime::ARC_STORE_FLAG_NON_HEAP_BASE);
                    }
                    // `#171` B3: preserve hard-trap parity outside `try` (`check_null == 1`) for
                    // `talqor_intrinsic_obj_store_any`, leaving `check_null == 2` to soft-raise.
                    if name == "talqor_intrinsic_obj_store_any"
                        && args.get(5).and_then(const_int_low) == Some(1)
                        && !call_args.is_empty()
                    {
                        builder.ins().trapz(call_args[0], TrapCode::unwrap_user(1));
                    }
                    let inst = builder.ins().call(fref, &call_args);

                    // Emit post-call SSCC store barrier for non-inlined runtime store sites.
                    self.maybe_emit_runtime_call_sscc_barrier(
                        builder, block_id, inst_idx, name, args,
                    );

                    if result_ty == LowType::Void || builder.inst_results(inst).is_empty() {
                        builder.ins().iconst(I64, 0)
                    } else {
                        builder.inst_results(inst)[0]
                    }
                }
            }
        };

        if let Some(barriers) = inline_barriers {
            let exit_ref = *self.func_refs.get("talqor_sscc_exit_inline_mut").ok_or_else(
                || {
                    "low_clif: missing required runtime hook 'talqor_sscc_exit_inline_mut'"
                        .to_string()
                },
            )?;
            for _ in barriers {
                builder.ins().call(exit_ref, &[]);
            }
            let mut seen_roots: Vec<LowValueId> = Vec::with_capacity(barriers.len());
            for b in barriers {
                if seen_roots.contains(&b.root) {
                    continue;
                }
                seen_roots.push(b.root);
                let root_op = LowOperand {
                    ty: LowType::Pointer(LowPointerKind::Object),
                    kind: LowOperandKind::Value(b.root),
                };
                let root_val = self.load_operand_as(builder, &root_op, I64);
                emit_low_clif_sscc_store_barrier_null_guarded(
                    builder,
                    self.func_refs,
                    runtime::TAG_OBJECT,
                    root_val,
                    b.site_id,
                    self.sscc_flags.diag_cycles,
                    self.codegen_cfg.inline_arc_fast_paths,
                    self.site_profile_gv,
                );
            }
        }

        Ok(call_res)
    }

    /// Returns `None` when no SSCC store barrier is needed (non-SSCC mode or statically
    /// proved acyclic via `witness_by_site`), `Some(Some(site_id))` when an indexed
    /// diagnostic site exists, or `Some(None)` when unindexed (avoids misattributing to site 0).
    fn site_needs_sscc_barrier(&self, block_id: BlockId, inst_idx: usize) -> Option<Option<u32>> {
        if !self.codegen_cfg.cycle_collector.emits_sscc_store_barriers() {
            return None;
        }
        if self.func.witness_by_site.contains_key(&(block_id, inst_idx)) {
            return None;
        }
        if self
            .func
            .unsafe_hazard_elided_sites
            .contains(&(block_id, inst_idx))
        {
            return None;
        }
        Some(self.func.site_id_by_inst.get(&(block_id, inst_idx)).copied())
    }

    fn hazard_shadow_site_meta(&self, block_id: BlockId, inst_idx: usize) -> Option<(u32, u64)> {
        if !self.sscc_flags.hazard_shadow
            || !self.codegen_cfg.cycle_collector.emits_sscc_store_barriers()
        {
            return None;
        }
        let sid = *self.func.site_id_by_inst.get(&(block_id, inst_idx))?;
        let flags = self
            .func
            .hazard_site_flags
            .get(&(block_id, inst_idx))
            .copied()
            .unwrap_or(0);
        Some((sid, flags))
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_low_clif_hazard_shadow_probe(
        &self,
        builder: &mut FunctionBuilder,
        rx_tag: i64,
        rx_val: Value,
        val_tag: Value,
        val_val: Value,
        site_id: u32,
        flags: u64,
    ) {
        if let Some(&fref) = self.func_refs.get("talqor_sscc_hazard_shadow_probe") {
            let rx_t = builder.ins().iconst(I64, rx_tag);
            let sid = builder.ins().iconst(I64, i64::from(site_id));
            let fl = builder.ins().iconst(I64, flags as i64);
            builder
                .ins()
                .call(fref, &[rx_t, rx_val, val_tag, val_val, sid, fl]);
        }
    }

    fn maybe_emit_runtime_call_sscc_barrier(
        &self,
        builder: &mut FunctionBuilder,
        block_id: BlockId,
        inst_idx: usize,
        name: &str,
        args: &[LowOperand],
    ) {
        let hazard_meta = self.hazard_shadow_site_meta(block_id, inst_idx);
        let barrier_site = self.site_needs_sscc_barrier(block_id, inst_idx);
        if hazard_meta.is_none() && barrier_site.is_none() {
            return;
        }
        // `(rx_tag, rx_idx, val_idx, tag_idx, allow_inline_hdr_check, split_slot_idx)`
        // Note (`#126` C1): `talqor_obj_set` and `talqor_closure_set_env` are split-store
        // payload writes preceding `*_set_tag`; only the committing `*_set_tag` fires the barrier.
        // Note (`#126` C2): `talqor_list_push`, `talqor_list_set`, `talqor_intrinsic_list_push_reserved`,
        // and `talqor_append` guard `ptr` with `is_live_list_ptr`, so `allow_inline = false`.
        let (rx_tag, rx_idx, val_idx, tag_idx, allow_inline, split_slot_idx) = match name {
            "talqor_obj_set_tag" => (runtime::TAG_OBJECT, 0usize, None, Some(2), true, Some(1usize)),
            "talqor_intrinsic_obj_store_ptr" => (runtime::TAG_OBJECT, 0, Some(3), Some(2), true, None),
            "talqor_intrinsic_obj_store_any" => (runtime::TAG_OBJECT, 0, Some(2), Some(3), true, None),
            "talqor_typed_list_push_ptr" => (runtime::TAG_LIST, 0, Some(2), Some(1), true, None),
            "talqor_list_push"
            | "talqor_intrinsic_list_push_reserved"
            | "talqor_append" => (runtime::TAG_LIST, 0, Some(2), Some(1), false, None),
            "talqor_list_set" => (runtime::TAG_LIST, 0, Some(3), Some(2), false, None),
            "talqor_intrinsic_typed_list_store_ptr" => {
                (runtime::TAG_LIST, 0, Some(3), Some(2), true, None)
            }
            "talqor_dict_set" => (runtime::TAG_DICT, 0, Some(3), Some(2), false, None),
            "talqor_tuple_set" => (runtime::TAG_TUPLE, 0, Some(3), Some(2), false, None),
            "talqor_closure_set_env_tag" => (runtime::TAG_CLOSURE, 0, None, Some(2), false, Some(1)),
            "talqor_task_set_local_ptr" => (runtime::TAG_TASK, 0, Some(3), Some(2), false, None),
            "talqor_task_set_awaiting" => (runtime::TAG_TASK, 0, Some(1), None, false, None),
            "talqor_task_set_result_i64" => (runtime::TAG_TASK, 0, Some(2), Some(1), false, None),
            _ => return,
        };
        if let Some(ti) = tag_idx {
            if let Some(tag_const) = args.get(ti).and_then(const_int_low) {
                if !is_cycle_capable_store_tag(tag_const) {
                    return;
                }
            }
        }
        if name != "talqor_dict_set" {
            if let Some(vi) = val_idx {
                if args.get(vi).is_some_and(is_const_zero_low) {
                    return;
                }
            }
        }
        if let Some(rx_op) = args.get(rx_idx) {
            if rx_tag == runtime::TAG_OBJECT && self.is_non_heap_base_operand(rx_op) {
                return;
            }
            let rx_val = self.load_operand_as(builder, rx_op, I64);
            if let Some((sid, mut hflags)) = hazard_meta {
                let val_tag_v = if let Some(ti) = tag_idx {
                    if let Some(t_op) = args.get(ti) {
                        self.load_operand_as(builder, t_op, I64)
                    } else {
                        builder.ins().iconst(I64, runtime::TAG_NONE)
                    }
                } else if name == "talqor_task_set_awaiting" {
                    builder.ins().iconst(I64, runtime::TAG_TASK)
                } else {
                    builder.ins().iconst(I64, runtime::TAG_NONE)
                };
                let val_v = if let Some(vi) = val_idx {
                    if let Some(v_op) = args.get(vi) {
                        self.load_operand_as(builder, v_op, I64)
                    } else {
                        builder.ins().iconst(I64, 0)
                    }
                } else if let Some(si) = split_slot_idx {
                    hflags |= runtime::HAZARD_PROBE_VAL_IS_SLOT_IDX;
                    if let Some(s_op) = args.get(si) {
                        self.load_operand_as(builder, s_op, I64)
                    } else {
                        builder.ins().iconst(I64, 0)
                    }
                } else {
                    builder.ins().iconst(I64, 0)
                };
                self.emit_low_clif_hazard_shadow_probe(
                    builder, rx_tag, rx_val, val_tag_v, val_v, sid, hflags,
                );
            }
            if let Some(site_id) = barrier_site {
                emit_low_clif_sscc_store_barrier_null_guarded(
                    builder,
                    self.func_refs,
                    rx_tag,
                    rx_val,
                    site_id,
                    self.sscc_flags.diag_cycles,
                    allow_inline && self.codegen_cfg.inline_arc_fast_paths,
                    self.site_profile_gv,
                );
            }
        }
    }

    fn try_emit_low_runtime_fast_path(
        &self,
        builder: &mut FunctionBuilder,
        block_id: BlockId,
        inst_idx: usize,
        func: &str,
        args: &[LowOperand],
    ) -> Option<Value> {
        match backend_runtime_fast_path(func)? {
            BackendRuntimeFastPath::ContainerLenLoad => {
                let ptr = self.load_operand_as(builder, args.first()?, I64);
                Some(emit_nullable_i64_header_load(
                    builder,
                    ptr,
                    TALQOR_CONTAINER_LEN_OFFSET,
                ))
            }
            BackendRuntimeFastPath::GuardedListI64Load => {
                let ptr = self.load_operand_as(builder, args.first()?, I64);
                let idx = self.load_operand_as(builder, args.get(1)?, I64);
                Some(emit_guarded_list_i64_load(builder, ptr, idx))
            }
            BackendRuntimeFastPath::BufferPushUnchecked(elem) => {
                let ptr = self.load_operand_as(builder, args.first()?, I64);
                let mut val = self.load_operand_as(builder, args.get(1)?, elem.clif_ty());
                if elem == TypedBufferElement::Bool {
                    let zero = builder.ins().iconst(I64, 0);
                    let truthy = builder.ins().icmp(IntCC::NotEqual, val, zero);
                    val = builder.ins().uextend(I64, truthy);
                }
                emit_buffer_push_unchecked(builder, ptr, val);
                Some(builder.ins().iconst(I64, 0))
            }
            BackendRuntimeFastPath::BufferLoadUnchecked(elem) => {
                let ptr = self.load_operand_as(builder, args.first()?, I64);
                let idx = self.load_operand_as(builder, args.get(1)?, I64);
                let val = emit_buffer_load_unchecked(builder, ptr, idx, elem.clif_ty());
                if elem == TypedBufferElement::Bool {
                    let zero = builder.ins().iconst(I64, 0);
                    let truthy = builder.ins().icmp(IntCC::NotEqual, val, zero);
                    Some(builder.ins().uextend(I64, truthy))
                } else {
                    Some(val)
                }
            }
            BackendRuntimeFastPath::BufferI64Clear => {
                let ptr = self.load_operand_as(builder, args.first()?, I64);
                let zero = builder.ins().iconst(I64, 0);
                let is_null = builder.ins().icmp(IntCC::Equal, ptr, zero);
                let clear_bb = builder.create_block();
                let done_bb = builder.create_block();
                builder.ins().brif(is_null, done_bb, &[], clear_bb, &[]);
                builder.switch_to_block(clear_bb);
                builder
                    .ins()
                    .store(MemFlags::new(), zero, ptr, TALQOR_CONTAINER_LEN_OFFSET);
                builder.ins().jump(done_bb, &[]);
                builder.switch_to_block(done_bb);
                Some(ptr)
            }
            BackendRuntimeFastPath::GuardedVectorLoad => {
                let ptr = self.load_operand_as(builder, args.first()?, I64);
                let idx = self.load_operand_as(builder, args.get(1)?, I64);
                Some(emit_guarded_vector_load(builder, ptr, idx))
            }
            BackendRuntimeFastPath::UncheckedVectorLoad => {
                let ptr = self.load_operand_as(builder, args.first()?, I64);
                let idx = self.load_operand_as(builder, args.get(1)?, I64);
                Some(emit_unchecked_vector_load(builder, ptr, idx))
            }
            BackendRuntimeFastPath::Identity => Some(self.load_operand_as(builder, args.first()?, I64)),
            BackendRuntimeFastPath::ObjAllocFixed => {
                let type_id = const_int_low(args.first()?)?;
                if let Some(&gv) = self.type_meta_gvs.get(&type_id) {
                    let meta_addr = builder.ins().global_value(I64, gv);
                    let fref = self.func_refs["talqor_obj_alloc_meta"];
                    let inst = builder.ins().call(fref, &[meta_addr]);
                    Some(builder.inst_results(inst)[0])
                } else {
                    let tid_val = builder.ins().iconst(I64, type_id);
                    let slots_val = self.load_operand_as(builder, args.get(1)?, I64);
                    let fref = self.func_refs["talqor_obj_new"];
                    let inst = builder.ins().call(fref, &[tid_val, slots_val]);
                    Some(builder.inst_results(inst)[0])
                }
            }
            BackendRuntimeFastPath::StructStackAlloc => {
                let slot_id = u32::try_from(const_int_low(args.first()?)?).ok()?;
                let &(ss, _) = self.stack_slots.get(&slot_id)?;
                Some(builder.ins().stack_addr(I64, ss, 0))
            }
            BackendRuntimeFastPath::StructBox => {
                let src_ptr = self.load_operand_as(builder, args.first()?, I64);
                let type_id = const_int_low(args.get(1)?)?;
                let &gv = self.type_meta_gvs.get(&type_id)?;
                let meta_addr = builder.ins().global_value(I64, gv);
                let fref = self.func_refs["talqor_struct_box_meta"];
                let inst = builder.ins().call(fref, &[src_ptr, meta_addr]);
                Some(builder.inst_results(inst)[0])
            }
            BackendRuntimeFastPath::StructUnbox => {
                let dst_ptr = self.load_operand_as(builder, args.first()?, I64);
                let box_ptr = self.load_operand_as(builder, args.get(1)?, I64);
                let type_id = const_int_low(args.get(2)?)?;
                let &gv = self.type_meta_gvs.get(&type_id)?;
                let meta_addr = builder.ins().global_value(I64, gv);
                let fref = self.func_refs["talqor_struct_unbox_meta"];
                builder.ins().call(fref, &[dst_ptr, box_ptr, meta_addr]);
                Some(builder.ins().iconst(I64, 0))
            }
            BackendRuntimeFastPath::PtrOffset => {
                let base = self.load_operand_as(builder, args.first()?, I64);
                let off = self.load_operand_as(builder, args.get(1)?, I64);
                Some(builder.ins().iadd(base, off))
            }
            BackendRuntimeFastPath::MemLoadI64 | BackendRuntimeFastPath::MemLoadF64 => {
                let is_f64 = func == "talqor_intrinsic_mem_load_f64";
                let val_ty = if is_f64 { F64 } else { I64 };
                let base_op = args.first()?;
                let offset = const_int_low(args.get(1)?)?;
                let check_null = const_int_low(args.get(2)?)?;
                if let Some((ss, slot_desc)) = self.direct_slot_for_operand(base_op) {
                    return Some(emit_clif_stack_load(
                        builder,
                        val_ty,
                        ss,
                        slot_desc.aligned_bytes(),
                        offset,
                    ));
                }
                let base_val = self.load_operand_as(builder, base_op, I64);
                Some(self.emit_checked_mem_load(builder, val_ty, base_val, offset, check_null))
            }
            BackendRuntimeFastPath::MemStoreI64 | BackendRuntimeFastPath::MemStoreF64 => {
                let is_f64 = func == "talqor_intrinsic_mem_store_f64";
                let val_ty = if is_f64 { F64 } else { I64 };
                let base_op = args.first()?;
                let offset = const_int_low(args.get(1)?)?;
                let val = self.load_operand_as(builder, args.get(2)?, val_ty);
                let check_null = const_int_low(args.get(3)?)?;
                if let Some((ss, slot_desc)) = self.direct_slot_for_operand(base_op) {
                    emit_clif_stack_store(builder, val, val_ty, ss, slot_desc.aligned_bytes(), offset);
                    return Some(builder.ins().iconst(I64, 0));
                }
                let base_val = self.load_operand_as(builder, base_op, I64);
                Some(self.emit_checked_mem_store(builder, val, base_val, offset, check_null))
            }
            BackendRuntimeFastPath::ObjLoadPtr => {
                let base_op = args.first()?;
                let offset = const_int_low(args.get(1)?)?;
                let tag = const_int_low(args.get(2)?)?;
                let check_null = const_int_low(args.get(3)?)?;
                if let Some((ss, slot_desc)) = self.direct_slot_for_operand(base_op) {
                    let val = emit_clif_stack_load(
                        builder,
                        I64,
                        ss,
                        slot_desc.aligned_bytes(),
                        offset,
                    );
                    emit_clif_retain_if_nonnull(builder, self.func_refs, tag, val, self.codegen_cfg);
                    return Some(val);
                }
                let base_val = self.load_operand_as(builder, base_op, I64);
                let loaded = self.emit_checked_mem_load(builder, I64, base_val, offset, check_null);
                emit_clif_retain_if_nonnull(builder, self.func_refs, tag, loaded, self.codegen_cfg);
                Some(loaded)
            }
            BackendRuntimeFastPath::ObjStorePtr => {
                let base_op = args.first()?;
                let offset = const_int_low(args.get(1)?)?;
                let tag = const_int_low(args.get(2)?)?;
                let new_val_op = args.get(3)?;
                let store_flags = const_int_low(args.get(4)?)?;
                let check_null = const_int_low(args.get(5)?)?;
                let is_const_zero = is_const_zero_low(new_val_op);
                let retain_bit = (store_flags & runtime::ARC_STORE_FLAG_RETAIN_NEW) != 0;
                let should_retain_new = retain_bit && !is_const_zero;
                let should_release_old =
                    (store_flags & runtime::ARC_STORE_FLAG_SKIP_RELEASE_OLD) == 0;
                let needs_null_drop = !retain_bit && !is_const_zero;
                let base_is_heap_obj = !self.is_non_heap_base_operand(base_op);
                let sscc_site = if base_is_heap_obj && !is_const_zero && is_cycle_capable_store_tag(tag)
                {
                    self.site_needs_sscc_barrier(block_id, inst_idx)
                } else {
                    None
                };
                let hazard_probe = if base_is_heap_obj && !is_const_zero && is_cycle_capable_store_tag(tag)
                {
                    self.hazard_shadow_site_meta(block_id, inst_idx)
                } else {
                    None
                };

                if let Some((ss, slot_desc)) = self.direct_slot_for_operand(base_op) {
                    let new_val = self.load_operand_as(builder, new_val_op, I64);
                    if should_retain_new {
                        emit_clif_retain_if_nonnull(
                            builder,
                            self.func_refs,
                            tag,
                            new_val,
                            self.codegen_cfg,
                        );
                    }
                    let old_val = should_release_old.then(|| {
                        emit_clif_stack_load(builder, I64, ss, slot_desc.aligned_bytes(), offset)
                    });
                    emit_clif_stack_store(builder, new_val, I64, ss, slot_desc.aligned_bytes(), offset);
                    if let Some(old_val) = old_val {
                        emit_low_clif_release_if_nonnull(
                            builder,
                            self.func_refs,
                            tag,
                            old_val,
                            self.is_jit,
                            self.codegen_cfg,
                        );
                    }
                    return Some(builder.ins().iconst(I64, 0));
                }

                let base_val = self.load_operand_as(builder, base_op, I64);
                let new_val = self.load_operand_as(builder, new_val_op, I64);
                Some(self.emit_checked_obj_store_ptr(
                    builder,
                    base_val,
                    offset,
                    tag,
                    new_val,
                    should_retain_new,
                    should_release_old,
                    needs_null_drop,
                    check_null,
                    base_is_heap_obj,
                    sscc_site,
                    hazard_probe,
                ))
            }
            BackendRuntimeFastPath::TypedListLoadI64
            | BackendRuntimeFastPath::TypedListLoadF64
            | BackendRuntimeFastPath::TypedListLoadPtr => {
                let is_f64 = func == "talqor_intrinsic_typed_list_load_f64";
                let is_ptr = func == "talqor_intrinsic_typed_list_load_ptr";
                let val_ty = if is_f64 { F64 } else { I64 };
                let list_op = args.first()?;
                let list_val = self.load_operand_as(builder, list_op, I64);
                let idx_val = self.load_operand_as(builder, args.get(1)?, I64);
                let (retain_tag, check_mode) = if is_ptr {
                    (Some(const_int_low(args.get(2)?)?), const_int_low(args.get(3)?)?)
                } else {
                    (None, const_int_low(args.get(2)?)?)
                };
                if !is_f64 && !is_ptr && self.stack_list_plan.is_packed_bool_operand(list_op) {
                    return Some(self.emit_low_packed_bool_list_load(
                        builder, list_val, idx_val, check_mode,
                    ));
                }
                Some(self.emit_low_typed_list_load(
                    builder, val_ty, retain_tag, list_val, idx_val, check_mode,
                ))
            }
            BackendRuntimeFastPath::TypedListStoreI64 | BackendRuntimeFastPath::TypedListStoreF64 => {
                let is_f64 = func == "talqor_intrinsic_typed_list_store_f64";
                let val_ty = if is_f64 { F64 } else { I64 };
                let list_op = args.first()?;
                let list_val = self.load_operand_as(builder, list_op, I64);
                let idx_val = self.load_operand_as(builder, args.get(1)?, I64);
                let val = self.load_operand_as(builder, args.get(2)?, val_ty);
                let check_mode = const_int_low(args.get(3)?)?;
                if !is_f64 && self.stack_list_plan.is_packed_bool_operand(list_op) {
                    return Some(self.emit_low_packed_bool_list_store(
                        builder, list_val, idx_val, val, check_mode,
                    ));
                }
                Some(self.emit_low_typed_list_scalar_store(
                    builder, list_val, idx_val, val, check_mode,
                ))
            }
            BackendRuntimeFastPath::TypedListStorePtr => {
                let list_val = self.load_operand_as(builder, args.first()?, I64);
                let idx_val = self.load_operand_as(builder, args.get(1)?, I64);
                let tag = const_int_low(args.get(2)?)?;
                let new_val_op = args.get(3)?;
                let store_flags = const_int_low(args.get(4)?)?;
                let check_mode = const_int_low(args.get(5)?)?;
                let is_const_zero = is_const_zero_low(new_val_op);
                let new_val = self.load_operand_as(builder, new_val_op, I64);
                let sscc_site = if !is_const_zero && is_cycle_capable_store_tag(tag) {
                    self.site_needs_sscc_barrier(block_id, inst_idx)
                } else {
                    None
                };
                let hazard_probe = if !is_const_zero && is_cycle_capable_store_tag(tag) {
                    self.hazard_shadow_site_meta(block_id, inst_idx)
                } else {
                    None
                };
                Some(self.emit_low_typed_list_store_ptr(
                    builder,
                    list_val,
                    idx_val,
                    tag,
                    new_val,
                    is_const_zero,
                    store_flags,
                    check_mode,
                    sscc_site,
                    hazard_probe,
                ))
            }
            BackendRuntimeFastPath::ArcRetain => {
                if self.is_jit || !self.codegen_cfg.inline_arc_fast_paths {
                    return None;
                }
                let tag = const_int_low(args.first()?)?;
                if tag != runtime::TAG_OBJECT && tag != runtime::TAG_LIST {
                    return None;
                }
                let ptr_op = args.get(1)?;
                if !is_const_zero_low(ptr_op) {
                    let val = self.load_operand_as(builder, ptr_op, I64);
                    emit_clif_retain_if_nonnull(builder, self.func_refs, tag, val, self.codegen_cfg);
                }
                Some(builder.ins().iconst(I64, 0))
            }
            BackendRuntimeFastPath::ArcRelease => {
                if self.is_jit || !self.codegen_cfg.inline_arc_fast_paths {
                    return None;
                }
                let tag = const_int_low(args.first()?)?;
                let eligible = tag == runtime::TAG_OBJECT
                    || (tag == runtime::TAG_LIST && self.codegen_cfg.inline_list_release);
                if !eligible {
                    return None;
                }
                let ptr_op = args.get(1)?;
                if !is_const_zero_low(ptr_op) {
                    let val = self.load_operand_as(builder, ptr_op, I64);
                    let skip_purple_on_br = self.codegen_cfg.br_live_root_filter
                        && !self.codegen_cfg.cycle_collector.is_sscc_family()
                        && self
                            .func
                            .br_live_root_filtered_releases
                            .contains(&(block_id, inst_idx));
                    emit_low_clif_release_if_nonnull_filtered(
                        builder,
                        self.func_refs,
                        tag,
                        val,
                        false,
                        self.codegen_cfg,
                        skip_purple_on_br,
                    );
                }
                Some(builder.ins().iconst(I64, 0))
            }
            BackendRuntimeFastPath::MathSqrt => {
                let x = self.load_operand_as(builder, args.first()?, F64);
                Some(builder.ins().sqrt(x))
            }
            BackendRuntimeFastPath::MathAbsF64 => {
                let x = self.load_operand_as(builder, args.first()?, F64);
                Some(builder.ins().fabs(x))
            }
            BackendRuntimeFastPath::MathFloor => {
                let x = self.load_operand_as(builder, args.first()?, F64);
                Some(builder.ins().floor(x))
            }
            BackendRuntimeFastPath::MathCeil => {
                let x = self.load_operand_as(builder, args.first()?, F64);
                Some(builder.ins().ceil(x))
            }
            BackendRuntimeFastPath::MathAbsI64 => {
                let x = self.load_operand_as(builder, args.first()?, I64);
                Some(builder.ins().iabs(x))
            }
            BackendRuntimeFastPath::MathMinI64 => {
                let a = self.load_operand_as(builder, args.first()?, I64);
                let b = self.load_operand_as(builder, args.get(1)?, I64);
                Some(builder.ins().smin(a, b))
            }
            BackendRuntimeFastPath::MathMaxI64 => {
                let a = self.load_operand_as(builder, args.first()?, I64);
                let b = self.load_operand_as(builder, args.get(1)?, I64);
                Some(builder.ins().smax(a, b))
            }
        }
    }

    fn direct_slot_for_operand(&self, op: &LowOperand) -> Option<(StackSlot, LowStackSlot)> {
        let LowOperandKind::Value(vid) = op.kind else {
            return None;
        };
        let slot_id = self.direct_slot_of.get(&vid)?;
        self.stack_slots.get(slot_id).copied()
    }

    fn is_non_heap_base_operand(&self, op: &LowOperand) -> bool {
        if matches!(
            op.ty,
            LowType::Pointer(LowPointerKind::StructSlot | LowPointerKind::Weak)
        ) {
            return true;
        }
        matches!(op.kind, LowOperandKind::Value(vid) if self.non_heap_base_values.contains(&vid))
    }

    fn emit_checked_mem_load(
        &self,
        builder: &mut FunctionBuilder,
        val_ty: Type,
        base_val: Value,
        offset: i64,
        check_null: i64,
    ) -> Value {
        match check_null {
            0 => emit_clif_ptr_load(builder, val_ty, base_val, offset),
            1 => {
                builder.ins().trapz(base_val, TrapCode::unwrap_user(1));
                emit_clif_ptr_load(builder, val_ty, base_val, offset)
            }
            _ => {
                let zero = builder.ins().iconst(I64, 0);
                let is_null = builder.ins().icmp(IntCC::Equal, base_val, zero);
                let null_bb = builder.create_block();
                let load_bb = builder.create_block();
                let done_bb = builder.create_block();
                builder.append_block_param(done_bb, val_ty);
                builder.ins().brif(is_null, null_bb, &[], load_bb, &[]);

                builder.switch_to_block(null_bb);
                builder.ins().call(self.func_refs["talqor_null_obj_error"], &[]);
                let zero_res = if val_ty == F64 {
                    builder.ins().f64const(0.0)
                } else {
                    builder.ins().iconst(I64, 0)
                };
                jump_with_value(builder, done_bb, zero_res);

                builder.switch_to_block(load_bb);
                let loaded = emit_clif_ptr_load(builder, val_ty, base_val, offset);
                jump_with_value(builder, done_bb, loaded);

                builder.switch_to_block(done_bb);
                builder.block_params(done_bb)[0]
            }
        }
    }

    fn emit_checked_mem_store(
        &self,
        builder: &mut FunctionBuilder,
        val: Value,
        base_val: Value,
        offset: i64,
        check_null: i64,
    ) -> Value {
        match check_null {
            0 => {
                emit_clif_ptr_store(builder, val, base_val, offset);
                builder.ins().iconst(I64, 0)
            }
            1 => {
                builder.ins().trapz(base_val, TrapCode::unwrap_user(1));
                emit_clif_ptr_store(builder, val, base_val, offset);
                builder.ins().iconst(I64, 0)
            }
            _ => {
                let zero = builder.ins().iconst(I64, 0);
                let is_null = builder.ins().icmp(IntCC::Equal, base_val, zero);
                let null_bb = builder.create_block();
                let store_bb = builder.create_block();
                let done_bb = builder.create_block();
                builder.ins().brif(is_null, null_bb, &[], store_bb, &[]);

                builder.switch_to_block(null_bb);
                builder.ins().call(self.func_refs["talqor_null_obj_error"], &[]);
                builder.ins().jump(done_bb, &[]);

                builder.switch_to_block(store_bb);
                emit_clif_ptr_store(builder, val, base_val, offset);
                builder.ins().jump(done_bb, &[]);

                builder.switch_to_block(done_bb);
                builder.ins().iconst(I64, 0)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_checked_obj_store_ptr(
        &self,
        builder: &mut FunctionBuilder,
        base_val: Value,
        offset: i64,
        tag: i64,
        new_val: Value,
        should_retain_new: bool,
        should_release_old: bool,
        needs_null_drop: bool,
        check_null: i64,
        base_is_heap_obj: bool,
        sscc_site: Option<Option<u32>>,
        hazard_probe: Option<(u32, u64)>,
    ) -> Value {
        let emit_store_body = |builder: &mut FunctionBuilder| {
            if should_retain_new {
                emit_clif_retain_if_nonnull(builder, self.func_refs, tag, new_val, self.codegen_cfg);
            }
            let need_old_for_compressed = base_is_heap_obj
                && self.codegen_cfg.cycle_collector.emits_sscc_store_barriers()
                && self.sscc_flags.compress_scc
                && is_cycle_capable_store_tag(tag);
            let old_val = (should_release_old || need_old_for_compressed)
                .then(|| emit_clif_ptr_load(builder, I64, base_val, offset));
            emit_clif_ptr_store(builder, new_val, base_val, offset);
            // Execute compressed-SCC old-value guard BEFORE the store barrier so a major GC
            // triggered inside `talqor_sscc_record_witness` cannot clear `IN_COMPRESSED_SCC`
            // before we inspect it (ADR 0014 Guardrail C).
            if let Some(old_val) = old_val {
                if need_old_for_compressed {
                    emit_low_clif_compressed_scc_old_guard(
                        builder,
                        self.func_refs,
                        runtime::TAG_OBJECT,
                        base_val,
                        tag,
                        old_val,
                        should_release_old,
                        self.is_jit,
                        self.codegen_cfg,
                    );
                } else if should_release_old {
                    emit_low_clif_release_if_nonnull(
                        builder,
                        self.func_refs,
                        tag,
                        old_val,
                        self.is_jit,
                        self.codegen_cfg,
                    );
                }
            }
            if let Some((sid, hflags)) = hazard_probe {
                let tag_v = builder.ins().iconst(I64, tag);
                self.emit_low_clif_hazard_shadow_probe(
                    builder,
                    runtime::TAG_OBJECT,
                    base_val,
                    tag_v,
                    new_val,
                    sid,
                    hflags,
                );
            }
            if let Some(site_id) = sscc_site {
                emit_low_clif_sscc_store_barrier(
                    builder,
                    self.func_refs,
                    runtime::TAG_OBJECT,
                    base_val,
                    site_id,
                    self.sscc_flags.diag_cycles,
                    self.codegen_cfg.inline_arc_fast_paths,
                    self.site_profile_gv,
                );
            }
        };

        match check_null {
            0 => {
                emit_store_body(builder);
                builder.ins().iconst(I64, 0)
            }
            1 => {
                builder.ins().trapz(base_val, TrapCode::unwrap_user(1));
                emit_store_body(builder);
                builder.ins().iconst(I64, 0)
            }
            _ => {
                let zero = builder.ins().iconst(I64, 0);
                let is_null = builder.ins().icmp(IntCC::Equal, base_val, zero);
                let null_bb = builder.create_block();
                let store_bb = builder.create_block();
                let done_bb = builder.create_block();
                builder.ins().brif(is_null, null_bb, &[], store_bb, &[]);

                builder.switch_to_block(null_bb);
                if needs_null_drop {
                    emit_low_clif_release_if_nonnull(
                        builder,
                        self.func_refs,
                        tag,
                        new_val,
                        self.is_jit,
                        self.codegen_cfg,
                    );
                }
                builder.ins().call(self.func_refs["talqor_null_obj_error"], &[]);
                builder.ins().jump(done_bb, &[]);

                builder.switch_to_block(store_bb);
                emit_store_body(builder);
                builder.ins().jump(done_bb, &[]);

                builder.switch_to_block(done_bb);
                builder.ins().iconst(I64, 0)
            }
        }
    }

    fn emit_low_typed_list_load(
        &self,
        builder: &mut FunctionBuilder,
        val_ty: Type,
        retain_tag: Option<i64>,
        list_val: Value,
        idx_val: Value,
        check_mode: i64,
    ) -> Value {
        match check_mode {
            0 => {
                let elem_ptr = emit_clif_typed_list_elem_ptr(builder, list_val, idx_val);
                let loaded = builder.ins().load(val_ty, MemFlags::new(), elem_ptr, 0);
                if let Some(tag) = retain_tag {
                    emit_clif_retain_if_nonnull(
                        builder,
                        self.func_refs,
                        tag,
                        loaded,
                        self.codegen_cfg,
                    );
                }
                loaded
            }
            1 => {
                let (norm, ok) = emit_clif_typed_list_bounds_check(builder, list_val, idx_val);
                let hit_bb = builder.create_block();
                let miss_bb = builder.create_block();
                let done_bb = builder.create_block();
                builder.append_block_param(done_bb, val_ty);
                builder.ins().brif(ok, hit_bb, &[], miss_bb, &[]);

                builder.switch_to_block(miss_bb);
                let zero_res = if val_ty == F64 {
                    builder.ins().f64const(0.0)
                } else {
                    builder.ins().iconst(I64, 0)
                };
                jump_with_value(builder, done_bb, zero_res);

                builder.switch_to_block(hit_bb);
                let elem_ptr = emit_clif_typed_list_elem_ptr(builder, list_val, norm);
                let loaded = builder.ins().load(val_ty, MemFlags::new(), elem_ptr, 0);
                if let Some(tag) = retain_tag {
                    emit_clif_retain_if_nonnull(
                        builder,
                        self.func_refs,
                        tag,
                        loaded,
                        self.codegen_cfg,
                    );
                }
                jump_with_value(builder, done_bb, loaded);

                builder.switch_to_block(done_bb);
                builder.block_params(done_bb)[0]
            }
            _ => {
                let zero = builder.ins().iconst(I64, 0);
                let is_null = builder.ins().icmp(IntCC::Equal, list_val, zero);
                let bounds_bb = builder.create_block();
                let hit_bb = builder.create_block();
                let miss_bb = builder.create_block();
                let done_bb = builder.create_block();
                builder.append_block_param(done_bb, val_ty);
                builder.ins().brif(is_null, miss_bb, &[], bounds_bb, &[]);

                builder.switch_to_block(bounds_bb);
                let (norm, ok) = emit_clif_typed_list_bounds_check(builder, list_val, idx_val);
                builder.ins().brif(ok, hit_bb, &[], miss_bb, &[]);

                builder.switch_to_block(miss_bb);
                let zero_res = if val_ty == F64 {
                    builder.ins().f64const(0.0)
                } else {
                    builder.ins().iconst(I64, 0)
                };
                jump_with_value(builder, done_bb, zero_res);

                builder.switch_to_block(hit_bb);
                let elem_ptr = emit_clif_typed_list_elem_ptr(builder, list_val, norm);
                let loaded = builder.ins().load(val_ty, MemFlags::new(), elem_ptr, 0);
                if let Some(tag) = retain_tag {
                    emit_clif_retain_if_nonnull(
                        builder,
                        self.func_refs,
                        tag,
                        loaded,
                        self.codegen_cfg,
                    );
                }
                jump_with_value(builder, done_bb, loaded);

                builder.switch_to_block(done_bb);
                builder.block_params(done_bb)[0]
            }
        }
    }

    fn emit_low_typed_list_scalar_store(
        &self,
        builder: &mut FunctionBuilder,
        list_val: Value,
        idx_val: Value,
        val: Value,
        check_mode: i64,
    ) -> Value {
        match check_mode {
            0 => {
                let elem_ptr = emit_clif_typed_list_elem_ptr(builder, list_val, idx_val);
                builder.ins().store(MemFlags::new(), val, elem_ptr, 0);
                builder.ins().iconst(I64, 0)
            }
            1 => {
                let (norm, ok) = emit_clif_typed_list_bounds_check(builder, list_val, idx_val);
                let hit_bb = builder.create_block();
                let done_bb = builder.create_block();
                builder.ins().brif(ok, hit_bb, &[], done_bb, &[]);

                builder.switch_to_block(hit_bb);
                let elem_ptr = emit_clif_typed_list_elem_ptr(builder, list_val, norm);
                builder.ins().store(MemFlags::new(), val, elem_ptr, 0);
                builder.ins().jump(done_bb, &[]);

                builder.switch_to_block(done_bb);
                builder.ins().iconst(I64, 0)
            }
            _ => {
                let zero = builder.ins().iconst(I64, 0);
                let is_null = builder.ins().icmp(IntCC::Equal, list_val, zero);
                let bounds_bb = builder.create_block();
                let hit_bb = builder.create_block();
                let done_bb = builder.create_block();
                builder.ins().brif(is_null, done_bb, &[], bounds_bb, &[]);

                builder.switch_to_block(bounds_bb);
                let (norm, ok) = emit_clif_typed_list_bounds_check(builder, list_val, idx_val);
                builder.ins().brif(ok, hit_bb, &[], done_bb, &[]);

                builder.switch_to_block(hit_bb);
                let elem_ptr = emit_clif_typed_list_elem_ptr(builder, list_val, norm);
                builder.ins().store(MemFlags::new(), val, elem_ptr, 0);
                builder.ins().jump(done_bb, &[]);

                builder.switch_to_block(done_bb);
                builder.ins().iconst(I64, 0)
            }
        }
    }

    fn emit_low_packed_bool_list_load(
        &self,
        builder: &mut FunctionBuilder,
        list_val: Value,
        idx_val: Value,
        check_mode: i64,
    ) -> Value {
        match check_mode {
            0 => {
                let elem_ptr = emit_clif_packed_bool_elem_ptr(builder, list_val, idx_val);
                builder.ins().uload8(I64, MemFlags::new(), elem_ptr, 0)
            }
            1 => {
                let (norm, ok) = emit_clif_typed_list_bounds_check(builder, list_val, idx_val);
                let hit_bb = builder.create_block();
                let miss_bb = builder.create_block();
                let done_bb = builder.create_block();
                builder.append_block_param(done_bb, I64);
                builder.ins().brif(ok, hit_bb, &[], miss_bb, &[]);

                builder.switch_to_block(miss_bb);
                let zero_res = builder.ins().iconst(I64, 0);
                jump_with_value(builder, done_bb, zero_res);

                builder.switch_to_block(hit_bb);
                let elem_ptr = emit_clif_packed_bool_elem_ptr(builder, list_val, norm);
                let loaded = builder.ins().uload8(I64, MemFlags::new(), elem_ptr, 0);
                jump_with_value(builder, done_bb, loaded);

                builder.switch_to_block(done_bb);
                builder.block_params(done_bb)[0]
            }
            _ => {
                let zero = builder.ins().iconst(I64, 0);
                let is_null = builder.ins().icmp(IntCC::Equal, list_val, zero);
                let bounds_bb = builder.create_block();
                let hit_bb = builder.create_block();
                let miss_bb = builder.create_block();
                let done_bb = builder.create_block();
                builder.append_block_param(done_bb, I64);
                builder.ins().brif(is_null, miss_bb, &[], bounds_bb, &[]);

                builder.switch_to_block(bounds_bb);
                let (norm, ok) = emit_clif_typed_list_bounds_check(builder, list_val, idx_val);
                builder.ins().brif(ok, hit_bb, &[], miss_bb, &[]);

                builder.switch_to_block(miss_bb);
                let zero_res = builder.ins().iconst(I64, 0);
                jump_with_value(builder, done_bb, zero_res);

                builder.switch_to_block(hit_bb);
                let elem_ptr = emit_clif_packed_bool_elem_ptr(builder, list_val, norm);
                let loaded = builder.ins().uload8(I64, MemFlags::new(), elem_ptr, 0);
                jump_with_value(builder, done_bb, loaded);

                builder.switch_to_block(done_bb);
                builder.block_params(done_bb)[0]
            }
        }
    }

    fn emit_low_packed_bool_list_store(
        &self,
        builder: &mut FunctionBuilder,
        list_val: Value,
        idx_val: Value,
        val: Value,
        check_mode: i64,
    ) -> Value {
        let nz = builder.ins().icmp_imm(IntCC::NotEqual, val, 0);
        let norm_val = builder.ins().uextend(I64, nz);
        match check_mode {
            0 => {
                let elem_ptr = emit_clif_packed_bool_elem_ptr(builder, list_val, idx_val);
                builder.ins().istore8(MemFlags::new(), norm_val, elem_ptr, 0);
                builder.ins().iconst(I64, 0)
            }
            1 => {
                let (norm, ok) = emit_clif_typed_list_bounds_check(builder, list_val, idx_val);
                let hit_bb = builder.create_block();
                let done_bb = builder.create_block();
                builder.ins().brif(ok, hit_bb, &[], done_bb, &[]);

                builder.switch_to_block(hit_bb);
                let elem_ptr = emit_clif_packed_bool_elem_ptr(builder, list_val, norm);
                builder.ins().istore8(MemFlags::new(), norm_val, elem_ptr, 0);
                builder.ins().jump(done_bb, &[]);

                builder.switch_to_block(done_bb);
                builder.ins().iconst(I64, 0)
            }
            _ => {
                let zero = builder.ins().iconst(I64, 0);
                let is_null = builder.ins().icmp(IntCC::Equal, list_val, zero);
                let bounds_bb = builder.create_block();
                let hit_bb = builder.create_block();
                let done_bb = builder.create_block();
                builder.ins().brif(is_null, done_bb, &[], bounds_bb, &[]);

                builder.switch_to_block(bounds_bb);
                let (norm, ok) = emit_clif_typed_list_bounds_check(builder, list_val, idx_val);
                builder.ins().brif(ok, hit_bb, &[], done_bb, &[]);

                builder.switch_to_block(hit_bb);
                let elem_ptr = emit_clif_packed_bool_elem_ptr(builder, list_val, norm);
                builder.ins().istore8(MemFlags::new(), norm_val, elem_ptr, 0);
                builder.ins().jump(done_bb, &[]);

                builder.switch_to_block(done_bb);
                builder.ins().iconst(I64, 0)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_low_typed_list_store_ptr(
        &self,
        builder: &mut FunctionBuilder,
        list_val: Value,
        idx_val: Value,
        tag: i64,
        new_val: Value,
        is_const_zero: bool,
        store_flags: i64,
        check_mode: i64,
        sscc_site: Option<Option<u32>>,
        hazard_probe: Option<(u32, u64)>,
    ) -> Value {
        let retain_bit = (store_flags & runtime::ARC_STORE_FLAG_RETAIN_NEW) != 0;
        let should_retain_new = retain_bit && !is_const_zero;
        let should_release_old = (store_flags & runtime::ARC_STORE_FLAG_SKIP_RELEASE_OLD) == 0;
        let needs_oob_drop = !retain_bit && !is_const_zero;
        let need_old_for_compressed =
            self.codegen_cfg.cycle_collector.emits_sscc_store_barriers()
                && self.sscc_flags.compress_scc
                && is_cycle_capable_store_tag(tag);

        let emit_hit = |builder: &mut FunctionBuilder, norm_idx: Value| {
            if should_retain_new {
                emit_clif_retain_if_nonnull(builder, self.func_refs, tag, new_val, self.codegen_cfg);
            }
            let elem_ptr = emit_clif_typed_list_elem_ptr(builder, list_val, norm_idx);
            let old_val = (should_release_old || need_old_for_compressed)
                .then(|| builder.ins().load(I64, MemFlags::new(), elem_ptr, 0));
            builder.ins().store(MemFlags::new(), new_val, elem_ptr, 0);
            // Run compressed-SCC old-value guard BEFORE the store barrier (ADR 0014 Guardrail C).
            if let Some(old_val) = old_val {
                if need_old_for_compressed {
                    emit_low_clif_compressed_scc_old_guard(
                        builder,
                        self.func_refs,
                        runtime::TAG_LIST,
                        list_val,
                        tag,
                        old_val,
                        should_release_old,
                        self.is_jit,
                        self.codegen_cfg,
                    );
                } else if should_release_old {
                    emit_low_clif_release_if_nonnull(
                        builder,
                        self.func_refs,
                        tag,
                        old_val,
                        self.is_jit,
                        self.codegen_cfg,
                    );
                }
            }
            if let Some((sid, hflags)) = hazard_probe {
                let tag_v = builder.ins().iconst(I64, tag);
                self.emit_low_clif_hazard_shadow_probe(
                    builder,
                    runtime::TAG_LIST,
                    list_val,
                    tag_v,
                    new_val,
                    sid,
                    hflags,
                );
            }
            if let Some(site_id) = sscc_site {
                emit_low_clif_sscc_store_barrier(
                    builder,
                    self.func_refs,
                    runtime::TAG_LIST,
                    list_val,
                    site_id,
                    self.sscc_flags.diag_cycles,
                    self.codegen_cfg.inline_arc_fast_paths,
                    self.site_profile_gv,
                );
            }
        };

        match check_mode {
            0 => {
                emit_hit(builder, idx_val);
                builder.ins().iconst(I64, 0)
            }
            1 => {
                let (norm, ok) = emit_clif_typed_list_bounds_check(builder, list_val, idx_val);
                let hit_bb = builder.create_block();
                let oob_drop_opt = needs_oob_drop.then(|| builder.create_block());
                let done_bb = builder.create_block();
                let miss_target = oob_drop_opt.unwrap_or(done_bb);
                builder.ins().brif(ok, hit_bb, &[], miss_target, &[]);

                builder.switch_to_block(hit_bb);
                emit_hit(builder, norm);
                builder.ins().jump(done_bb, &[]);

                if let Some(oob_bb) = oob_drop_opt {
                    builder.switch_to_block(oob_bb);
                    emit_low_clif_release_if_nonnull(
                        builder,
                        self.func_refs,
                        tag,
                        new_val,
                        self.is_jit,
                        self.codegen_cfg,
                    );
                    builder.ins().jump(done_bb, &[]);
                }

                builder.switch_to_block(done_bb);
                builder.ins().iconst(I64, 0)
            }
            _ => {
                let zero = builder.ins().iconst(I64, 0);
                let is_null = builder.ins().icmp(IntCC::Equal, list_val, zero);
                let bounds_bb = builder.create_block();
                let hit_bb = builder.create_block();
                let oob_drop_opt = needs_oob_drop.then(|| builder.create_block());
                let done_bb = builder.create_block();
                let miss_target = oob_drop_opt.unwrap_or(done_bb);
                builder.ins().brif(is_null, miss_target, &[], bounds_bb, &[]);

                builder.switch_to_block(bounds_bb);
                let (norm, ok) = emit_clif_typed_list_bounds_check(builder, list_val, idx_val);
                builder.ins().brif(ok, hit_bb, &[], miss_target, &[]);

                builder.switch_to_block(hit_bb);
                emit_hit(builder, norm);
                builder.ins().jump(done_bb, &[]);

                if let Some(oob_bb) = oob_drop_opt {
                    builder.switch_to_block(oob_bb);
                    emit_low_clif_release_if_nonnull(
                        builder,
                        self.func_refs,
                        tag,
                        new_val,
                        self.is_jit,
                        self.codegen_cfg,
                    );
                    builder.ins().jump(done_bb, &[]);
                }

                builder.switch_to_block(done_bb);
                builder.ins().iconst(I64, 0)
            }
        }
    }
}

// ---------------------------------------------------------------------------
// SSCC pure-acyclic decref, inline store-barrier, and compressed-SCC old guard
// ---------------------------------------------------------------------------

/// Null-safe ARC release honoring Milestone 3C SSCC pure-acyclic decref:
/// - Under `CycleCollectorMode::Sscc` (when `!is_jit && inline_arc_fast_paths`):
///   `if rc > 1 { rc -= 1; } else { call talqor_arc_release(tag, val); }` with ZERO
///   `+16 vtable_ptr` or `+40 flags` load (avoiding bit-4 `IN_COMPRESSED_SCC` aliasing).
/// - Under `BrFixed` / `BrAdaptive`: preserves existing `+16 & 5` / `+40 & 66` fast-dec.
fn emit_low_clif_release_if_nonnull(
    builder: &mut FunctionBuilder,
    func_refs: &HashMap<String, FuncRef>,
    tag: i64,
    val: Value,
    is_jit: bool,
    codegen_cfg: crate::CodegenRuntimeConfig,
) {
    emit_low_clif_release_if_nonnull_filtered(
        builder,
        func_refs,
        tag,
        val,
        is_jit,
        codegen_cfg,
        false,
    );
}

fn emit_low_clif_release_if_nonnull_filtered(
    builder: &mut FunctionBuilder,
    func_refs: &HashMap<String, FuncRef>,
    tag: i64,
    val: Value,
    is_jit: bool,
    codegen_cfg: crate::CodegenRuntimeConfig,
    skip_purple_on_br: bool,
) {
    let zero = builder.ins().iconst(I64, 0);
    let is_nonnull = builder.ins().icmp(IntCC::NotEqual, val, zero);
    let release_bb = builder.create_block();
    let cont_bb = builder.create_block();
    builder.ins().brif(is_nonnull, release_bb, &[], cont_bb, &[]);

    builder.switch_to_block(release_bb);
    let release_rt_fn = if skip_purple_on_br && !codegen_cfg.cycle_collector.is_sscc_family() {
        "talqor_arc_release_live_root_filtered"
    } else {
        "talqor_arc_release"
    };
    let eligible_tag = tag == runtime::TAG_OBJECT
        || (tag == runtime::TAG_LIST && codegen_cfg.inline_list_release);
    if !is_jit && codegen_cfg.inline_arc_fast_paths && eligible_tag {
        let rc = builder.ins().load(I64, MemFlags::new(), val, 0);
        let one = builder.ins().iconst(I64, 1);
        let rc_gt_1 = builder.ins().icmp(IntCC::SignedGreaterThan, rc, one);

        let skip_br_flags_check =
            codegen_cfg.cycle_collector.is_sscc_family() || skip_purple_on_br;
        let can_fast_dec = if skip_br_flags_check {
            // SSCC or Joisha live-root-filtered BR: skip flags check & purple enqueue for rc > 1.
            rc_gt_1
        } else {
            let (flags_off, fast_mask) = if tag == runtime::TAG_OBJECT {
                (
                    TALQOR_OBJ_VTABLE_PTR_OFFSET,
                    runtime::HDR_VTABLE_FAST_DEC_MASK as i64,
                )
            } else {
                (
                    TALQOR_LIST_FLAGS_OFFSET,
                    runtime::LIST_FLAG_FAST_DEC_MASK as i64,
                )
            };
            let flags = builder.ins().load(I64, MemFlags::new(), val, flags_off);
            let masked = builder.ins().band_imm(flags, fast_mask);
            let flag_ok = builder.ins().icmp(IntCC::NotEqual, masked, zero);
            builder.ins().band(rc_gt_1, flag_ok)
        };

        let fast_dec_bb = builder.create_block();
        let slow_rel_bb = builder.create_block();
        builder
            .ins()
            .brif(can_fast_dec, fast_dec_bb, &[], slow_rel_bb, &[]);

        builder.switch_to_block(fast_dec_bb);
        let next_rc = builder.ins().isub(rc, one);
        builder.ins().store(MemFlags::new(), next_rc, val, 0);
        builder.ins().jump(cont_bb, &[]);

        builder.switch_to_block(slow_rel_bb);
        let tag_val = builder.ins().iconst(I64, tag);
        // When `skip_br_flags_check` is true, `slow_rel_bb` is reached ONLY on `rc <= 1`
        // (destruction only), so call `talqor_arc_release` directly in timed builds.
        let slow_rt_fn = if skip_br_flags_check {
            "talqor_arc_release"
        } else {
            release_rt_fn
        };
        builder
            .ins()
            .call(func_refs[slow_rt_fn], &[tag_val, val]);
        builder.ins().jump(cont_bb, &[]);
    } else {
        let tag_val = builder.ins().iconst(I64, tag);
        builder
            .ins()
            .call(func_refs[release_rt_fn], &[tag_val, val]);
        builder.ins().jump(cont_bb, &[]);
    }

    builder.switch_to_block(cont_bb);
}

/// Null-guarded wrapper around [`emit_low_clif_sscc_store_barrier`] for runtime-call
/// paths where the receiver pointer may be null (`0`) without trapping.
#[allow(clippy::too_many_arguments)]
fn emit_low_clif_sscc_store_barrier_null_guarded(
    builder: &mut FunctionBuilder,
    func_refs: &HashMap<String, FuncRef>,
    rx_tag: i64,
    rx_val: Value,
    site_id: Option<u32>,
    diag_cycles: bool,
    allow_inline: bool,
    site_profile_gv: Option<(GlobalValue, usize)>,
) {
    let zero = builder.ins().iconst(I64, 0);
    let is_nonnull = builder.ins().icmp(IntCC::NotEqual, rx_val, zero);
    let barrier_bb = builder.create_block();
    let cont_bb = builder.create_block();
    builder
        .ins()
        .brif(is_nonnull, barrier_bb, &[], cont_bb, &[]);

    builder.switch_to_block(barrier_bb);
    emit_low_clif_sscc_store_barrier(
        builder,
        func_refs,
        rx_tag,
        rx_val,
        site_id,
        diag_cycles,
        allow_inline,
        site_profile_gv,
    );
    builder.ins().jump(cont_bb, &[]);

    builder.switch_to_block(cont_bb);
}

/// Inline-guarded SSCC store barrier on a non-witnessed strong heap store into `(rx_tag, rx_val)`.
///
/// Caller must guarantee `rx_val != 0` when `allow_inline` is true.
#[allow(clippy::too_many_arguments)]
fn emit_low_clif_sscc_store_barrier(
    builder: &mut FunctionBuilder,
    func_refs: &HashMap<String, FuncRef>,
    rx_tag: i64,
    rx_val: Value,
    site_id: Option<u32>,
    diag_cycles: bool,
    allow_inline: bool,
    site_profile_gv: Option<(GlobalValue, usize)>,
) {
    if let (Some((gv, site_count)), Some(sid_u32)) = (site_profile_gv, site_id) {
        if (sid_u32 as usize) < site_count {
            let base = builder.ins().global_value(I64, gv);
            let byte_off = (sid_u32 as i64).saturating_mul(8);
            let slot_addr = if byte_off == 0 {
                base
            } else {
                builder.ins().iadd_imm(base, byte_off)
            };
            let cur = builder.ins().load(I64, MemFlags::new(), slot_addr, 0);
            let next = builder.ins().iadd_imm(cur, 1);
            builder.ins().store(MemFlags::new(), next, slot_addr, 0);
        }
    }
    let emit_call = |builder: &mut FunctionBuilder| {
        let tag_v = builder.ins().iconst(I64, rx_tag);
        if diag_cycles {
            if let Some(sid_u32) = site_id {
                if let Some(&fref) = func_refs.get("talqor_sscc_record_witness_site") {
                    let sid = builder.ins().iconst(I64, i64::from(sid_u32));
                    builder.ins().call(fref, &[tag_v, rx_val, sid]);
                    return;
                }
            }
        }
        builder
            .ins()
            .call(func_refs["talqor_sscc_record_witness"], &[tag_v, rx_val]);
    };

    let inline_bit = if !allow_inline {
        None
    } else if rx_tag == runtime::TAG_OBJECT {
        Some((TALQOR_OBJ_VTABLE_PTR_OFFSET, runtime::HDR_VTABLE_FLAG_IN_WITNESS))
    } else if rx_tag == runtime::TAG_LIST {
        Some((
            TALQOR_LIST_FLAGS_OFFSET,
            runtime::LIST_FLAG_GC_BUFFERED as i64,
        ))
    } else {
        None
    };

    if let Some((hdr_off, witness_bit)) = inline_bit {
        let zero = builder.ins().iconst(I64, 0);
        let hdr = builder.ins().load(I64, MemFlags::new(), rx_val, hdr_off);
        let masked = builder.ins().band_imm(hdr, witness_bit);
        let not_witnessed = builder.ins().icmp(IntCC::Equal, masked, zero);
        let record_bb = builder.create_block();
        let cont_bb = builder.create_block();
        builder
            .ins()
            .brif(not_witnessed, record_bb, &[], cont_bb, &[]);

        builder.switch_to_block(record_bb);
        emit_call(builder);
        builder.ins().jump(cont_bb, &[]);

        builder.switch_to_block(cont_bb);
    } else {
        emit_call(builder);
    }
}

/// Under `--sscc-compress-scc`, overwriting a heap slot of a receiver flagged with
/// `IN_COMPRESSED_SCC` must re-witness `old_val` into `S_NEW` before/without dropping it
/// (even when `ARC_STORE_FLAG_SKIP_RELEASE_OLD` is set, per ADR 0014 Guardrail C / `#45`).
#[allow(clippy::too_many_arguments)]
fn emit_low_clif_compressed_scc_old_guard(
    builder: &mut FunctionBuilder,
    func_refs: &HashMap<String, FuncRef>,
    rx_tag: i64,
    rx_val: Value,
    old_tag: i64,
    old_val: Value,
    should_release_old: bool,
    is_jit: bool,
    codegen_cfg: crate::CodegenRuntimeConfig,
) {
    let (hdr_off, comp_bit) = if rx_tag == runtime::TAG_OBJECT {
        (
            TALQOR_OBJ_VTABLE_PTR_OFFSET,
            runtime::HDR_VTABLE_FLAG_IN_COMPRESSED_SCC,
        )
    } else {
        (
            TALQOR_LIST_FLAGS_OFFSET,
            runtime::LIST_FLAG_IN_COMPRESSED_SCC as i64,
        )
    };
    let zero = builder.ins().iconst(I64, 0);
    let hdr = builder.ins().load(I64, MemFlags::new(), rx_val, hdr_off);
    let is_comp = builder.ins().band_imm(hdr, comp_bit);
    let comp_nz = builder.ins().icmp(IntCC::NotEqual, is_comp, zero);
    let guard_bb = builder.create_block();
    let normal_bb = builder.create_block();
    let done_bb = builder.create_block();
    builder.ins().brif(comp_nz, guard_bb, &[], normal_bb, &[]);

    builder.switch_to_block(guard_bb);
    let old_nonnull = builder.ins().icmp(IntCC::NotEqual, old_val, zero);
    let witness_old_bb = builder.create_block();
    builder
        .ins()
        .brif(old_nonnull, witness_old_bb, &[], normal_bb, &[]);

    builder.switch_to_block(witness_old_bb);
    let old_tag_v = builder.ins().iconst(I64, old_tag);
    let deferred_ref = func_refs
        .get("talqor_sscc_record_witness_deferred")
        .copied()
        .unwrap_or(func_refs["talqor_sscc_record_witness"]);
    if should_release_old {
        if let Some(&guard_ref) = func_refs.get("talqor_sscc_release_and_guard_compressed") {
            let rx_tag_v = builder.ins().iconst(I64, rx_tag);
            builder
                .ins()
                .call(guard_ref, &[rx_tag_v, rx_val, old_tag_v, old_val]);
            builder.ins().jump(done_bb, &[]);
        } else {
            builder.ins().call(deferred_ref, &[old_tag_v, old_val]);
            builder.ins().jump(normal_bb, &[]);
        }
    } else {
        // `SKIP_RELEASE_OLD` path: old value was moved elsewhere, still witness it in `S_NEW`
        // (deferred so GC cannot flush before mu_5 witnesses the receiver).
        builder.ins().call(deferred_ref, &[old_tag_v, old_val]);
        builder.ins().jump(done_bb, &[]);
    }

    builder.switch_to_block(normal_bb);
    if should_release_old {
        emit_low_clif_release_if_nonnull(
            builder,
            func_refs,
            old_tag,
            old_val,
            is_jit,
            codegen_cfg,
        );
    }
    builder.ins().jump(done_bb, &[]);

    builder.switch_to_block(done_bb);
}

// ---------------------------------------------------------------------------
// Helpers: RPO traversal, StackSlot provenance, constant predicates
// ---------------------------------------------------------------------------

#[inline]
fn emit_clif_packed_bool_elem_ptr(
    builder: &mut FunctionBuilder,
    list_val: Value,
    idx_val: Value,
) -> Value {
    let data_ptr = builder.ins().load(
        I64,
        MemFlags::new(),
        list_val,
        TALQOR_LIST_DATA_PTR_OFFSET,
    );
    builder.ins().iadd(data_ptr, idx_val)
}

#[inline]
fn const_int_low(op: &LowOperand) -> Option<i64> {
    match op.kind {
        LowOperandKind::ConstInt(v) => Some(v),
        _ => None,
    }
}

#[inline]
fn is_const_zero_low(op: &LowOperand) -> bool {
    matches!(op.kind, LowOperandKind::ConstInt(0))
}

#[inline]
pub(super) fn is_cycle_capable_store_tag(tag: i64) -> bool {
    runtime::is_cycle_capable_elem_tag(tag)
        || tag == runtime::TAG_UNKNOWN_ANY
        || tag == runtime::TAG_UNKNOWN_ANY_CONSUME
}

/// Maps concrete ARC-managed `LowPointerKind`s to their runtime `TAG_*` constant.
/// Returns `None` for non-ARC (`StructSlot`) or untagged (`Exception`, `Opaque`) kinds
/// so callers fail closed instead of retaining stack slots or passing `TAG_UNKNOWN_ANY`.
#[inline]
pub(super) fn low_pointer_kind_to_tag(kind: LowPointerKind) -> Option<i64> {
    match kind {
        LowPointerKind::String | LowPointerKind::TextSink => Some(runtime::TAG_STRING),
        LowPointerKind::Object => Some(runtime::TAG_OBJECT),
        LowPointerKind::List | LowPointerKind::Buffer | LowPointerKind::Slice => {
            Some(runtime::TAG_LIST)
        }
        LowPointerKind::Tuple => Some(runtime::TAG_TUPLE),
        LowPointerKind::Dict => Some(runtime::TAG_DICT),
        LowPointerKind::Vector => Some(runtime::TAG_VECTOR),
        LowPointerKind::Closure => Some(runtime::TAG_CLOSURE),
        LowPointerKind::Iterator => Some(runtime::TAG_ITERATOR),
        LowPointerKind::Task | LowPointerKind::TaskFrame => Some(runtime::TAG_TASK),
        LowPointerKind::PyObject => Some(runtime::TAG_PYOBJECT),
        LowPointerKind::Tensor => Some(runtime::TAG_TENSOR),
        LowPointerKind::Weak => Some(runtime::TAG_WEAK),
        LowPointerKind::StructSlot | LowPointerKind::Exception | LowPointerKind::Opaque => None,
    }
}

fn collect_direct_stack_slot_values(func: &LowFunction) -> HashMap<LowValueId, u32> {
    let mut direct: HashMap<LowValueId, u32> = HashMap::new();
    for block in &func.blocks {
        for inst in &block.instructions {
            if let LowOp::StackSlotAddr { slot_id } = inst.op {
                direct.insert(inst.result, slot_id);
            }
        }
    }
    if direct.is_empty() {
        return direct;
    }
    let mut changed = true;
    while changed {
        changed = false;
        for block in &func.blocks {
            for param in &block.params {
                if direct.contains_key(&param.value) || param.incoming.is_empty() {
                    continue;
                }
                let mut common_slot: Option<u32> = None;
                let mut all_match = true;
                for (_, inc_op) in &param.incoming {
                    let LowOperandKind::Value(inc_val) = inc_op.kind else {
                        all_match = false;
                        break;
                    };
                    if let Some(&sid) = direct.get(&inc_val) {
                        if let Some(prev) = common_slot {
                            if prev != sid {
                                all_match = false;
                                break;
                            }
                        } else {
                            common_slot = Some(sid);
                        }
                    } else {
                        all_match = false;
                        break;
                    }
                }
                if all_match {
                    if let Some(sid) = common_slot {
                        direct.insert(param.value, sid);
                        changed = true;
                    }
                }
            }
            for inst in &block.instructions {
                if let LowOp::Copy(LowOperand {
                    kind: LowOperandKind::Value(src),
                    ..
                }) = inst.op
                {
                    if let Some(&slot_id) = direct.get(&src) {
                        if direct.insert(inst.result, slot_id).is_none() {
                            changed = true;
                        }
                    }
                }
            }
        }
    }
    direct
}

/// Collects every `LowValueId` that may hold a headerless stack/interior/weak pointer
/// (`StructSlot`, `Weak`, hidden `__sret` param 0, `StackSlotAddr`, or `PtrOffset`), propagated
/// conservatively across `LowOp::Copy` and `LowBlock.params`.
pub(super) fn collect_non_heap_base_values(func: &LowFunction) -> HashSet<LowValueId> {
    let mut non_heap: HashSet<LowValueId> = HashSet::new();
    for val in &func.values {
        if matches!(
            val.ty,
            LowType::Pointer(LowPointerKind::StructSlot | LowPointerKind::Weak)
        ) || (func.signature.is_sret
            && matches!(val.definition, LowValueDefinition::Parameter { index: 0 }))
        {
            non_heap.insert(val.id);
        }
    }
    for block in &func.blocks {
        for inst in &block.instructions {
            match &inst.op {
                LowOp::StackSlotAddr { .. } => {
                    non_heap.insert(inst.result);
                }
                LowOp::Call {
                    callee: LowCallee::Runtime(name),
                    ..
                } if matches!(
                    name.as_str(),
                    "talqor_intrinsic_ptr_offset" | "talqor_intrinsic_struct_stack_alloc"
                ) =>
                {
                    non_heap.insert(inst.result);
                }
                _ => {}
            }
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for block in &func.blocks {
            for param in &block.params {
                if !non_heap.contains(&param.value)
                    && param.incoming.iter().any(|(_, inc_op)| {
                        matches!(
                            inc_op.ty,
                            LowType::Pointer(LowPointerKind::StructSlot | LowPointerKind::Weak)
                        ) || matches!(
                            inc_op.kind,
                            LowOperandKind::Value(inc) if non_heap.contains(&inc)
                        )
                    })
                {
                    non_heap.insert(param.value);
                    changed = true;
                }
            }
            for inst in &block.instructions {
                if let LowOp::Copy(LowOperand {
                    kind: LowOperandKind::Value(src),
                    ..
                }) = inst.op
                {
                    if non_heap.contains(&src) && non_heap.insert(inst.result) {
                        changed = true;
                    }
                }
            }
        }
    }
    non_heap
}

fn compute_low_rpo(blocks: &[LowBlock], index_by_id: &HashMap<BlockId, usize>) -> Vec<usize> {
    if blocks.is_empty() {
        return Vec::new();
    }
    let mut visited = HashSet::with_capacity(blocks.len());
    let mut postorder = Vec::with_capacity(blocks.len());
    let mut stack: Vec<(usize, bool)> = vec![(0, false)];
    while let Some((idx, expanded)) = stack.pop() {
        if expanded {
            postorder.push(idx);
            continue;
        }
        if !visited.insert(idx) {
            continue;
        }
        stack.push((idx, true));
        match &blocks[idx].terminator {
            LowTerminator::Goto(t) => {
                if let Some(&ti) = index_by_id.get(t) {
                    if !visited.contains(&ti) {
                        stack.push((ti, false));
                    }
                }
            }
            LowTerminator::Branch {
                then_block,
                else_block,
                ..
            } => {
                if let Some(&ei) = index_by_id.get(else_block) {
                    if !visited.contains(&ei) {
                        stack.push((ei, false));
                    }
                }
                if let Some(&ti) = index_by_id.get(then_block) {
                    if !visited.contains(&ti) {
                        stack.push((ti, false));
                    }
                }
            }
            LowTerminator::Return(_) | LowTerminator::ReturnVoid => {}
        }
    }
    postorder.reverse();
    postorder
}

/// Returns `true` if `inst` has observable side effects, may trap (integer `Div`/`Mod`),
/// or carries attached `inline_struct_barriers`, and therefore must always be emitted.
#[inline]
fn inst_is_must_keep(
    func: &LowFunction,
    block_id: BlockId,
    inst_idx: usize,
    inst: &LowInstruction,
) -> bool {
    inst.effect != LowEffectKind::Pure
        || matches!(
            inst.op,
            LowOp::Binary {
                op: crate::ast::BinaryOp::Div | crate::ast::BinaryOp::Mod,
                ..
            }
        )
        || func
            .inline_struct_barriers
            .contains_key(&(block_id, inst_idx))
}

/// Backward liveness over reachable `LowBlock`s to prune dead unpruned Cytron `LowBlockParam`s
/// and dead pure instructions before Cranelift lowering / `regalloc2`.
fn compute_live_values(func: &LowFunction, rpo_indices: &[usize]) -> HashSet<LowValueId> {
    let mut inst_by_result: Vec<Option<&LowOp>> = vec![None; func.values.len()];
    let mut param_by_value: Vec<Option<&LowBlockParam>> = vec![None; func.values.len()];
    for &b_idx in rpo_indices {
        let block = &func.blocks[b_idx];
        for bp in &block.params {
            param_by_value[bp.value as usize] = Some(bp);
        }
        for inst in &block.instructions {
            inst_by_result[inst.result as usize] = Some(&inst.op);
        }
    }

    let mut live: HashSet<LowValueId> = HashSet::new();
    let mut worklist: Vec<LowValueId> = Vec::new();
    let mark_operand = |op: &LowOperand, live: &mut HashSet<LowValueId>, wl: &mut Vec<LowValueId>| {
        if let LowOperandKind::Value(vid) = op.kind {
            if live.insert(vid) {
                wl.push(vid);
            }
        }
    };

    for barriers in func.inline_struct_barriers.values() {
        for b in barriers {
            if live.insert(b.root) {
                worklist.push(b.root);
            }
        }
    }

    for &b_idx in rpo_indices {
        let block = &func.blocks[b_idx];
        for (inst_idx, inst) in block.instructions.iter().enumerate() {
            if inst_is_must_keep(func, block.id, inst_idx, inst) {
                visit_clif_low_op_operands(&inst.op, &mut |op| {
                    mark_operand(op, &mut live, &mut worklist);
                });
            }
        }
        match &block.terminator {
            LowTerminator::Return(op) => mark_operand(op, &mut live, &mut worklist),
            LowTerminator::Branch { cond, .. } => mark_operand(cond, &mut live, &mut worklist),
            LowTerminator::ReturnVoid | LowTerminator::Goto(_) => {}
        }
    }

    while let Some(vid) = worklist.pop() {
        if let Some(op) = inst_by_result[vid as usize] {
            visit_clif_low_op_operands(op, &mut |operand| {
                mark_operand(operand, &mut live, &mut worklist);
            });
        } else if let Some(bp) = param_by_value[vid as usize] {
            for (_, inc_op) in &bp.incoming {
                mark_operand(inc_op, &mut live, &mut worklist);
            }
        }
    }

    live
}

fn visit_clif_low_op_operands(op: &LowOp, f: &mut impl FnMut(&LowOperand)) {
    match op {
        LowOp::Copy(operand) | LowOp::Unary { operand, .. } => f(operand),
        LowOp::Binary { left, right, .. }
        | LowOp::StringConcat { left, right }
        | LowOp::Power { left, right, .. } => {
            f(left);
            f(right);
        }
        LowOp::Load { address, .. } => f(address),
        LowOp::Store { address, value, .. } => {
            f(address);
            f(value);
        }
        LowOp::Guard { condition, .. } | LowOp::Assume { condition } => f(condition),
        LowOp::SliceGuard {
            base, start, end, ..
        } => {
            f(base);
            f(start);
            f(end);
        }
        LowOp::SliceLoadUnchecked { slice, index, .. } => {
            f(slice);
            f(index);
        }
        LowOp::VectorGetChecked { vector, index, .. }
        | LowOp::VectorLoadUnchecked { vector, index, .. } => {
            f(vector);
            f(index);
        }
        LowOp::ListGetChecked { list, index, .. }
        | LowOp::ListLoadUnchecked { list, index, .. } => {
            f(list);
            f(index);
        }
        LowOp::BufferAlloc { capacity, .. } => f(capacity),
        LowOp::BufferPushUnchecked { buffer, value, .. } => {
            f(buffer);
            f(value);
        }
        LowOp::BufferLoadUnchecked { buffer, index, .. } => {
            f(buffer);
            f(index);
        }
        LowOp::BufferMaterialize { buffer, .. } => f(buffer),
        LowOp::Text(text_op) => match text_op {
            TextOp::New { capacity } => f(capacity),
            TextOp::AppendBytes { sink, .. }
            | TextOp::Len { sink }
            | TextOp::Clear { sink }
            | TextOp::Finish { sink } => f(sink),
            TextOp::AppendInt { sink, value }
            | TextOp::AppendFloat { sink, value }
            | TextOp::AppendBool { sink, value } => {
                f(sink);
                f(value);
            }
        },
        LowOp::Task(task_op) => match task_op {
            TaskOp::ReadyValue { value } => f(value),
            TaskOp::Poll { task } => f(task),
            TaskOp::FrameLoad { frame, slot, .. } => {
                f(frame);
                f(slot);
            }
            TaskOp::FrameStore {
                frame, slot, value, ..
            } => {
                f(frame);
                f(slot);
                f(value);
            }
        },
        LowOp::Call { callee, args, .. } => {
            if let LowCallee::Closure(c) = callee {
                f(c);
            } else if let LowCallee::Virtual { receiver, .. } = callee {
                f(receiver);
            }
            for arg in args {
                f(arg);
            }
        }
        LowOp::ArcRelease { value, .. }
        | LowOp::Print { value, .. }
        | LowOp::StringFrom { value, .. } => f(value),
        LowOp::FunctionAddress(_)
        | LowOp::StackSlotAddr { .. }
        | LowOp::ReleaseStackSlot { .. }
        | LowOp::StringLiteral(_)
        | LowOp::ImmortalStringLiteral(_) => {}
    }
}

// ---------------------------------------------------------------------------
// Non-Escaping Fixed-Capacity Scalar List Stack Allocation (Milestone 3D)
// ---------------------------------------------------------------------------

const MAX_STACK_SCALAR_LIST_CAP: usize = 8192;
const MAX_STACK_LIST_FRAME_BYTES: usize = 65_536 + 512;
const MAX_RECURSIVE_STACK_LIST_FRAME_BYTES: usize = 1088;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum StackScalarListInitKind {
    WithCapacity,
    FillI64,
    FillF64,
}

#[derive(Debug, Clone, Copy)]
pub(super) struct StackScalarListDesc {
    pub root_vid: LowValueId,
    pub elem_tag: i64,
    pub cap: usize,
    pub kind: StackScalarListInitKind,
}

impl StackScalarListDesc {
    /// Non-escaping stack `TAG_BOOL` lists pack elements at 1 byte (`u8`) per entry.
    #[inline]
    pub(super) fn is_packed_bool(&self) -> bool {
        self.elem_tag == runtime::TAG_BOOL
    }

    #[inline]
    pub(super) fn payload_bytes(&self) -> usize {
        if self.is_packed_bool() {
            (self.cap + 7) & !7
        } else {
            self.cap * 8
        }
    }

    #[inline]
    pub(super) fn total_bytes(&self) -> usize {
        runtime::TALQOR_LIST_HEADER_BYTES + self.payload_bytes()
    }

    #[cfg(feature = "llvm")]
    #[inline]
    pub(super) fn total_words(&self) -> usize {
        self.total_bytes() / 8
    }
}

#[derive(Debug, Default)]
pub(super) struct StackScalarListPlan {
    pub lists: Vec<StackScalarListDesc>,
    pub by_root: HashMap<LowValueId, usize>,
    pub alias_to_list: HashMap<LowValueId, usize>,
}

impl StackScalarListPlan {
    #[inline]
    pub(super) fn is_stack_list_operand(&self, op: &LowOperand) -> bool {
        matches!(op.kind, LowOperandKind::Value(vid) if self.alias_to_list.contains_key(&vid))
    }

    #[inline]
    pub(super) fn is_packed_bool_operand(&self, op: &LowOperand) -> bool {
        matches!(
            op.kind,
            LowOperandKind::Value(vid)
                if self
                    .alias_to_list
                    .get(&vid)
                    .is_some_and(|&idx| self.lists[idx].is_packed_bool())
        )
    }
}

fn operand_in_set(op: &LowOperand, set: &HashSet<LowValueId>) -> bool {
    matches!(op.kind, LowOperandKind::Value(vid) if set.contains(&vid))
}

fn op_mentions_any(op: &LowOp, set: &HashSet<LowValueId>) -> bool {
    let mut found = false;
    visit_clif_low_op_operands(op, &mut |operand| {
        if operand_in_set(operand, set) {
            found = true;
        }
    });
    found
}

fn resolve_const_int_via_copies(
    func: &LowFunction,
    copy_src_of: &[Option<LowOperand>],
    op: &LowOperand,
) -> Option<i64> {
    let mut cur = op.clone();
    for _ in 0..16 {
        match cur.kind {
            LowOperandKind::ConstInt(v) => return Some(v),
            LowOperandKind::ConstBool(b) => return Some(if b { 1 } else { 0 }),
            LowOperandKind::Value(vid) => {
                if let Some(src) = copy_src_of.get(vid as usize).and_then(|o| o.as_ref()) {
                    cur = src.clone();
                } else if matches!(
                    func.values.get(vid as usize).map(|v| (v.ty, v.definition)),
                    Some((LowType::I64 | LowType::I1, LowValueDefinition::ZeroInit))
                ) {
                    return Some(0);
                } else {
                    return None;
                }
            }
            LowOperandKind::ConstFloat(_) => return None,
        }
    }
    None
}

/// Returns `true` if `func_name` can transitively reach itself (direct or mutual recursion)
/// or any indirect `LowCallee::Closure` call in `low_mod`'s call graph.
fn function_is_potentially_recursive(low_mod: &LowModule, func_name: &str) -> bool {
    let mut direct_callees: HashMap<&str, (Vec<&str>, bool)> =
        HashMap::with_capacity(low_mod.functions.len());
    for f in &low_mod.functions {
        let mut callees: Vec<&str> = Vec::new();
        let mut calls_closure = false;
        for block in &f.blocks {
            for inst in &block.instructions {
                if let LowOp::Call { callee, .. } = &inst.op {
                    match callee {
                        LowCallee::Direct(name) => callees.push(name.as_str()),
                        LowCallee::Closure(_) | LowCallee::Virtual { .. } => calls_closure = true,
                        LowCallee::Runtime(_) => {}
                    }
                }
            }
        }
        direct_callees.insert(f.name.as_str(), (callees, calls_closure));
    }

    let Some((start_callees, start_closure)) = direct_callees.get(func_name) else {
        return true;
    };
    if *start_closure {
        return true;
    }

    let mut visited: HashSet<&str> = HashSet::new();
    let mut stack: Vec<&str> = start_callees.clone();
    while let Some(callee) = stack.pop() {
        if callee == func_name {
            return true;
        }
        if !visited.insert(callee) {
            continue;
        }
        if let Some((next_callees, calls_closure)) = direct_callees.get(callee) {
            if *calls_closure {
                return true;
            }
            stack.extend(next_callees.iter().copied());
        }
    }
    false
}

/// Identifies non-escaping, non-resizing fixed-capacity scalar `list[int|float|bool]`
/// allocations (`0 <= cap <= 8192`) so both `low_llvm` and `low_clif` can back them with
/// a static `O(1)` entry-frame `56 + cap * 8` byte stack slot (even when allocated inside
/// a loop after inlining, because `BlockParam`/return/call/heap escapes are strictly banned).
pub(super) fn collect_stack_scalar_lists(
    func: &LowFunction,
    low_mod: &LowModule,
    enabled: bool,
) -> StackScalarListPlan {
    let mut plan = StackScalarListPlan::default();
    if !enabled || func.blocks.is_empty() {
        return plan;
    }

    let block_index_by_id: HashMap<BlockId, usize> = func
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect();
    let rpo_indices = compute_low_rpo(&func.blocks, &block_index_by_id);
    let live_values = compute_live_values(func, &rpo_indices);

    let is_potentially_recursive = function_is_potentially_recursive(low_mod, &func.name);
    let mut copy_src_of: Vec<Option<LowOperand>> = vec![None; func.values.len()];
    for &b_idx in &rpo_indices {
        for inst in &func.blocks[b_idx].instructions {
            if let LowOp::Copy(src) = &inst.op {
                copy_src_of[inst.result as usize] = Some(src.clone());
            }
        }
    }

    let max_frame_bytes = if is_potentially_recursive {
        MAX_RECURSIVE_STACK_LIST_FRAME_BYTES
    } else {
        MAX_STACK_LIST_FRAME_BYTES
    };
    let mut used_bytes = 0usize;

    let mut candidates: Vec<StackScalarListDesc> = Vec::new();
    for &b_idx in &rpo_indices {
        let block = &func.blocks[b_idx];
        for inst in &block.instructions {
            let LowOp::Call {
                callee: LowCallee::Runtime(name),
                args,
                ..
            } = &inst.op
            else {
                continue;
            };
            let parsed = match name.as_str() {
                "talqor_typed_list_fill_i64" if args.len() == 3 => {
                    match (
                        resolve_const_int_via_copies(func, &copy_src_of, &args[0]),
                        resolve_const_int_via_copies(func, &copy_src_of, &args[2]),
                    ) {
                        (Some(tag), Some(cap))
                            if matches!(tag, runtime::TAG_INT | runtime::TAG_BOOL)
                                && (0..=MAX_STACK_SCALAR_LIST_CAP as i64).contains(&cap) =>
                        {
                            Some((tag, cap as usize, StackScalarListInitKind::FillI64))
                        }
                        _ => None,
                    }
                }
                "talqor_typed_list_fill_f64" if args.len() == 2 => {
                    match resolve_const_int_via_copies(func, &copy_src_of, &args[1]) {
                        Some(cap) if (0..=MAX_STACK_SCALAR_LIST_CAP as i64).contains(&cap) => {
                            Some((runtime::TAG_FLOAT, cap as usize, StackScalarListInitKind::FillF64))
                        }
                        _ => None,
                    }
                }
                "talqor_typed_list_with_capacity" if args.len() == 2 => {
                    match (
                        resolve_const_int_via_copies(func, &copy_src_of, &args[0]),
                        resolve_const_int_via_copies(func, &copy_src_of, &args[1]),
                    ) {
                        (Some(tag), Some(cap))
                            if matches!(
                                tag,
                                runtime::TAG_INT | runtime::TAG_FLOAT | runtime::TAG_BOOL
                            ) && (0..=MAX_STACK_SCALAR_LIST_CAP as i64).contains(&cap) =>
                        {
                            Some((tag, cap as usize, StackScalarListInitKind::WithCapacity))
                        }
                        _ => None,
                    }
                }
                _ => None,
            };
            if let Some((elem_tag, cap, kind)) = parsed {
                candidates.push(StackScalarListDesc {
                    root_vid: inst.result,
                    elem_tag,
                    cap,
                    kind,
                });
            }
        }
    }

    for cand in candidates {
        let bytes = cand.total_bytes();
        if used_bytes + bytes > max_frame_bytes {
            continue;
        }
        let cand_is_f64 = cand.elem_tag == runtime::TAG_FLOAT;
        let cand_is_packed_bool = cand.is_packed_bool();
        // Transitive Copy-only alias group (rejects any BlockParam merge below).
        let mut group: HashSet<LowValueId> = HashSet::new();
        group.insert(cand.root_vid);
        let mut changed = true;
        while changed {
            changed = false;
            for &b_idx in &rpo_indices {
                for inst in &func.blocks[b_idx].instructions {
                    if let LowOp::Copy(src) = &inst.op {
                        if operand_in_set(src, &group) && group.insert(inst.result) {
                            changed = true;
                        }
                    }
                }
            }
        }

        let mut safe = true;

        // Reject if any inline-struct barrier references a value in `group`.
        for barriers in func.inline_struct_barriers.values() {
            if barriers.iter().any(|b| group.contains(&b.root)) {
                safe = false;
                break;
            }
        }
        if !safe {
            continue;
        }

        'blocks: for &b_idx in &rpo_indices {
            let block = &func.blocks[b_idx];
            // Reject any LIVE BlockParam receiving a stack-list alias (prevents heap/null phi merge
            // while allowing unpruned dead outer-loop Cytron phis).
            for bp in &block.params {
                if !live_values.contains(&bp.value) {
                    continue;
                }
                if bp.incoming.iter().any(|(_, op)| operand_in_set(op, &group)) {
                    safe = false;
                    break 'blocks;
                }
            }
            // Reject any terminator using a stack-list alias.
            match &block.terminator {
                LowTerminator::Return(op) | LowTerminator::Branch { cond: op, .. } => {
                    if operand_in_set(op, &group) {
                        safe = false;
                        break 'blocks;
                    }
                }
                LowTerminator::ReturnVoid | LowTerminator::Goto(_) => {}
            }
            for inst in &block.instructions {
                if !op_mentions_any(&inst.op, &group) {
                    continue;
                }
                let ok = match &inst.op {
                    LowOp::Copy(_) => true,
                    LowOp::ArcRelease { tag, value } => {
                        *tag == runtime::TAG_LIST && operand_in_set(value, &group)
                    }
                    LowOp::ListLoadUnchecked {
                        list,
                        index,
                        element_ty,
                        ..
                    } => {
                        operand_in_set(list, &group)
                            && !operand_in_set(index, &group)
                            && if cand_is_f64 {
                                *element_ty == LowType::F64
                            } else {
                                matches!(*element_ty, LowType::I64 | LowType::I1)
                            }
                    }
                    LowOp::ListGetChecked {
                        list,
                        index,
                        element_ty,
                    } => {
                        operand_in_set(list, &group)
                            && !operand_in_set(index, &group)
                            && !cand_is_f64
                            && !cand_is_packed_bool
                            && matches!(*element_ty, LowType::I64 | LowType::I1)
                    }
                    LowOp::Call {
                        callee: LowCallee::Runtime(name),
                        args,
                        ..
                    } => match name.as_str() {
                        "talqor_intrinsic_typed_list_load_i64" => {
                            !cand_is_f64
                                && args.len() == 3
                                && operand_in_set(&args[0], &group)
                                && !operand_in_set(&args[1], &group)
                                && !operand_in_set(&args[2], &group)
                                && const_int_low(&args[2]).is_some()
                        }
                        "talqor_intrinsic_typed_list_load_f64" => {
                            cand_is_f64
                                && args.len() == 3
                                && operand_in_set(&args[0], &group)
                                && !operand_in_set(&args[1], &group)
                                && !operand_in_set(&args[2], &group)
                                && const_int_low(&args[2]).is_some()
                        }
                        "talqor_intrinsic_typed_list_store_i64" => {
                            !cand_is_f64
                                && args.len() == 4
                                && operand_in_set(&args[0], &group)
                                && !operand_in_set(&args[1], &group)
                                && !operand_in_set(&args[2], &group)
                                && !operand_in_set(&args[3], &group)
                                && const_int_low(&args[3]).is_some()
                        }
                        "talqor_intrinsic_typed_list_store_f64" => {
                            cand_is_f64
                                && args.len() == 4
                                && operand_in_set(&args[0], &group)
                                && !operand_in_set(&args[1], &group)
                                && !operand_in_set(&args[2], &group)
                                && !operand_in_set(&args[3], &group)
                                && const_int_low(&args[3]).is_some()
                        }
                        "talqor_intrinsic_list_len_known" | "talqor_list_len" => {
                            args.len() == 1 && operand_in_set(&args[0], &group)
                        }
                        "talqor_arc_release" => {
                            args.len() == 2
                                && resolve_const_int_via_copies(func, &copy_src_of, &args[0])
                                    == Some(runtime::TAG_LIST)
                                && !operand_in_set(&args[0], &group)
                                && operand_in_set(&args[1], &group)
                        }
                        _ => false,
                    },
                    _ => false,
                };
                if !ok {
                    safe = false;
                    break 'blocks;
                }
            }
        }

        if safe {
            let list_idx = plan.lists.len();
            plan.lists.push(cand);
            plan.by_root.insert(cand.root_vid, list_idx);
            for vid in group {
                plan.alias_to_list.insert(vid, list_idx);
            }
            used_bytes += bytes;
        }
    }

    plan
}
