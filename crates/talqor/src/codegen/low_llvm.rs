//! Direct LLVM 18 lowering from verified `LowModule` / `LowFunction` (Milestone 3C).
//!
//! Consumes `LowModule` directly (zero `MirFunction` fallback, zero per-local `alloca`s,
//! zero `StackStructAnalysis`, zero `emit_arc_cleanup`):
//! - `LowBlock.params` lower directly to native LLVM `phi` nodes wired in RPO using each
//!   predecessor block's actual exit `BasicBlock` (safe across split guard/ARC blocks).
//! - `LowValueDefinition::ZeroInit` lowers directly to typed zero constants (never `undef`).
//! - `LowStackSlot` / `StackSlotAddr` / `ReleaseStackSlot` lower to entry-block `[N x i64]`
//!   allocas staying in LLVM's `ptr` domain for full SROA promotion.
//! - Preserves all Milestone 3B LLVM 18 metadata optimizations: internal direct-only `ptr`
//!   promotion (`dereferenceable_or_null(N)`, `align 8`, `noalias`, `nocapture`, safe `readonly`),
//!   post-null-guard `@llvm.assume` operand bundles, and 2-level struct-path `!tbaa`.
//! - Implements Milestone 3C SSCC codegen: pure-acyclic decref under `CycleCollectorMode::Sscc`
//!   (zero `+16`/`+40` load, avoiding bit-4 alias), inline-guarded store barriers on unproved
//!   `acyclic_store_site`s, `--sscc-compress-scc` old-value guards, and `.rodata`
//!   `TalqorWitnessSiteDesc` tables for `--sscc-diag-cycles`.

#![cfg(feature = "llvm")]

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::ffi::{c_char, c_uint};

use inkwell::attributes::{Attribute, AttributeLoc};
use inkwell::basic_block::BasicBlock;
use inkwell::builder::Builder;
use inkwell::context::Context;
use inkwell::intrinsics::Intrinsic;
use inkwell::module::{Linkage, Module};
use inkwell::types::{AsTypeRef, BasicMetadataTypeEnum, BasicTypeEnum, FunctionType};
use inkwell::values::{
    AsValueRef, BasicMetadataValueEnum, BasicValue, BasicValueEnum, FunctionValue, GlobalValue,
    IntValue, MetadataValue, PhiValue, PointerValue,
};
use inkwell::{AddressSpace, FloatPredicate, IntPredicate};

use crate::ast::{BinaryOp, UnaryOp};
use crate::hir::TyKind;
use crate::mir::low::{
    ArgumentAccess, LowBlock, LowCallee, LowFunction, LowModule, LowOp, LowOperand,
    LowOperandKind, LowPrintKind, LowScalarKind, LowScalarType, LowStackSlot, LowTerminator,
    LowType, LowValueDefinition, LowValueId, LowWitnessSiteDesc, ParamOwnership, ReturnOwnership,
    TaskOp, TextOp,
};
use crate::mir::{BlockId, MirFieldStorageKind, MirTypeLayout};
use crate::runtime;

use super::low_clif::{
    collect_non_heap_base_values, collect_stack_scalar_lists, is_cycle_capable_store_tag,
    low_pointer_kind_to_tag, LowSsccCodegenFlags, StackScalarListInitKind, StackScalarListPlan,
};
use super::{
    backend_runtime_fast_path, build_type_meta_words, type_meta_symbol_name,
    BackendRuntimeFastPath, TypedBufferElement, TALQOR_CONTAINER_LEN_OFFSET,
    TALQOR_LIST_DATA_PTR_OFFSET, TALQOR_LIST_FLAGS_OFFSET, TALQOR_LIST_I64_ELEMENT_BYTES,
    TALQOR_OBJ_VTABLE_PTR_OFFSET, TALQOR_VECTOR_DATA_PTR_OFFSET, TALQOR_VECTOR_ELEMENT_BYTES,
};

const TALQOR_LIST_DEREF_BYTES: u64 = std::mem::size_of::<runtime::TalqorList>() as u64;
const TALQOR_LIST_CAP_OFFSET: i64 = std::mem::offset_of!(runtime::TalqorList, cap) as i64;
const TALQOR_LIST_ELEM_TAG_OFFSET: i64 =
    std::mem::offset_of!(runtime::TalqorList, elem_tag) as i64;
const TALQOR_VECTOR_DEREF_BYTES: u64 = std::mem::size_of::<runtime::TalqorVector>() as u64;

/// Lower a verified `LowModule` directly into a verified LLVM 18 `Module`.
pub(super) fn lower_low_module_in_context<'ctx>(
    context: &'ctx Context,
    low_mod: &LowModule,
    codegen_cfg: crate::CodegenRuntimeConfig,
    sscc_flags: LowSsccCodegenFlags,
) -> Result<Module<'ctx>, String> {
    let module = context.create_module("talqor_module");
    let builder = context.create_builder();

    let mut lowering = LowLlvmLowering::new(
        context,
        &module,
        &builder,
        codegen_cfg,
        sscc_flags,
        collect_list_layout_preserving_funcs(low_mod),
    );
    lowering.declare_runtime_functions();
    lowering.declare_extern_functions(&low_mod.externs);
    // Declare user functions BEFORE `TalqorTypeMeta` so vtable `.rodata` globals can embed
    // relocatable function pointers directly (ADR 0015 §3.2).
    lowering.declare_user_functions(low_mod);
    lowering.declare_type_metadata(&low_mod.type_layouts);
    lowering.declare_witness_site_table(&low_mod.witness_sites);
    lowering.declare_site_profile_table(low_mod.witness_sites.len());
    lowering.declare_hazard_site_table(&low_mod.hazard_site_flags);

    for func in &low_mod.functions {
        lowering.define_function(func, low_mod)?;
    }

    module
        .verify()
        .map_err(|e| format!("llvm verify (low_llvm): {}", e.to_string()))?;

    Ok(module)
}

// ---------------------------------------------------------------------------
// 2-Level Struct-Path TBAA
// ---------------------------------------------------------------------------

struct LowTalqorTbaa<'ctx> {
    kind_id: u32,
    arc_rc: MetadataValue<'ctx>,
    obj_hdr: MetadataValue<'ctx>,
    list_hdr: MetadataValue<'ctx>,
    list_data_word: MetadataValue<'ctx>,
    list_data_f64: MetadataValue<'ctx>,
    obj_field_ty: MetadataValue<'ctx>,
    obj_field: MetadataValue<'ctx>,
    obj_field_leaves: HashMap<(String, i64), MetadataValue<'ctx>>,
}

impl<'ctx> LowTalqorTbaa<'ctx> {
    fn new(ctx: &'ctx Context) -> Self {
        let kind_id = ctx.get_kind_id("tbaa");
        let root = ctx.metadata_node(&[ctx.metadata_string("Talqor TBAA").into()]);
        let zero = ctx.i64_type().const_zero();
        let make_ty = |name: &str, parent: MetadataValue<'ctx>| -> MetadataValue<'ctx> {
            ctx.metadata_node(&[ctx.metadata_string(name).into(), parent.into(), zero.into()])
        };
        let make_tag = |ty: MetadataValue<'ctx>| -> MetadataValue<'ctx> {
            ctx.metadata_node(&[ty.into(), ty.into(), zero.into()])
        };
        let list_data_ty = make_ty("talqor_list_data", root);
        let obj_field_ty = make_ty("talqor_obj_field", root);
        Self {
            kind_id,
            arc_rc: make_tag(make_ty("talqor_arc_rc", root)),
            obj_hdr: make_tag(make_ty("talqor_obj_hdr", root)),
            list_hdr: make_tag(make_ty("talqor_list_hdr", root)),
            list_data_word: make_tag(make_ty("talqor_list_data_word", list_data_ty)),
            list_data_f64: make_tag(make_ty("talqor_list_data_f64", list_data_ty)),
            obj_field_ty,
            obj_field: make_tag(obj_field_ty),
            obj_field_leaves: HashMap::new(),
        }
    }

    fn obj_field_leaf(
        &mut self,
        ctx: &'ctx Context,
        class_name: &str,
        byte_offset: i64,
    ) -> MetadataValue<'ctx> {
        let key = (class_name.to_string(), byte_offset);
        if let Some(&tag) = self.obj_field_leaves.get(&key) {
            return tag;
        }
        let zero = ctx.i64_type().const_zero();
        let leaf_name = format!("talqor_obj_field.{class_name}.{byte_offset}");
        let leaf_ty = ctx.metadata_node(&[
            ctx.metadata_string(&leaf_name).into(),
            self.obj_field_ty.into(),
            zero.into(),
        ]);
        let leaf_tag = ctx.metadata_node(&[leaf_ty.into(), leaf_ty.into(), zero.into()]);
        self.obj_field_leaves.insert(key, leaf_tag);
        leaf_tag
    }
}

// ---------------------------------------------------------------------------
// Module-level LLVM 18 Lowering State
// ---------------------------------------------------------------------------

struct LowLlvmLowering<'ctx, 'a> {
    ctx: &'ctx Context,
    module: &'a Module<'ctx>,
    builder: &'a Builder<'ctx>,
    tbaa: LowTalqorTbaa<'ctx>,
    codegen_cfg: crate::CodegenRuntimeConfig,
    sscc_flags: LowSsccCodegenFlags,
    runtime_funcs: HashMap<String, FunctionValue<'ctx>>,
    user_funcs: HashMap<String, FunctionValue<'ctx>>,
    type_meta: HashMap<i64, GlobalValue<'ctx>>,
    witness_site_table: Option<(GlobalValue<'ctx>, usize)>,
    site_profile_counts: Option<(GlobalValue<'ctx>, usize)>,
    hazard_site_table: Option<(GlobalValue<'ctx>, usize)>,
    assumed_in_bb: RefCell<HashSet<(usize, usize, u64)>>,
    entry_dominator_bb: Cell<usize>,
    /// Dominator-scoped cache of already-checked `(list_val, idx_val, elem_bytes)` -> `elem_ptr`
    /// (`null` iff list was null or index OOB; non-null iff in-bounds element pointer).
    /// Propagated across acyclic RPO joins (or `idom` when the whole function preserves list
    /// layout) and cleared on any op that could resize, reallocate, or free a `TalqorList`.
    checked_tlist_slots: RefCell<HashMap<(usize, usize, u8), PointerValue<'ctx>>>,
    /// Dominating cache of `list_val -> data_ptr` (`null` if list was null) across layout-preserving ops.
    cached_tlist_data_ptrs: RefCell<HashMap<usize, PointerValue<'ctx>>>,
    /// Dominating cache of `list_val -> len` (`0` if list was null) across layout-preserving ops.
    cached_tlist_lens: RefCell<HashMap<usize, IntValue<'ctx>>>,
    /// Function-scoped dominating `inttoptr` cache for concrete `Class` loads with `@llvm.assume`.
    known_ptr_for_i64: RefCell<HashMap<usize, PointerValue<'ctx>>>,
    /// Enables `cached_tlist_data_ptrs` / `cached_tlist_lens` on multi-block functions.
    enable_tlist_hdr_cache: Cell<bool>,
    /// Closed-world set of `LowModule` functions guaranteed never to resize/reallocate/free a `TalqorList`.
    list_layout_preserving_funcs: HashSet<String>,
    prof_kind_id: u32,
    branch_likely_md: MetadataValue<'ctx>,
    branch_unlikely_md: MetadataValue<'ctx>,
}

impl<'ctx, 'a> LowLlvmLowering<'ctx, 'a> {
    fn new(
        ctx: &'ctx Context,
        module: &'a Module<'ctx>,
        builder: &'a Builder<'ctx>,
        codegen_cfg: crate::CodegenRuntimeConfig,
        sscc_flags: LowSsccCodegenFlags,
        list_layout_preserving_funcs: HashSet<String>,
    ) -> Self {
        let i32t = ctx.i32_type();
        let bw_tag = ctx.metadata_string("branch_weights");
        let branch_likely_md = ctx.metadata_node(&[
            bw_tag.into(),
            i32t.const_int(2000, false).into(),
            i32t.const_int(1, false).into(),
        ]);
        let branch_unlikely_md = ctx.metadata_node(&[
            bw_tag.into(),
            i32t.const_int(1, false).into(),
            i32t.const_int(2000, false).into(),
        ]);
        Self {
            ctx,
            module,
            builder,
            tbaa: LowTalqorTbaa::new(ctx),
            codegen_cfg,
            sscc_flags,
            runtime_funcs: HashMap::new(),
            user_funcs: HashMap::new(),
            type_meta: HashMap::new(),
            witness_site_table: None,
            site_profile_counts: None,
            hazard_site_table: None,
            assumed_in_bb: RefCell::new(HashSet::new()),
            entry_dominator_bb: Cell::new(0),
            checked_tlist_slots: RefCell::new(HashMap::new()),
            cached_tlist_data_ptrs: RefCell::new(HashMap::new()),
            cached_tlist_lens: RefCell::new(HashMap::new()),
            known_ptr_for_i64: RefCell::new(HashMap::new()),
            enable_tlist_hdr_cache: Cell::new(false),
            list_layout_preserving_funcs,
            prof_kind_id: ctx.get_kind_id("prof"),
            branch_likely_md,
            branch_unlikely_md,
        }
    }

    fn declare_runtime_functions(&mut self) {
        super::llvm::declare_standard_runtime_functions(
            self.ctx,
            self.module,
            &mut self.runtime_funcs,
        );
    }

    fn declare_type_metadata(&mut self, layouts: &BTreeMap<String, MirTypeLayout>) {
        let i64t = self.ctx.i64_type();
        let ptr_ty = self.ctx.ptr_type(AddressSpace::default());
        for layout in layouts.values() {
            if self.type_meta.contains_key(&layout.type_id) {
                continue;
            }
            let words = build_type_meta_words(layout);
            let word_vals: Vec<IntValue<'ctx>> = words
                .iter()
                .map(|&w| i64t.const_int(w as u64, true))
                .collect();
            let header_and_tags = i64t.const_array(&word_vals);
            let sym_name = type_meta_symbol_name(layout.type_id);
            let global = if layout.vtable_slots.is_empty() {
                let arr_ty = i64t.array_type(words.len() as u32);
                let g = self.module.add_global(arr_ty, None, &sym_name);
                g.set_initializer(&header_and_tags);
                g
            } else {
                let fn_ptrs: Vec<PointerValue<'ctx>> = layout
                    .vtable_slots
                    .iter()
                    .map(|slot| {
                        self.user_funcs
                            .get(slot.target_func.as_str())
                            .map(|f| f.as_global_value().as_pointer_value())
                            .unwrap_or_else(|| ptr_ty.const_null())
                    })
                    .collect();
                let vtable_arr = ptr_ty.const_array(&fn_ptrs);
                let struct_init = self
                    .ctx
                    .const_struct(&[header_and_tags.into(), vtable_arr.into()], false);
                let g = self
                    .module
                    .add_global(struct_init.get_type(), None, &sym_name);
                g.set_initializer(&struct_init);
                g
            };
            global.set_linkage(Linkage::Internal);
            global.set_constant(true);
            global.set_unnamed_addr(true);
            global.set_alignment(8);
            self.type_meta.insert(layout.type_id, global);
        }
    }

    /// Emit read-only `.rodata` `TalqorWitnessSiteDesc` array (`64 B` `#[repr(C)]` entries)
    /// for `--sscc-diag-cycles`.
    fn declare_witness_site_table(&mut self, sites: &[LowWitnessSiteDesc]) {
        if sites.is_empty() || !self.sscc_flags.diag_cycles {
            return;
        }
        let ptr_ty = self.ctx.ptr_type(AddressSpace::default());
        let i64t = self.ctx.i64_type();
        let i32t = self.ctx.i32_type();
        let i8t = self.ctx.i8_type();
        let pad_ty = i8t.array_type(7);
        let desc_ty = self.ctx.struct_type(
            &[
                ptr_ty.into(),
                i64t.into(),
                ptr_ty.into(),
                i64t.into(),
                ptr_ty.into(),
                i64t.into(),
                i32t.into(),
                i32t.into(),
                i8t.into(),
                pad_ty.into(),
            ],
            false,
        );

        let mut str_cache: HashMap<String, PointerValue<'ctx>> = HashMap::new();
        let mut intern_str = |text: &str| -> (PointerValue<'ctx>, IntValue<'ctx>) {
            if text.is_empty() {
                return (ptr_ty.const_null(), i64t.const_zero());
            }
            if let Some(&p) = str_cache.get(text) {
                return (p, i64t.const_int(text.len() as u64, false));
            }
            let bytes = self.ctx.const_string(text.as_bytes(), false);
            let g = self.module.add_global(
                bytes.get_type(),
                None,
                &format!("__talqor_sscc_site_str_{}", str_cache.len()),
            );
            g.set_linkage(Linkage::Private);
            g.set_initializer(&bytes);
            g.set_constant(true);
            g.set_unnamed_addr(true);
            g.set_alignment(1);
            let p = g.as_pointer_value();
            str_cache.insert(text.to_string(), p);
            (p, i64t.const_int(text.len() as u64, false))
        };

        let zero_pad = i8t.const_array(&[i8t.const_zero(); 7]);
        let mut entries = Vec::with_capacity(sites.len());
        for site in sites {
            let (owner_p, owner_l) = intern_str(site.owner_type.as_deref().unwrap_or(""));
            let (field_p, field_l) = intern_str(&site.field_or_op);
            let (file_p, file_l) = intern_str(&site.file);
            let entry = self.ctx.const_struct(
                &[
                    owner_p.into(),
                    owner_l.into(),
                    field_p.into(),
                    field_l.into(),
                    file_p.into(),
                    file_l.into(),
                    i32t.const_int(u64::from(site.line), false).into(),
                    i32t.const_int(u64::from(site.col), false).into(),
                    i8t.const_int(if site.suggest_weak { 1 } else { 0 }, false)
                        .into(),
                    zero_pad.into(),
                ],
                false,
            );
            entries.push(entry);
        }

        let arr_val = desc_ty.const_array(&entries);
        let global =
            self.module
                .add_global(arr_val.get_type(), None, "__talqor_sscc_witness_sites");
        global.set_linkage(Linkage::Internal);
        global.set_initializer(&arr_val);
        global.set_constant(true);
        global.set_unnamed_addr(true);
        global.set_alignment(8);
        self.witness_site_table = Some((global, sites.len()));
    }

    /// Emit writable zero-initialized `[N x i64]` per-site counter buffer for
    /// instrumentation-only `--sscc-site-profile`. Never emitted in wall-time binaries.
    fn declare_site_profile_table(&mut self, site_count: usize) {
        if !self.sscc_flags.site_profile || site_count == 0 {
            return;
        }
        let i64t = self.ctx.i64_type();
        let arr_ty = i64t.array_type(site_count as u32);
        let global = self
            .module
            .add_global(arr_ty, None, "__talqor_sscc_site_counts");
        global.set_linkage(Linkage::Internal);
        global.set_initializer(&arr_ty.const_zero());
        global.set_constant(false);
        global.set_alignment(8);
        self.site_profile_counts = Some((global, site_count));
    }

    fn declare_hazard_site_table(&mut self, flags: &[u64]) {
        if !self.sscc_flags.hazard_shadow || flags.is_empty() {
            return;
        }
        let i64t = self.ctx.i64_type();
        let vals: Vec<IntValue<'ctx>> = flags.iter().map(|&f| i64t.const_int(f, false)).collect();
        let arr = i64t.const_array(&vals);
        let global =
            self.module
                .add_global(arr.get_type(), None, "__talqor_sscc_hazard_sites");
        global.set_linkage(Linkage::Internal);
        global.set_initializer(&arr);
        global.set_constant(true);
        global.set_unnamed_addr(true);
        global.set_alignment(8);
        self.hazard_site_table = Some((global, flags.len()));
    }

    fn declare_extern_functions(&mut self, externs: &[crate::hir::HirExternFunction]) {
        for ext in externs {
            let param_tys: Vec<BasicMetadataTypeEnum<'ctx>> = ext
                .params
                .iter()
                .map(|t| tykind_to_llvm_meta(self.ctx, t))
                .collect();
            let fn_ty = fn_type_for_tykind(self.ctx, &param_tys, &ext.return_ty);
            let fn_val = self
                .module
                .add_function(&ext.name, fn_ty, Some(Linkage::External));
            self.runtime_funcs.insert(ext.name.clone(), fn_val);
        }
    }

    fn add_enum_attr(&self, fn_val: FunctionValue<'ctx>, loc: AttributeLoc, name: &str, val: u64) {
        let kind_id = Attribute::get_named_enum_kind_id(name);
        if kind_id != 0 {
            fn_val.add_attribute(loc, self.ctx.create_enum_attribute(kind_id, val));
        }
    }

    fn declare_user_functions(&mut self, low_mod: &LowModule) {
        let mut func_addr_targets: HashSet<&str> = HashSet::new();
        let mut sig_by_name: HashMap<&str, &crate::mir::low::LowSignature> = HashMap::new();
        for layout in low_mod.type_layouts.values() {
            if !layout.is_structure {
                for slot in &layout.vtable_slots {
                    func_addr_targets.insert(slot.target_func.as_str());
                }
            }
        }
        for func in &low_mod.functions {
            sig_by_name.insert(func.name.as_str(), &func.signature);
            for block in &func.blocks {
                for inst in &block.instructions {
                    if let LowOp::FunctionAddress(name) = &inst.op {
                        func_addr_targets.insert(name.as_str());
                    }
                }
            }
        }
        let extern_names: HashSet<&str> = low_mod.externs.iter().map(|e| e.name.as_str()).collect();
        let mut call_incompatible: HashSet<&str> = HashSet::new();
        for func in &low_mod.functions {
            for block in &func.blocks {
                for inst in &block.instructions {
                    if let LowOp::Call {
                        callee: LowCallee::Direct(callee),
                        args,
                        ..
                    } = &inst.op
                    {
                        if let Some(sig) = sig_by_name.get(callee.as_str()) {
                            if args.len() != sig.params.len()
                                || (sig.return_ty != LowType::Void && inst.ty == LowType::Void)
                            {
                                call_incompatible.insert(callee.as_str());
                            }
                        }
                    }
                }
            }
        }

        let ptr_ty = self.ctx.ptr_type(AddressSpace::default());
        for func in &low_mod.functions {
            let summary_opt = low_mod.call_abis.get(&func.name).filter(|s| {
                s.is_internal_direct_only
                    && func.name != "__talqor_main"
                    && !func.is_closure_body
                    && !func.is_async_resume
                    && !func.signature.is_sret
                    && !func_addr_targets.contains(func.name.as_str())
                    && !extern_names.contains(func.name.as_str())
                    && !call_incompatible.contains(func.name.as_str())
                    && s.param_access.len() == func.signature.params.len()
                    && s.param_ownership.len() == func.signature.params.len()
                    && s.param_no_header_writes.len() == func.signature.params.len()
                    && func.source_sig.params.len() == func.signature.params.len()
            });

            let param_deref: Vec<Option<u64>> = if summary_opt.is_some() {
                func.source_sig
                    .params
                    .iter()
                    .map(|t| llvm_promoted_ptr_deref_bytes(t, &low_mod.type_layouts))
                    .collect()
            } else {
                vec![None; func.signature.params.len()]
            };

            let ret_deref: Option<u64> = summary_opt.and_then(|s| {
                if func.signature.return_ty != LowType::Void
                    && matches!(
                        s.return_ownership,
                        ReturnOwnership::Fresh
                            | ReturnOwnership::Owned
                            | ReturnOwnership::Borrowed { .. }
                    )
                {
                    llvm_promoted_ptr_deref_bytes(&func.source_sig.return_ty, &low_mod.type_layouts)
                } else {
                    None
                }
            });

            let param_tys: Vec<BasicMetadataTypeEnum<'ctx>> = func
                .signature
                .params
                .iter()
                .enumerate()
                .map(|(i, &lt)| {
                    if param_deref[i].is_some() {
                        BasicMetadataTypeEnum::PointerType(ptr_ty)
                    } else {
                        low_ty_to_llvm_meta(self.ctx, lt)
                    }
                })
                .collect();

            let fn_ty = if ret_deref.is_some() {
                ptr_ty.fn_type(&param_tys, false)
            } else {
                fn_type_for_low(self.ctx, &param_tys, func.signature.return_ty)
            };

            let linkage = if func.name == "__talqor_main" {
                Linkage::External
            } else {
                Linkage::Internal
            };
            let fn_val = self.module.add_function(&func.name, fn_ty, Some(linkage));

            if let Some(summary) = summary_opt {
                for (i, deref_opt) in param_deref.iter().enumerate() {
                    let Some(deref_bytes) = *deref_opt else {
                        continue;
                    };
                    let loc = AttributeLoc::Param(i as u32);
                    // Emit `dereferenceable_or_null` (NEVER `nonnull`/`dereferenceable`/`nofree`).
                    self.add_enum_attr(fn_val, loc, "dereferenceable_or_null", deref_bytes);
                    self.add_enum_attr(fn_val, loc, "align", 8);
                    match summary.param_ownership[i] {
                        ParamOwnership::MoveUnique => {
                            self.add_enum_attr(fn_val, loc, "noalias", 0);
                        }
                        ParamOwnership::Borrowed => {
                            if summary.param_access[i] != ArgumentAccess::Capture {
                                self.add_enum_attr(fn_val, loc, "nocapture", 0);
                            }
                            if summary.param_access[i] == ArgumentAccess::Read
                                && summary.param_no_header_writes[i]
                            {
                                self.add_enum_attr(fn_val, loc, "readonly", 0);
                            }
                        }
                        ParamOwnership::Move | ParamOwnership::None => {}
                    }
                }
                if let Some(deref_bytes) = ret_deref {
                    self.add_enum_attr(
                        fn_val,
                        AttributeLoc::Return,
                        "dereferenceable_or_null",
                        deref_bytes,
                    );
                    self.add_enum_attr(fn_val, AttributeLoc::Return, "align", 8);
                    if summary.return_ownership == ReturnOwnership::Fresh {
                        self.add_enum_attr(fn_val, AttributeLoc::Return, "noalias", 0);
                    }
                }
            }

            self.user_funcs.insert(func.name.clone(), fn_val);
        }
    }

    // -----------------------------------------------------------------------
    // Function Definition (Native LLVM SSA `phi`s + `LowStackSlot` allocas)
    // -----------------------------------------------------------------------

    fn define_function(&mut self, func: &LowFunction, low_mod: &LowModule) -> Result<(), String> {
        let fn_val = *self
            .user_funcs
            .get(&func.name)
            .ok_or_else(|| format!("low_llvm: undeclared function '{}'", func.name))?;

        let block_index_by_id: HashMap<BlockId, usize> = func
            .blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.id, i))
            .collect();

        let entry = self.ctx.append_basic_block(fn_val, "entry");
        self.builder.position_at_end(entry);

        // Bind parameter values (converting promoted `ptr` params back to `i64` for uniform SSA).
        let mut values: Vec<Option<BasicValueEnum<'ctx>>> = vec![None; func.values.len()];
        let llvm_params = fn_val.get_params();
        for val_meta in &func.values {
            if let LowValueDefinition::Parameter { index } = val_meta.definition {
                if let Some(&param) = llvm_params.get(index) {
                    let bound = match param {
                        BasicValueEnum::PointerValue(pv) => self
                            .builder
                            .build_ptr_to_int(pv, self.ctx.i64_type(), &format!("param_i64_{index}"))
                            .map_err(|e| format!("param ptrtoint: {}", e))?
                            .as_basic_value_enum(),
                        other => other,
                    };
                    values[val_meta.id as usize] = Some(bound);
                }
            }
        }

        // Allocate and zero-initialize `LowStackSlot`s ONCE in entry block for full SROA.
        let mut slot_ptrs: HashMap<u32, (PointerValue<'ctx>, LowStackSlot)> = HashMap::new();
        for &slot in &func.stack_slots {
            let arr_ty = self.ctx.i64_type().array_type(slot.num_words());
            let slot_ptr = self
                .builder
                .build_alloca(arr_ty, &format!("struct_slot_{}", slot.slot_id))
                .map_err(|e| format!("struct slot alloca: {}", e))?;
            if let Some(inst) = slot_ptr.as_instruction() {
                let _ = inst.set_alignment(8);
            }
            let byte_len = self
                .ctx
                .i64_type()
                .const_int(u64::from(slot.aligned_bytes()), false);
            self.builder
                .build_memset(slot_ptr, 8, self.ctx.i8_type().const_zero(), byte_len)
                .map_err(|e| format!("struct slot memset: {}", e))?;
            slot_ptrs.insert(slot.slot_id, (slot_ptr, slot));
        }

        // Allocate 8-byte-aligned stack buffers for non-escaping fixed-capacity scalar lists
        // ONCE in the entry block so frame size is strictly static O(1).
        let stack_list_plan =
            collect_stack_scalar_lists(func, low_mod, self.codegen_cfg.stack_scalar_lists);
        let mut stack_list_ptrs: Vec<PointerValue<'ctx>> =
            Vec::with_capacity(stack_list_plan.lists.len());
        for (idx, desc) in stack_list_plan.lists.iter().enumerate() {
            let arr_ty = self.ctx.i64_type().array_type(desc.total_words() as u32);
            let list_ptr = self
                .builder
                .build_alloca(arr_ty, &format!("stack_list_{idx}"))
                .map_err(|e| format!("stack list alloca: {}", e))?;
            if let Some(inst) = list_ptr.as_instruction() {
                let _ = inst.set_alignment(8);
            }
            stack_list_ptrs.push(list_ptr);
        }

        // `__talqor_main` startup hooks (after AOT wrapper enabled counters & configured RT).
        if func.name == "__talqor_main" {
            if self.sscc_flags.diag_cycles {
                if let Some((table_global, site_count)) = self.witness_site_table {
                    let ptr_i64 = self
                        .builder
                        .build_ptr_to_int(
                            table_global.as_pointer_value(),
                            self.ctx.i64_type(),
                            "sscc_sites_ptr",
                        )
                        .expect("sscc sites ptrtoint");
                    let cnt = self
                        .ctx
                        .i64_type()
                        .const_int(site_count as u64, false);
                    self.call_rt(
                        "talqor_sscc_register_witness_sites",
                        &[ptr_i64.into(), cnt.into()],
                        true,
                    );
                } else {
                    let zero = self.ctx.i64_type().const_zero();
                    self.call_rt(
                        "talqor_sscc_register_witness_sites",
                        &[zero.into(), zero.into()],
                        true,
                    );
                }
            }
            if self.sscc_flags.site_profile {
                if let Some((counts_global, site_count)) = self.site_profile_counts {
                    let ptr_i64 = self
                        .builder
                        .build_ptr_to_int(
                            counts_global.as_pointer_value(),
                            self.ctx.i64_type(),
                            "sscc_site_prof_ptr",
                        )
                        .expect("sscc site profile ptrtoint");
                    let cnt = self
                        .ctx
                        .i64_type()
                        .const_int(site_count as u64, false);
                    self.call_rt(
                        "talqor_sscc_register_site_profile",
                        &[ptr_i64.into(), cnt.into()],
                        true,
                    );
                } else {
                    let zero = self.ctx.i64_type().const_zero();
                    self.call_rt(
                        "talqor_sscc_register_site_profile",
                        &[zero.into(), zero.into()],
                        true,
                    );
                }
            }
            if self.sscc_flags.hazard_shadow {
                if let Some((table_global, site_count)) = self.hazard_site_table {
                    let ptr_i64 = self
                        .builder
                        .build_ptr_to_int(
                            table_global.as_pointer_value(),
                            self.ctx.i64_type(),
                            "sscc_hazard_sites_ptr",
                        )
                        .expect("sscc hazard sites ptrtoint");
                    let cnt = self
                        .ctx
                        .i64_type()
                        .const_int(site_count as u64, false);
                    self.call_rt(
                        "talqor_sscc_register_hazard_sites",
                        &[ptr_i64.into(), cnt.into()],
                        true,
                    );
                } else {
                    let zero = self.ctx.i64_type().const_zero();
                    self.call_rt(
                        "talqor_sscc_register_hazard_sites",
                        &[zero.into(), zero.into()],
                        true,
                    );
                }
            }
            if !self.codegen_cfg.inline_arc_fast_paths && low_mod.sscc_compile_stats.total() > 0 {
                let i64t = self.ctx.i64_type();
                let s = low_mod.sscc_compile_stats;
                let clamp = |v: u64| i64t.const_int(v.min(i64::MAX as u64), true).into();
                self.call_rt(
                    "talqor_rt_record_sscc_compile_stats",
                    &[
                        clamp(s.emitted),
                        clamp(s.eliminated_diffscc),
                        clamp(s.eliminated_fresh),
                        clamp(s.eliminated_unique),
                        clamp(s.eliminated_leaf),
                    ],
                    true,
                );
            }
        }

        // Create one LLVM BasicBlock per LowBlock.
        self.assumed_in_bb.borrow_mut().clear();
        self.known_ptr_for_i64.borrow_mut().clear();
        self.enable_tlist_hdr_cache.set(func.blocks.len() > 1);
        let mut llvm_bbs: Vec<BasicBlock<'ctx>> = Vec::with_capacity(func.blocks.len());
        for low_block in &func.blocks {
            llvm_bbs.push(
                self.ctx
                    .append_basic_block(fn_val, &format!("b{}", low_block.id)),
            );
        }
        self.entry_dominator_bb.set(
            llvm_bbs
                .first()
                .map(|b| b.as_mut_ptr() as usize)
                .unwrap_or(0),
        );

        if !llvm_bbs.is_empty() {
            self.builder
                .build_unconditional_branch(llvm_bbs[0])
                .map_err(|e| format!("entry br: {}", e))?;
        } else if let Some(ret_ty) = fn_val.get_type().get_return_type() {
            let z: BasicValueEnum<'ctx> = match ret_ty {
                BasicTypeEnum::FloatType(ft) => ft.const_zero().into(),
                BasicTypeEnum::PointerType(pt) => pt.const_null().into(),
                BasicTypeEnum::IntType(it) => it.const_zero().into(),
                _ => self.ctx.i64_type().const_zero().into(),
            };
            self.builder
                .build_return(Some(&z))
                .map_err(|e| format!("empty ret: {}", e))?;
            return Ok(());
        } else {
            self.builder
                .build_return(None)
                .map_err(|e| format!("empty ret: {}", e))?;
            return Ok(());
        }

        // Pre-create LLVM `phi` nodes at the top of each block that has `LowBlock.params`.
        let mut block_phis: Vec<Vec<(usize, PhiValue<'ctx>)>> = vec![Vec::new(); func.blocks.len()];
        for (b_idx, low_block) in func.blocks.iter().enumerate() {
            if low_block.params.is_empty() {
                continue;
            }
            self.builder.position_at_end(llvm_bbs[b_idx]);
            for (p_idx, bp) in low_block.params.iter().enumerate() {
                let ty = low_ty_to_llvm_basic(self.ctx, bp.ty);
                let phi = self
                    .builder
                    .build_phi(ty, &format!("v{}_phi", bp.value))
                    .map_err(|e| format!("build phi: {}", e))?;
                values[bp.value as usize] = Some(phi.as_basic_value());
                block_phis[b_idx].push((p_idx, phi));
            }
        }

        // Track actual exit BasicBlock of each lowered LowBlock (critical for phi incoming edges
        // whenever an instruction inside the block splits basic blocks!).
        let mut block_exit_bb: Vec<Option<BasicBlock<'ctx>>> = vec![None; func.blocks.len()];

        let layout_by_id: HashMap<i64, &MirTypeLayout> = low_mod
            .type_layouts
            .values()
            .map(|l| (l.type_id, l))
            .collect();
        let direct_slot_of = collect_direct_stack_slot_values(func);
        let ptr_offset_values = collect_non_heap_base_values(func);
        let rpo_indices = compute_low_rpo(&func.blocks, &block_index_by_id);
        let mut reachable = vec![false; func.blocks.len()];
        for &b_idx in &rpo_indices {
            reachable[b_idx] = true;
        }
        let mut block_preds: Vec<Vec<usize>> = vec![Vec::new(); func.blocks.len()];
        for &b_idx in &rpo_indices {
            match &func.blocks[b_idx].terminator {
                LowTerminator::Goto(t) => {
                    let ti = block_index_by_id[t];
                    if reachable[ti] {
                        block_preds[ti].push(b_idx);
                    }
                }
                LowTerminator::Branch {
                    then_block,
                    else_block,
                    ..
                } => {
                    let ti = block_index_by_id[then_block];
                    if reachable[ti] {
                        block_preds[ti].push(b_idx);
                    }
                    let ei = block_index_by_id[else_block];
                    if reachable[ei] && ei != ti {
                        block_preds[ei].push(b_idx);
                    }
                }
                LowTerminator::Return(_) | LowTerminator::ReturnVoid => {}
            }
        }
        let func_preserves_tlist_layout = self.list_layout_preserving_funcs.contains(&func.name);
        let idoms = compute_low_idoms(func.blocks.len(), &rpo_indices, &block_preds);
        let mut block_out_tlist_slots: Vec<Option<HashMap<(usize, usize, u8), PointerValue<'ctx>>>> =
            vec![None; func.blocks.len()];
        let mut block_out_tlist_data_ptrs: Vec<Option<HashMap<usize, PointerValue<'ctx>>>> =
            vec![None; func.blocks.len()];
        let mut block_out_tlist_lens: Vec<Option<HashMap<usize, IntValue<'ctx>>>> =
            vec![None; func.blocks.len()];

        for &b_idx in &rpo_indices {
            let low_block = &func.blocks[b_idx];
            {
                let mut slots = self.checked_tlist_slots.borrow_mut();
                let mut data_ptrs = self.cached_tlist_data_ptrs.borrow_mut();
                let mut lens = self.cached_tlist_lens.borrow_mut();
                slots.clear();
                data_ptrs.clear();
                lens.clear();
                if b_idx != 0 {
                    if func_preserves_tlist_layout {
                        if let Some(dom_b) = idoms[b_idx] {
                            if let Some(dom_slots) = block_out_tlist_slots[dom_b].as_ref() {
                                *slots = dom_slots.clone();
                            }
                            if let Some(dom_data) = block_out_tlist_data_ptrs[dom_b].as_ref() {
                                *data_ptrs = dom_data.clone();
                            }
                            if let Some(dom_lens) = block_out_tlist_lens[dom_b].as_ref() {
                                *lens = dom_lens.clone();
                            }
                        }
                    } else {
                        let preds = &block_preds[b_idx];
                        if !preds.is_empty()
                            && preds.iter().all(|&p| block_out_tlist_slots[p].is_some())
                        {
                            let first_slots = block_out_tlist_slots[preds[0]].as_ref().unwrap();
                            for (&k, &pv) in first_slots {
                                let pv_ref = pv.as_value_ref() as usize;
                                if preds[1..].iter().all(|&p| {
                                    block_out_tlist_slots[p]
                                        .as_ref()
                                        .unwrap()
                                        .get(&k)
                                        .is_some_and(|other| other.as_value_ref() as usize == pv_ref)
                                }) {
                                    slots.insert(k, pv);
                                }
                            }
                            let first_data = block_out_tlist_data_ptrs[preds[0]].as_ref().unwrap();
                            for (&k, &pv) in first_data {
                                let pv_ref = pv.as_value_ref() as usize;
                                if preds[1..].iter().all(|&p| {
                                    block_out_tlist_data_ptrs[p]
                                        .as_ref()
                                        .unwrap()
                                        .get(&k)
                                        .is_some_and(|other| other.as_value_ref() as usize == pv_ref)
                                }) {
                                    data_ptrs.insert(k, pv);
                                }
                            }
                            let first_lens = block_out_tlist_lens[preds[0]].as_ref().unwrap();
                            for (&k, &lv) in first_lens {
                                let lv_ref = lv.as_value_ref() as usize;
                                if preds[1..].iter().all(|&p| {
                                    block_out_tlist_lens[p]
                                        .as_ref()
                                        .unwrap()
                                        .get(&k)
                                        .is_some_and(|other| other.as_value_ref() as usize == lv_ref)
                                }) {
                                    lens.insert(k, lv);
                                }
                            }
                        }
                    }
                }
            }
            self.builder.position_at_end(llvm_bbs[b_idx]);

            for (inst_idx, inst) in low_block.instructions.iter().enumerate() {
                if !low_op_preserves_tlist_layout(&inst.op, &self.list_layout_preserving_funcs) {
                    self.checked_tlist_slots.borrow_mut().clear();
                    self.cached_tlist_data_ptrs.borrow_mut().clear();
                    self.cached_tlist_lens.borrow_mut().clear();
                }
                let val = self.emit_low_op(
                    func,
                    low_mod,
                    low_block.id,
                    inst_idx,
                    inst.result,
                    inst.ty,
                    &inst.op,
                    &values,
                    &slot_ptrs,
                    &stack_list_ptrs,
                    &stack_list_plan,
                    &direct_slot_of,
                    &ptr_offset_values,
                    &layout_by_id,
                )?;
                if val.is_pointer_value() && direct_slot_of.contains_key(&inst.result) {
                    // Keep unescaped `LowStackSlot` addresses in LLVM's `ptr` domain for SROA
                    // (`coerce_basic` lazily emits `ptrtoint` only when an escaping op needs i64).
                    values[inst.result as usize] = Some(val);
                } else {
                    let expected = low_ty_to_llvm_basic(self.ctx, inst.ty);
                    values[inst.result as usize] = Some(coerce_basic(self.builder, val, expected));
                }
            }

            // Save block-exit checked list slots & header caches for RPO/idom propagation,
            // and capture the block's true exit BB right before emitting the terminator!
            block_out_tlist_slots[b_idx] = Some(self.checked_tlist_slots.borrow().clone());
            block_out_tlist_data_ptrs[b_idx] = Some(self.cached_tlist_data_ptrs.borrow().clone());
            block_out_tlist_lens[b_idx] = Some(self.cached_tlist_lens.borrow().clone());
            block_exit_bb[b_idx] = self.builder.get_insert_block();

            match &low_block.terminator {
                LowTerminator::Return(op) => {
                    if func.signature.return_ty == LowType::Void {
                        self.builder
                            .build_return(None)
                            .map_err(|e| format!("ret void: {}", e))?;
                    } else {
                        let val = self.load_operand(func, op, &values);
                        if fn_val
                            .get_type()
                            .get_return_type()
                            .is_some_and(|t| t.is_pointer_type())
                        {
                            let val_i64 =
                                coerce_basic(self.builder, val, self.ctx.i64_type().into())
                                    .into_int_value();
                            let ret_ptr = self.ptr_from_i64(val_i64, "ret_ptr");
                            self.builder
                                .build_return(Some(&ret_ptr))
                                .map_err(|e| format!("ret ptr: {}", e))?;
                        } else {
                            let expected = low_ty_to_llvm_basic(self.ctx, func.signature.return_ty);
                            let coerced = coerce_basic(self.builder, val, expected);
                            self.builder
                                .build_return(Some(&coerced))
                                .map_err(|e| format!("ret: {}", e))?;
                        }
                    }
                }
                LowTerminator::ReturnVoid => {
                    self.builder
                        .build_return(None)
                        .map_err(|e| format!("ret void: {}", e))?;
                }
                LowTerminator::Goto(target_id) => {
                    let t_idx = block_index_by_id[target_id];
                    self.builder
                        .build_unconditional_branch(llvm_bbs[t_idx])
                        .map_err(|e| format!("br: {}", e))?;
                }
                LowTerminator::Branch {
                    cond,
                    then_block,
                    else_block,
                } => {
                    let cond_i64 = self
                        .load_operand_as(func, cond, &values, self.ctx.i64_type().into())
                        .into_int_value();
                    let cond_i1 = self
                        .builder
                        .build_int_compare(
                            IntPredicate::NE,
                            cond_i64,
                            self.ctx.i64_type().const_zero(),
                            "tobool",
                        )
                        .map_err(|e| format!("tobool: {}", e))?;
                    let then_idx = block_index_by_id[then_block];
                    let else_idx = block_index_by_id[else_block];
                    if then_idx == else_idx {
                        // Degenerate branch with identical targets: emit an unconditional branch
                        // so successor `phi` nodes carry 1 incoming edge matching `LowBlockParam`.
                        self.builder
                            .build_unconditional_branch(llvm_bbs[then_idx])
                            .map_err(|e| format!("cbr->br: {}", e))?;
                    } else {
                        self.builder
                            .build_conditional_branch(cond_i1, llvm_bbs[then_idx], llvm_bbs[else_idx])
                            .map_err(|e| format!("cbr: {}", e))?;
                    }
                }
            }
        }

        // Terminate any unreachable LLVM BasicBlock (if one survived CFG normalization) so the
        // LLVM verifier never sees an unterminated block.
        for (b_idx, bb) in llvm_bbs.iter().enumerate() {
            if block_exit_bb[b_idx].is_none() && bb.get_terminator().is_none() {
                self.builder.position_at_end(*bb);
                self.builder
                    .build_unreachable()
                    .map_err(|e| format!("unreachable bb: {}", e))?;
            }
        }

        // Wire every `phi` node's incoming `(value, pred_exit_bb)` pairs now that all RPO
        // blocks and back-edge definitions are materialized!
        for &b_idx in &rpo_indices {
            let low_block = &func.blocks[b_idx];
            for &(p_idx, phi) in &block_phis[b_idx] {
                let bp = &low_block.params[p_idx];
                let expected = low_ty_to_llvm_basic(self.ctx, bp.ty);
                for (pred_id, incoming_op) in &bp.incoming {
                    let Some(&pred_idx) = block_index_by_id.get(pred_id) else {
                        continue;
                    };
                    let Some(pred_bb) = block_exit_bb[pred_idx] else {
                        continue;
                    };
                    // Position before pred_bb's terminator only if coercion instruction is needed.
                    let val = self.resolve_phi_incoming(func, incoming_op, &values, expected, pred_bb);
                    phi.add_incoming(&[(&val, pred_bb)]);
                }
            }
        }

        Ok(())
    }

    fn resolve_phi_incoming(
        &self,
        func: &LowFunction,
        op: &LowOperand,
        values: &[Option<BasicValueEnum<'ctx>>],
        expected: BasicTypeEnum<'ctx>,
        pred_bb: BasicBlock<'ctx>,
    ) -> BasicValueEnum<'ctx> {
        let raw = match op.kind {
            LowOperandKind::ConstInt(v) => self
                .ctx
                .i64_type()
                .const_int(v as u64, true)
                .as_basic_value_enum(),
            LowOperandKind::ConstFloat(v) => {
                self.ctx.f64_type().const_float(v).as_basic_value_enum()
            }
            LowOperandKind::ConstBool(v) => self
                .ctx
                .i64_type()
                .const_int(if v { 1 } else { 0 }, false)
                .as_basic_value_enum(),
            LowOperandKind::Value(vid) => values[vid as usize].unwrap_or_else(|| {
                debug_assert!(
                    matches!(
                        func.values[vid as usize].definition,
                        LowValueDefinition::ZeroInit
                    ),
                    "low_llvm: phi incoming v{} was not materialized and is not ZeroInit",
                    vid
                );
                zero_for_low_ty(self.ctx, func.values[vid as usize].ty)
            }),
        };
        if raw.get_type() == expected {
            return raw;
        }
        if let Some(term) = pred_bb.get_terminator() {
            self.builder.position_before(&term);
            coerce_basic(self.builder, raw, expected)
        } else {
            raw
        }
    }

    fn load_operand(
        &self,
        func: &LowFunction,
        op: &LowOperand,
        values: &[Option<BasicValueEnum<'ctx>>],
    ) -> BasicValueEnum<'ctx> {
        match op.kind {
            LowOperandKind::ConstInt(v) => self
                .ctx
                .i64_type()
                .const_int(v as u64, true)
                .as_basic_value_enum(),
            LowOperandKind::ConstFloat(v) => {
                self.ctx.f64_type().const_float(v).as_basic_value_enum()
            }
            LowOperandKind::ConstBool(v) => self
                .ctx
                .i64_type()
                .const_int(if v { 1 } else { 0 }, false)
                .as_basic_value_enum(),
            LowOperandKind::Value(vid) => values[vid as usize].unwrap_or_else(|| {
                match func.values[vid as usize].definition {
                    LowValueDefinition::ZeroInit => {
                        zero_for_low_ty(self.ctx, func.values[vid as usize].ty)
                    }
                    other => panic!(
                        "low_llvm: use of unmaterialized value v{} ({:?}) in '{}'",
                        vid, other, func.name
                    ),
                }
            }),
        }
    }

    fn load_operand_as(
        &self,
        func: &LowFunction,
        op: &LowOperand,
        values: &[Option<BasicValueEnum<'ctx>>],
        expected: BasicTypeEnum<'ctx>,
    ) -> BasicValueEnum<'ctx> {
        let v = self.load_operand(func, op, values);
        coerce_basic(self.builder, v, expected)
    }

    // -----------------------------------------------------------------------
    // LowOp Emission
    // -----------------------------------------------------------------------

    #[allow(clippy::too_many_arguments)]
    fn emit_low_op(
        &mut self,
        func: &LowFunction,
        low_mod: &LowModule,
        block_id: BlockId,
        inst_idx: usize,
        result_vid: LowValueId,
        result_ty: LowType,
        op: &LowOp,
        values: &[Option<BasicValueEnum<'ctx>>],
        slot_ptrs: &HashMap<u32, (PointerValue<'ctx>, LowStackSlot)>,
        stack_list_ptrs: &[PointerValue<'ctx>],
        stack_list_plan: &StackScalarListPlan,
        direct_slot_of: &HashMap<LowValueId, u32>,
        ptr_offset_values: &HashSet<LowValueId>,
        layout_by_id: &HashMap<i64, &MirTypeLayout>,
    ) -> Result<BasicValueEnum<'ctx>, String> {
        let i64t = self.ctx.i64_type();
        let f64t = self.ctx.f64_type();
        match op {
            LowOp::Copy(operand) => Ok(self.load_operand(func, operand, values)),

            LowOp::Binary { op, left, right } => {
                let l = self.load_operand(func, left, values);
                let r = self.load_operand(func, right, values);
                Ok(self.emit_binary(*op, l, r))
            }

            LowOp::Unary { op, operand } => {
                let v = self.load_operand(func, operand, values);
                Ok(self.emit_unary(*op, v))
            }

            LowOp::Load {
                address,
                loaded_ty,
                alignment,
                ..
            } => {
                let addr_i64 = self
                    .load_operand_as(func, address, values, i64t.into())
                    .into_int_value();
                let ptr = self.ptr_from_i64(addr_i64, "low_load_ptr");
                let ty = low_ty_to_llvm_basic(self.ctx, *loaded_ty);
                let align = (*alignment).max(1);
                Ok(self.build_tbaa_load(ty, ptr, self.tbaa.obj_field, align, "low_load"))
            }

            LowOp::Store {
                address,
                value,
                stored_ty,
                alignment,
                ..
            } => {
                let addr_i64 = self
                    .load_operand_as(func, address, values, i64t.into())
                    .into_int_value();
                let ptr = self.ptr_from_i64(addr_i64, "low_store_ptr");
                let ty = low_ty_to_llvm_basic(self.ctx, *stored_ty);
                let val = self.load_operand_as(func, value, values, ty);
                let align = (*alignment).max(1);
                self.build_tbaa_store(ptr, val, self.tbaa.obj_field, align);
                Ok(i64t.const_zero().as_basic_value_enum())
            }

            LowOp::Guard { condition, .. } => {
                let cond_i64 = self
                    .load_operand_as(func, condition, values, i64t.into())
                    .into_int_value();
                self.emit_llvm_nonnull_trap_guard(cond_i64);
                Ok(i64t.const_zero().as_basic_value_enum())
            }

            LowOp::Assume { condition } => {
                let cond_i64 = self
                    .load_operand_as(func, condition, values, i64t.into())
                    .into_int_value();
                let cond_i1 = self
                    .builder
                    .build_int_compare(IntPredicate::NE, cond_i64, i64t.const_zero(), "assume_i1")
                    .expect("assume cmp");
                let assume_fn = self.get_or_declare_assume();
                self.builder
                    .build_call(assume_fn, &[cond_i1.into()], "")
                    .expect("call llvm.assume");
                Ok(i64t.const_zero().as_basic_value_enum())
            }

            LowOp::StackSlotAddr { slot_id } => {
                let &(slot_ptr, _) = slot_ptrs
                    .get(slot_id)
                    .ok_or_else(|| format!("low_llvm: unknown LowStackSlot {}", slot_id))?;
                Ok(slot_ptr.as_basic_value_enum())
            }

            LowOp::ArcRelease { tag, value } => {
                if !is_const_zero_low(value) && !stack_list_plan.is_stack_list_operand(value) {
                    let ptr_val = self
                        .load_operand_as(func, value, values, i64t.into())
                        .into_int_value();
                    let skip_purple_on_br = self.codegen_cfg.br_live_root_filter
                        && !self.codegen_cfg.cycle_collector.is_sscc_family()
                        && func
                            .br_live_root_filtered_releases
                            .contains(&(block_id, inst_idx));
                    self.emit_low_llvm_release_if_nonnull_filtered(
                        *tag,
                        ptr_val,
                        skip_purple_on_br,
                    );
                }
                Ok(i64t.const_zero().as_basic_value_enum())
            }

            LowOp::ReleaseStackSlot { slot_id } => {
                if let Some(&(slot_ptr, slot_desc)) = slot_ptrs.get(slot_id) {
                    if let Some(&layout) = layout_by_id.get(&slot_desc.type_id) {
                        for (byte_offset, tag_or_dyn) in layout.arc_and_dynamic_slot_byte_offsets()
                        {
                            let byte_offset = i64::try_from(byte_offset)
                                .expect("valid stack struct slot byte offset");
                            let is_dyn = tag_or_dyn == runtime::SLOT_TAG_DYNAMIC_PAYLOAD;
                            if !is_dyn && !runtime::is_arc_tag(tag_or_dyn) {
                                continue;
                            }
                            let field_ptr = self.gep_i8(slot_ptr, byte_offset, "arc_slot_ptr");
                            let inner_ptr = self
                                .builder
                                .build_load(i64t, field_ptr, "arc_slot_val")
                                .expect("load stack slot")
                                .into_int_value();
                            if !is_dyn {
                                self.emit_low_llvm_release_if_nonnull(tag_or_dyn, inner_ptr);
                            } else {
                                let function = self.current_function();
                                let is_nonnull = self
                                    .builder
                                    .build_int_compare(
                                        IntPredicate::NE,
                                        inner_ptr,
                                        i64t.const_zero(),
                                        "arc_slot_nonnull",
                                    )
                                    .expect("slot nonnull");
                                let rel_bb = self.ctx.append_basic_block(function, "arc_slot_rel");
                                let next_bb =
                                    self.ctx.append_basic_block(function, "arc_slot_next");
                                self.builder
                                    .build_conditional_branch(is_nonnull, rel_bb, next_bb)
                                    .expect("slot br");
                                self.builder.position_at_end(rel_bb);
                                let tag_ptr =
                                    self.gep_i8(slot_ptr, byte_offset + 8, "arc_slot_dyn_tag_ptr");
                                let dyn_tag = self
                                    .builder
                                    .build_load(i64t, tag_ptr, "arc_slot_dyn_tag")
                                    .expect("load dyn tag");
                                self.call_rt(
                                    "talqor_arc_release",
                                    &[dyn_tag.into(), inner_ptr.into()],
                                    true,
                                );
                                self.builder
                                    .build_unconditional_branch(next_bb)
                                    .expect("slot next");
                                self.builder.position_at_end(next_bb);
                            }
                        }
                    }
                }
                Ok(i64t.const_zero().as_basic_value_enum())
            }

            LowOp::SliceGuard {
                base, start, end, ..
            } => {
                let b = self.load_operand_as(func, base, values, i64t.into());
                let s = self.load_operand_as(func, start, values, i64t.into());
                let e = self.load_operand_as(func, end, values, i64t.into());
                Ok(self.call_rt("talqor_list_slice", &[b.into(), s.into(), e.into()], false))
            }

            LowOp::SliceLoadUnchecked {
                slice,
                index,
                element_ty,
                ..
            } => {
                let s = self.load_operand_as(func, slice, values, i64t.into());
                let i = self.load_operand_as(func, index, values, i64t.into());
                let rt = if *element_ty == LowType::F64 {
                    "talqor_list_get_data_f64"
                } else {
                    "talqor_list_get_data"
                };
                Ok(self.call_rt(rt, &[s.into(), i.into()], false))
            }

            LowOp::VectorGetChecked { vector, index, .. } => {
                let p = self
                    .load_operand_as(func, vector, values, i64t.into())
                    .into_int_value();
                let i = self
                    .load_operand_as(func, index, values, i64t.into())
                    .into_int_value();
                Ok(self.emit_guarded_vector_load(p, i))
            }

            LowOp::VectorLoadUnchecked { vector, index, .. } => {
                let p = self
                    .load_operand_as(func, vector, values, i64t.into())
                    .into_int_value();
                let i = self
                    .load_operand_as(func, index, values, i64t.into())
                    .into_int_value();
                Ok(self.emit_unchecked_vector_load(p, i))
            }

            LowOp::ListGetChecked {
                list,
                index,
                element_ty,
            } => {
                let l = self.load_operand_as(func, list, values, i64t.into());
                let i = self.load_operand_as(func, index, values, i64t.into());
                let rt = if *element_ty == LowType::F64 {
                    "talqor_list_get_data_f64"
                } else {
                    "talqor_list_get_data"
                };
                Ok(self.call_rt(rt, &[l.into(), i.into()], false))
            }

            LowOp::ListLoadUnchecked {
                list,
                index,
                element_ty,
                ..
            } => {
                let l = self
                    .load_operand_as(func, list, values, i64t.into())
                    .into_int_value();
                let i = self
                    .load_operand_as(func, index, values, i64t.into())
                    .into_int_value();
                if stack_list_plan.is_packed_bool_operand(list) {
                    Ok(self.emit_low_packed_bool_list_load(l, i, 0))
                } else {
                    let is_f64 = *element_ty == LowType::F64;
                    let ty = low_ty_to_llvm_basic(self.ctx, *element_ty);
                    Ok(self.emit_low_typed_list_load(ty, is_f64, None, l, i, 0))
                }
            }

            LowOp::BufferAlloc {
                capacity,
                element_ty,
            } => {
                let cap = self.load_operand_as(func, capacity, values, i64t.into());
                let rt = match *element_ty {
                    LowType::F64 => "talqor_intrinsic_buffer_f64_new",
                    LowType::I1 => "talqor_intrinsic_buffer_bool_new",
                    _ => "talqor_intrinsic_buffer_i64_new",
                };
                Ok(self.call_rt(rt, &[cap.into()], false))
            }

            LowOp::BufferPushUnchecked { buffer, value, .. } => {
                let elem = match value.ty {
                    LowType::F64 => TypedBufferElement::F64,
                    LowType::I1 => TypedBufferElement::Bool,
                    _ => TypedBufferElement::I64,
                };
                let b = self.load_operand_as(func, buffer, values, i64t.into());
                let v_ty: BasicTypeEnum<'ctx> = match elem {
                    TypedBufferElement::F64 => f64t.into(),
                    TypedBufferElement::I64 | TypedBufferElement::Bool => i64t.into(),
                };
                let v = self.load_operand_as(func, value, values, v_ty);
                let rt = match elem {
                    TypedBufferElement::F64 => "talqor_intrinsic_buffer_f64_push_unchecked",
                    TypedBufferElement::Bool => "talqor_intrinsic_buffer_bool_push_unchecked",
                    TypedBufferElement::I64 => "talqor_intrinsic_buffer_i64_push_unchecked",
                };
                self.call_rt(rt, &[b.into(), v.into()], true);
                Ok(i64t.const_zero().as_basic_value_enum())
            }

            LowOp::BufferLoadUnchecked {
                buffer,
                index,
                element_ty,
                ..
            } => {
                let b = self.load_operand_as(func, buffer, values, i64t.into());
                let i = self.load_operand_as(func, index, values, i64t.into());
                let rt = match *element_ty {
                    LowType::F64 => "talqor_intrinsic_buffer_f64_load_unchecked",
                    LowType::I1 => "talqor_intrinsic_buffer_bool_load_unchecked",
                    _ => "talqor_intrinsic_buffer_i64_load_unchecked",
                };
                Ok(self.call_rt(rt, &[b.into(), i.into()], false))
            }

            LowOp::BufferMaterialize { buffer, .. } => {
                Ok(self.load_operand_as(func, buffer, values, i64t.into()))
            }

            LowOp::Text(text_op) => self.emit_text_op(func, text_op, values),
            LowOp::Task(task_op) => self.emit_task_op(func, block_id, inst_idx, task_op, values),

            LowOp::FunctionAddress(name) => {
                let fv = *self
                    .user_funcs
                    .get(name.as_str())
                    .ok_or_else(|| format!("low_llvm: undefined FuncAddr '{}'", name))?;
                Ok(self
                    .builder
                    .build_ptr_to_int(fv.as_global_value().as_pointer_value(), i64t, "func_addr")
                    .expect("func_addr ptrtoint")
                    .as_basic_value_enum())
            }

            LowOp::Print { kind, value } => {
                let (rt, ty): (&str, BasicTypeEnum<'ctx>) = match kind {
                    LowPrintKind::Int => ("talqor_print_int", i64t.into()),
                    LowPrintKind::Float => ("talqor_print_float", f64t.into()),
                    LowPrintKind::Bool => ("talqor_print_bool", i64t.into()),
                    LowPrintKind::Str => ("talqor_print_str", i64t.into()),
                };
                let v = self.load_operand_as(func, value, values, ty);
                self.call_rt(rt, &[v.into()], true);
                Ok(i64t.const_zero().as_basic_value_enum())
            }

            LowOp::StringFrom { kind, value } => {
                let (rt, ty): (&str, BasicTypeEnum<'ctx>) = match kind {
                    LowScalarKind::Int => ("talqor_str_from_int", i64t.into()),
                    LowScalarKind::Float => ("talqor_str_from_float", f64t.into()),
                };
                let v = self.load_operand_as(func, value, values, ty);
                Ok(self.call_rt(rt, &[v.into()], false))
            }

            LowOp::StringConcat { left, right } => {
                let a = self.load_operand_as(func, left, values, i64t.into());
                let b = self.load_operand_as(func, right, values, i64t.into());
                Ok(self.call_rt("talqor_str_concat", &[a.into(), b.into()], false))
            }

            LowOp::StringLiteral(text) => Ok(self.emit_global_str_lit(text, false)),
            LowOp::ImmortalStringLiteral(text) => Ok(self.emit_global_str_lit(text, true)),

            LowOp::Power { kind, left, right } => {
                let (rt, ty): (&str, BasicTypeEnum<'ctx>) = match kind {
                    LowScalarKind::Int => ("talqor_pow_int", i64t.into()),
                    LowScalarKind::Float => ("talqor_pow_float", f64t.into()),
                };
                let l = self.load_operand_as(func, left, values, ty);
                let r = self.load_operand_as(func, right, values, ty);
                Ok(self.call_rt(rt, &[l.into(), r.into()], false))
            }

            LowOp::Call { callee, args, abi } => {
                if let Some(&list_idx) = stack_list_plan.by_root.get(&result_vid) {
                    return Ok(self.emit_stack_scalar_list_init(
                        func,
                        list_idx,
                        args,
                        values,
                        stack_list_ptrs,
                        stack_list_plan,
                    ));
                }
                if let LowCallee::Runtime(name) = callee {
                    if name == "talqor_arc_release"
                        && args
                            .get(1)
                            .is_some_and(|v| stack_list_plan.is_stack_list_operand(v))
                    {
                        return Ok(i64t.const_zero().as_basic_value_enum());
                    }
                }
                let res = self.emit_call(
                    func,
                    low_mod,
                    block_id,
                    inst_idx,
                    callee,
                    args,
                    &abi.params,
                    result_ty,
                    values,
                    slot_ptrs,
                    stack_list_plan,
                    direct_slot_of,
                    ptr_offset_values,
                )?;
                if let LowCallee::Runtime(name) = callee {
                    if matches!(
                        name.as_str(),
                        "talqor_intrinsic_typed_list_load_ptr" | "talqor_intrinsic_obj_load_ptr"
                    ) {
                        if let Some(deref_bytes) = func
                            .source_value_types
                            .get(result_vid as usize)
                            .and_then(|ty| concrete_class_deref_bytes(ty, &low_mod.type_layouts))
                        {
                            if let BasicValueEnum::IntValue(res_i64) = res {
                                if !res_i64.is_const() {
                                    self.emit_null_guarded_class_deref_assume(res_i64, deref_bytes);
                                }
                            }
                        }
                    }
                }
                Ok(res)
            }
        }
    }

    fn emit_stack_scalar_list_init(
        &self,
        func: &LowFunction,
        list_idx: usize,
        args: &[LowOperand],
        values: &[Option<BasicValueEnum<'ctx>>],
        stack_list_ptrs: &[PointerValue<'ctx>],
        stack_list_plan: &StackScalarListPlan,
    ) -> BasicValueEnum<'ctx> {
        let i64t = self.ctx.i64_type();
        let f64t = self.ctx.f64_type();
        let desc = stack_list_plan.lists[list_idx];
        let hdr_ptr = stack_list_ptrs[list_idx];
        let data_ptr = self.gep_i8(hdr_ptr, 56, "stack_list_data");
        let data_i64 = self
            .builder
            .build_ptr_to_int(data_ptr, i64t, "stack_list_data_i64")
            .expect("stack_list data ptrtoint");

        let initial_len = match desc.kind {
            StackScalarListInitKind::WithCapacity => 0u64,
            StackScalarListInitKind::FillI64 | StackScalarListInitKind::FillF64 => desc.cap as u64,
        };
        let flags_bits = runtime::LIST_FLAG_STATIC_TYPED
            | runtime::LIST_FLAG_INLINE_BUF
            | runtime::LIST_FLAG_ACYCLIC;

        let hdr_words: [(i64, IntValue<'ctx>); 7] = [
            (0, i64t.const_int((i64::MAX / 4) as u64, false)),
            (8, i64t.const_int(initial_len, false)),
            (16, data_i64),
            (24, i64t.const_int(desc.cap as u64, false)),
            (32, i64t.const_int(desc.elem_tag as u64, true)),
            (40, i64t.const_int(flags_bits, false)),
            (48, i64t.const_zero()),
        ];
        for (off, word) in hdr_words {
            let (slot_p, tbaa_tag) = if off == 0 {
                (hdr_ptr, self.tbaa.arc_rc)
            } else {
                (self.gep_i8(hdr_ptr, off, "stack_list_hdr_slot"), self.tbaa.list_hdr)
            };
            self.build_tbaa_store(slot_p, word, tbaa_tag, 8);
        }

        if desc.cap > 0
            && matches!(
                desc.kind,
                StackScalarListInitKind::FillI64 | StackScalarListInitKind::FillF64
            )
        {
            if desc.is_packed_bool() {
                let raw = self
                    .load_operand_as(func, &args[1], values, i64t.into())
                    .into_int_value();
                let nz = self
                    .builder
                    .build_int_compare(
                        IntPredicate::NE,
                        raw,
                        i64t.const_zero(),
                        "stack_list_bool_nz",
                    )
                    .expect("ne");
                let fill_byte = self
                    .builder
                    .build_int_z_extend(nz, self.ctx.i8_type(), "stack_list_bool_i8")
                    .expect("zext");
                let byte_len = i64t.const_int(desc.cap as u64, false);
                self.builder
                    .build_memset(data_ptr, 8, fill_byte, byte_len)
                    .expect("stack_list bool memset");
            } else {
                let (fill_val, data_tbaa, is_const_zero): (
                    BasicValueEnum<'ctx>,
                    MetadataValue<'ctx>,
                    bool,
                ) = match desc.kind {
                    StackScalarListInitKind::FillI64 => {
                        let raw = self
                            .load_operand_as(func, &args[1], values, i64t.into())
                            .into_int_value();
                        let is_zero = raw.get_zero_extended_constant() == Some(0);
                        (raw.as_basic_value_enum(), self.tbaa.list_data_word, is_zero)
                    }
                    StackScalarListInitKind::FillF64 => {
                        let v = self.load_operand_as(func, &args[0], values, f64t.into());
                        let is_zero = matches!(
                            args[0].kind,
                            LowOperandKind::ConstFloat(f) if f.to_bits() == 0
                        );
                        (v, self.tbaa.list_data_f64, is_zero)
                    }
                    StackScalarListInitKind::WithCapacity => unreachable!(),
                };

                if is_const_zero {
                    let byte_len = i64t.const_int((desc.cap * 8) as u64, false);
                    self.builder
                        .build_memset(data_ptr, 8, self.ctx.i8_type().const_zero(), byte_len)
                        .expect("stack_list memset");
                } else {
                    let function = self.current_function();
                    let pre_bb = self.builder.get_insert_block().expect("fill pre");
                    let loop_bb = self.ctx.append_basic_block(function, "stack_list_fill_loop");
                    let done_bb = self.ctx.append_basic_block(function, "stack_list_fill_done");
                    self.builder
                        .build_unconditional_branch(loop_bb)
                        .expect("fill br");

                    self.builder.position_at_end(loop_bb);
                    let idx_phi = self
                        .builder
                        .build_phi(i64t, "stack_list_fill_i")
                        .expect("fill phi");
                    let idx = idx_phi.as_basic_value().into_int_value();
                    let byte_off = self
                        .builder
                        .build_left_shift(idx, i64t.const_int(3, false), "stack_list_fill_off")
                        .expect("shl");
                    let elem_ptr = unsafe {
                        self.builder
                            .build_in_bounds_gep(
                                self.ctx.i8_type(),
                                data_ptr,
                                &[byte_off],
                                "stack_list_fill_ptr",
                            )
                            .expect("gep")
                    };
                    self.build_tbaa_store(elem_ptr, fill_val, data_tbaa, 8);
                    let next_idx = self
                        .builder
                        .build_int_nuw_add(idx, i64t.const_int(1, false), "stack_list_fill_next")
                        .expect("add");
                    let cont = self
                        .builder
                        .build_int_compare(
                            IntPredicate::ULT,
                            next_idx,
                            i64t.const_int(desc.cap as u64, false),
                            "stack_list_fill_cont",
                        )
                        .expect("ult");
                    let zero = i64t.const_zero();
                    idx_phi.add_incoming(&[(&zero, pre_bb), (&next_idx, loop_bb)]);
                    self.build_branch_weighted(cont, loop_bb, done_bb, true);

                    self.builder.position_at_end(done_bb);
                }
            }
        }

        self.builder
            .build_ptr_to_int(hdr_ptr, i64t, "stack_list_hdr_i64")
            .expect("stack_list hdr ptrtoint")
            .as_basic_value_enum()
    }

    fn emit_global_str_lit(&self, text: &str, immortal: bool) -> BasicValueEnum<'ctx> {
        let i64t = self.ctx.i64_type();
        let len = i64t.const_int(text.len() as u64, false);
        // Always emit a non-null static byte pointer (even for empty `""` -> `"\0"`),
        // since `talqor_str_lit_immortal` returns NULL when `ptr.is_null()`.
        let g = self
            .builder
            .build_global_string_ptr(text, "str_lit")
            .expect("str_lit");
        let ptr_i64 = self
            .builder
            .build_ptr_to_int(g.as_pointer_value(), i64t, "str_ptr")
            .expect("str ptrtoint");
        if !immortal {
            return self.call_rt("talqor_str_lit", &[ptr_i64.into(), len.into()], false);
        }
        // Per-site lazy immortal handle cache (zero runtime call after first execution).
        let cache = self.module.add_global(i64t, None, "immortal_lit_cache");
        cache.set_linkage(Linkage::Internal);
        cache.set_initializer(&i64t.const_zero());
        cache.set_alignment(8);
        let cached = self
            .builder
            .build_load(i64t, cache.as_pointer_value(), "immortal_cached")
            .expect("load immortal cache")
            .into_int_value();
        let is_init = self
            .builder
            .build_int_compare(
                IntPredicate::NE,
                cached,
                i64t.const_zero(),
                "immortal_is_init",
            )
            .expect("immortal cmp");
        let function = self.current_function();
        let start_bb = self.builder.get_insert_block().expect("immortal start");
        let init_bb = self.ctx.append_basic_block(function, "immortal_init");
        let done_bb = self.ctx.append_basic_block(function, "immortal_done");
        self.build_branch_weighted(is_init, done_bb, init_bb, true);

        self.builder.position_at_end(init_bb);
        let created = self
            .call_rt(
                "talqor_str_lit_immortal",
                &[ptr_i64.into(), len.into()],
                false,
            )
            .into_int_value();
        self.builder
            .build_store(cache.as_pointer_value(), created)
            .expect("store immortal cache");
        let init_end = self.builder.get_insert_block().expect("immortal init end");
        self.builder
            .build_unconditional_branch(done_bb)
            .expect("immortal done br");

        self.builder.position_at_end(done_bb);
        let phi = self
            .builder
            .build_phi(i64t, "immortal_handle")
            .expect("immortal phi");
        phi.add_incoming(&[(&cached, start_bb), (&created, init_end)]);
        phi.as_basic_value()
    }

    fn emit_text_op(
        &self,
        func: &LowFunction,
        op: &TextOp,
        values: &[Option<BasicValueEnum<'ctx>>],
    ) -> Result<BasicValueEnum<'ctx>, String> {
        let i64t = self.ctx.i64_type();
        let f64t = self.ctx.f64_type();
        match op {
            TextOp::New { capacity } => {
                let c = self.load_operand_as(func, capacity, values, i64t.into());
                Ok(self.call_rt("talqor_intrinsic_string_builder_new", &[c.into()], false))
            }
            TextOp::AppendBytes { sink, bytes } => {
                let s = self.load_operand_as(func, sink, values, i64t.into());
                let len = i64t.const_int(bytes.len() as u64, false);
                let ptr_i64 = if bytes.is_empty() {
                    i64t.const_zero()
                } else {
                    let g = self
                        .builder
                        .build_global_string_ptr(bytes, "sb_lit")
                        .expect("sb_lit");
                    self.builder
                        .build_ptr_to_int(g.as_pointer_value(), i64t, "sb_ptr")
                        .expect("sb ptrtoint")
                };
                Ok(self.call_rt(
                    "talqor_intrinsic_string_builder_append_literal",
                    &[s.into(), ptr_i64.into(), len.into()],
                    false,
                ))
            }
            TextOp::AppendInt { sink, value } => {
                let s = self.load_operand_as(func, sink, values, i64t.into());
                let v = self.load_operand_as(func, value, values, i64t.into());
                Ok(self.call_rt(
                    "talqor_intrinsic_string_builder_append_int",
                    &[s.into(), v.into()],
                    false,
                ))
            }
            TextOp::AppendFloat { sink, value } => {
                let s = self.load_operand_as(func, sink, values, i64t.into());
                let v = self.load_operand_as(func, value, values, f64t.into());
                Ok(self.call_rt(
                    "talqor_intrinsic_string_builder_append_float",
                    &[s.into(), v.into()],
                    false,
                ))
            }
            TextOp::AppendBool { sink, value } => {
                let s = self.load_operand_as(func, sink, values, i64t.into());
                let v = self.load_operand_as(func, value, values, i64t.into());
                Ok(self.call_rt(
                    "talqor_intrinsic_string_builder_append_bool",
                    &[s.into(), v.into()],
                    false,
                ))
            }
            TextOp::Len { sink } => {
                let s = self.load_operand_as(func, sink, values, i64t.into());
                Ok(self.call_rt("talqor_intrinsic_string_builder_len", &[s.into()], false))
            }
            TextOp::Clear { sink } => {
                let s = self.load_operand_as(func, sink, values, i64t.into());
                Ok(self.call_rt("talqor_intrinsic_string_builder_clear", &[s.into()], false))
            }
            TextOp::Finish { sink } => {
                let s = self.load_operand_as(func, sink, values, i64t.into());
                Ok(self.call_rt(
                    "talqor_intrinsic_string_builder_finish",
                    &[s.into()],
                    false,
                ))
            }
        }
    }

    fn emit_task_op(
        &self,
        func: &LowFunction,
        block_id: BlockId,
        inst_idx: usize,
        op: &TaskOp,
        values: &[Option<BasicValueEnum<'ctx>>],
    ) -> Result<BasicValueEnum<'ctx>, String> {
        let i64t = self.ctx.i64_type();
        let f64t = self.ctx.f64_type();
        match op {
            TaskOp::ReadyValue { value } => Ok(self.load_operand(func, value, values)),
            TaskOp::Poll { task } => {
                let t = self.load_operand_as(func, task, values, i64t.into());
                Ok(self.call_rt("talqor_task_poll", &[t.into()], false))
            }
            TaskOp::FrameLoad {
                frame,
                slot,
                loaded_ty,
                ..
            } => {
                let f = self.load_operand_as(func, frame, values, i64t.into());
                let s = self.load_operand_as(func, slot, values, i64t.into());
                let rt = match *loaded_ty {
                    LowType::F64 => "talqor_task_get_local_f64",
                    LowType::Pointer(kind) => {
                        if low_pointer_kind_to_tag(kind).is_none() {
                            return Err(format!(
                                "low_llvm: TaskOp::FrameLoad unsupported non-ARC/untagged pointer kind {:?}",
                                kind
                            ));
                        }
                        "talqor_task_get_local_ptr"
                    }
                    _ => "talqor_task_get_local_i64",
                };
                Ok(self.call_rt(rt, &[f.into(), s.into()], false))
            }
            TaskOp::FrameStore {
                frame,
                slot,
                value,
                ..
            } => {
                let f = self.load_operand_as(func, frame, values, i64t.into());
                let s = self.load_operand_as(func, slot, values, i64t.into());
                match value.ty {
                    LowType::F64 => {
                        let v = self.load_operand_as(func, value, values, f64t.into());
                        self.call_rt("talqor_task_set_local_f64", &[f.into(), s.into(), v.into()], true);
                    }
                    LowType::Pointer(kind) => {
                        let Some(tag) = low_pointer_kind_to_tag(kind) else {
                            return Err(format!(
                                "low_llvm: TaskOp::FrameStore requires a concrete ARC tag; unsupported pointer kind {:?}",
                                kind
                            ));
                        };
                        let tag_v = i64t.const_int(tag as u64, true);
                        let v = self.load_operand_as(func, value, values, i64t.into());
                        self.call_rt(
                            "talqor_task_set_local_ptr",
                            &[f.into(), s.into(), tag_v.into(), v.into()],
                            true,
                        );
                        if !is_const_zero_low(value) && is_cycle_capable_store_tag(tag) {
                            if let Some((sid, hflags)) =
                                self.hazard_shadow_site_meta(func, block_id, inst_idx)
                            {
                                self.emit_low_llvm_hazard_shadow_probe(
                                    runtime::TAG_TASK,
                                    f.into_int_value(),
                                    tag_v,
                                    v.into_int_value(),
                                    sid,
                                    hflags,
                                );
                            }
                            if let Some(site_id) = self.site_needs_sscc_barrier(func, block_id, inst_idx)
                            {
                                self.emit_low_llvm_sscc_store_barrier_null_guarded(
                                    runtime::TAG_TASK,
                                    f.into_int_value(),
                                    site_id,
                                    false,
                                );
                            }
                        }
                    }
                    _ => {
                        let v = self.load_operand_as(func, value, values, i64t.into());
                        self.call_rt("talqor_task_set_local_i64", &[f.into(), s.into(), v.into()], true);
                    }
                }
                Ok(i64t.const_zero().as_basic_value_enum())
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_call(
        &mut self,
        func: &LowFunction,
        low_mod: &LowModule,
        block_id: BlockId,
        inst_idx: usize,
        callee: &LowCallee,
        args: &[LowOperand],
        abi_params: &[LowType],
        result_ty: LowType,
        values: &[Option<BasicValueEnum<'ctx>>],
        slot_ptrs: &HashMap<u32, (PointerValue<'ctx>, LowStackSlot)>,
        stack_list_plan: &StackScalarListPlan,
        direct_slot_of: &HashMap<LowValueId, u32>,
        ptr_offset_values: &HashSet<LowValueId>,
    ) -> Result<BasicValueEnum<'ctx>, String> {
        let i64t = self.ctx.i64_type();
        let inline_barriers = self
            .codegen_cfg
            .cycle_collector
            .emits_sscc_store_barriers()
            .then(|| func.inline_struct_barriers.get(&(block_id, inst_idx)))
            .flatten()
            .filter(|bs| !bs.is_empty());

        if let Some(barriers) = inline_barriers {
            for b in barriers {
                let root_op = LowOperand {
                    ty: LowType::Pointer(crate::mir::low::LowPointerKind::Object),
                    kind: LowOperandKind::Value(b.root),
                };
                let root_val = self.load_operand_as(func, &root_op, values, i64t.into());
                let slot_off = i64t.const_int(u64::from(b.slot_offset), false);
                let num_slots = i64t.const_int(u64::from(b.num_slots), false);
                self.call_rt(
                    "talqor_sscc_enter_inline_mut",
                    &[root_val.into(), slot_off.into(), num_slots.into()],
                    true,
                );
            }
        }

        let call_res = match callee {
            LowCallee::Direct(name) => {
                let fn_val = *self
                    .user_funcs
                    .get(name.as_str())
                    .or_else(|| self.runtime_funcs.get(name.as_str()))
                    .ok_or_else(|| format!("low_llvm: undefined callee '{}'", name))?;
                let param_tys: Vec<BasicTypeEnum<'ctx>> =
                    fn_val.get_type().get_param_types().into_iter().collect();
                let call_args: Vec<BasicMetadataValueEnum<'ctx>> = args
                    .iter()
                    .zip(param_tys.iter())
                    .map(|(a, expected)| {
                        let v = if expected.is_pointer_type() {
                            let i64v = self
                                .load_operand_as(func, a, values, i64t.into())
                                .into_int_value();
                            self.ptr_from_i64(i64v, "call_arg_ptr")
                                .as_basic_value_enum()
                        } else {
                            self.load_operand_as(func, a, values, *expected)
                        };
                        v.into()
                    })
                    .collect();
                let call_name = if fn_val.get_type().get_return_type().is_none() {
                    ""
                } else {
                    "call"
                };
                let site = self
                    .builder
                    .build_call(fn_val, &call_args, call_name)
                    .expect("build_call");
                if result_ty == LowType::Void || fn_val.get_type().get_return_type().is_none() {
                    i64t.const_zero().as_basic_value_enum()
                } else {
                    match site.try_as_basic_value().left() {
                        Some(BasicValueEnum::PointerValue(pv)) => self
                            .builder
                            .build_ptr_to_int(pv, i64t, "call_ret_i64")
                            .expect("call ret ptrtoint")
                            .as_basic_value_enum(),
                        Some(other) => other,
                        None => i64t.const_zero().as_basic_value_enum(),
                    }
                }
            }

            LowCallee::Virtual {
                receiver,
                base_class: _,
                vtable_slot,
            } => {
                let ptr_ty = self.ctx.ptr_type(AddressSpace::default());
                let rx_i64 = self
                    .load_operand_as(func, receiver, values, i64t.into())
                    .into_int_value();
                let function = self.current_function();
                let zero_i64 = i64t.const_zero();
                let is_null = self
                    .builder
                    .build_int_compare(IntPredicate::EQ, rx_i64, zero_i64, "vcall_is_null")
                    .expect("vcall null cmp");
                let null_bb = self.ctx.append_basic_block(function, "vcall_null_err");
                let dispatch_bb = self.ctx.append_basic_block(function, "vcall_dispatch");
                let done_bb = self.ctx.append_basic_block(function, "vcall_done");
                self.build_branch_weighted(is_null, null_bb, dispatch_bb, false);

                self.builder.position_at_end(null_bb);
                self.call_rt("talqor_null_obj_error", &[], true);
                let null_end = self.builder.get_insert_block().expect("vcall null end");
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("vcall null br");

                self.builder.position_at_end(dispatch_bb);
                let rx_ptr = self.ptr_from_i64(rx_i64, "vcall_rx_ptr");
                let vt_field_ptr = self.gep_i8(rx_ptr, 16, "vcall_vt_field");
                // CRITICAL (ADR 0014 §3.3 & ADR 0015 §3.3): load of `[receiver + 16]` MUST be
                // non-invariant because GC/weak/SSCC mutate low 3 header flag bits in place.
                let raw_vt_val = self
                    .builder
                    .build_load(i64t, vt_field_ptr, "vcall_raw_vt")
                    .expect("vcall load raw_vt");
                if let Some(inst) = raw_vt_val.as_instruction_value() {
                    let _ = inst.set_alignment(8);
                }
                let mask = i64t.const_int(runtime::HDR_VTABLE_PTR_MASK as u64, true);
                let meta_i64 = self
                    .builder
                    .build_and(raw_vt_val.into_int_value(), mask, "vcall_meta_i64")
                    .expect("vcall mask vt");
                let meta_ptr = self.ptr_from_i64(meta_i64, "vcall_meta_ptr");

                // Immutable `.rodata` `TalqorTypeMeta` loads (`!invariant.load`).
                let inv_kind = self.ctx.get_kind_id("invariant.load");
                let empty_md = self.ctx.metadata_node(&[]);

                let ns_ptr = self.gep_i8(meta_ptr, 8, "vcall_ns_ptr");
                let ns_val = self
                    .builder
                    .build_load(i64t, ns_ptr, "vcall_num_slots")
                    .expect("vcall load num_slots");
                if let Some(inst) = ns_val.as_instruction_value() {
                    let _ = inst.set_alignment(8);
                    let _ = inst.set_metadata(empty_md, inv_kind);
                }
                let word_idx = self
                    .builder
                    .build_int_add(
                        ns_val.into_int_value(),
                        i64t.const_int((4 + *vtable_slot) as u64, false),
                        "vcall_word_idx",
                    )
                    .expect("vcall word_idx");
                let byte_off = self
                    .builder
                    .build_left_shift(word_idx, i64t.const_int(3, false), "vcall_byte_off")
                    .expect("vcall byte_off");
                let fn_slot_ptr = unsafe {
                    self.builder
                        .build_in_bounds_gep(self.ctx.i8_type(), meta_ptr, &[byte_off], "vcall_slot")
                }
                .expect("vcall slot gep");
                let fn_ptr_val = self
                    .builder
                    .build_load(ptr_ty, fn_slot_ptr, "vcall_fn_ptr")
                    .expect("vcall load fn_ptr");
                if let Some(inst) = fn_ptr_val.as_instruction_value() {
                    let _ = inst.set_alignment(8);
                    let _ = inst.set_metadata(empty_md, inv_kind);
                }

                let mut sig_params: Vec<BasicMetadataTypeEnum<'ctx>> =
                    Vec::with_capacity(args.len());
                for (i, a) in args.iter().enumerate() {
                    let lt = abi_params.get(i).copied().unwrap_or(a.ty);
                    sig_params.push(low_ty_to_llvm_meta(self.ctx, lt));
                }
                let fn_ty = fn_type_for_low(self.ctx, &sig_params, result_ty);
                let mut call_args: Vec<BasicMetadataValueEnum<'ctx>> =
                    Vec::with_capacity(args.len());
                for (i, a) in args.iter().enumerate() {
                    let lt = abi_params.get(i).copied().unwrap_or(a.ty);
                    let v = self.load_operand_as(func, a, values, low_ty_to_llvm_basic(self.ctx, lt));
                    call_args.push(v.into());
                }
                let call_name = if result_ty == LowType::Void { "" } else { "vcall" };
                let site = self
                    .builder
                    .build_indirect_call(fn_ty, fn_ptr_val.into_pointer_value(), &call_args, call_name)
                    .expect("vcall indirect call");
                let call_val = if result_ty == LowType::Void {
                    zero_i64.as_basic_value_enum()
                } else {
                    site.try_as_basic_value()
                        .left()
                        .unwrap_or_else(|| zero_i64.as_basic_value_enum())
                };
                let dispatch_end = self.builder.get_insert_block().expect("vcall dispatch end");
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("vcall dispatch br");

                self.builder.position_at_end(done_bb);
                if result_ty == LowType::Void {
                    zero_i64.as_basic_value_enum()
                } else {
                    let phi_ty = low_ty_to_llvm_basic(self.ctx, result_ty);
                    let zero_val = phi_ty.const_zero();
                    let phi = self.builder.build_phi(phi_ty, "vcall_res").expect("vcall phi");
                    phi.add_incoming(&[(&zero_val, null_end), (&call_val, dispatch_end)]);
                    phi.as_basic_value()
                }
            }

            LowCallee::Closure(closure_op) => {
                let closure_ptr = self.load_operand_as(func, closure_op, values, i64t.into());
                let func_int = self
                    .call_rt("talqor_closure_get_func", &[closure_ptr.into()], false)
                    .into_int_value();
                let fn_ptr = self.ptr_from_i64(func_int, "cl_ptr");

                let mut sig_params: Vec<BasicMetadataTypeEnum<'ctx>> =
                    Vec::with_capacity(1 + args.len());
                sig_params.push(BasicMetadataTypeEnum::IntType(i64t));
                for (i, a) in args.iter().enumerate() {
                    let lt = abi_params.get(i).copied().unwrap_or(a.ty);
                    sig_params.push(low_ty_to_llvm_meta(self.ctx, lt));
                }
                let fn_ty = fn_type_for_low(self.ctx, &sig_params, result_ty);

                let mut call_args: Vec<BasicMetadataValueEnum<'ctx>> =
                    Vec::with_capacity(1 + args.len());
                call_args.push(closure_ptr.into());
                for (i, a) in args.iter().enumerate() {
                    let lt = abi_params.get(i).copied().unwrap_or(a.ty);
                    let v = self.load_operand_as(func, a, values, low_ty_to_llvm_basic(self.ctx, lt));
                    call_args.push(v.into());
                }
                let site = self
                    .builder
                    .build_indirect_call(fn_ty, fn_ptr, &call_args, "cl_call")
                    .expect("indirect call");
                if result_ty == LowType::Void {
                    i64t.const_zero().as_basic_value_enum()
                } else {
                    site.try_as_basic_value()
                        .left()
                        .unwrap_or_else(|| i64t.const_zero().as_basic_value_enum())
                }
            }

            LowCallee::Runtime(name) => {
                if let Some(val) = self.try_emit_low_runtime_fast_path(
                    func,
                    low_mod,
                    block_id,
                    inst_idx,
                    name,
                    args,
                    values,
                    slot_ptrs,
                    stack_list_plan,
                    direct_slot_of,
                    ptr_offset_values,
                ) {
                    val
                } else if let Some(val) = self.try_emit_low_typed_list_push_fast_path(
                    func,
                    block_id,
                    inst_idx,
                    name,
                    args,
                    values,
                ) {
                    val
                } else {
                    let resolved_name = if name == "talqor_arc_release"
                        && self.codegen_cfg.br_live_root_filter
                        && !self.codegen_cfg.cycle_collector.is_sscc_family()
                        && func
                            .br_live_root_filtered_releases
                            .contains(&(block_id, inst_idx))
                    {
                        "talqor_arc_release_live_root_filtered"
                    } else {
                        name.as_str()
                    };
                    let fn_val = *self
                        .runtime_funcs
                        .get(resolved_name)
                        .ok_or_else(|| {
                            format!("low_llvm: undefined runtime callee '{}'", resolved_name)
                        })?;
                    let param_tys: Vec<BasicTypeEnum<'ctx>> =
                        fn_val.get_type().get_param_types().into_iter().collect();
                    let mut call_args: Vec<BasicMetadataValueEnum<'ctx>> = args
                        .iter()
                        .enumerate()
                        .map(|(i, a)| {
                            let expected = param_tys
                                .get(i)
                                .copied()
                                .unwrap_or_else(|| low_ty_to_llvm_basic(self.ctx, a.ty));
                            self.load_operand_as(func, a, values, expected).into()
                        })
                        .collect();
                    // `#126` R1 / `#171` B1: mark non-heap `StructSlot`/`Weak`/`PtrOffset`/`__sret`
                    // receivers on fallback `obj_store_{ptr,any}` calls so runtime never reads `+16` OOB.
                    if matches!(
                        name.as_str(),
                        "talqor_intrinsic_obj_store_ptr" | "talqor_intrinsic_obj_store_any"
                    ) && call_args.len() > 4
                        && args
                            .first()
                            .is_some_and(|a| is_non_heap_base_operand_low(a, ptr_offset_values))
                    {
                        if let BasicMetadataValueEnum::IntValue(flags_iv) = call_args[4] {
                            let marked = self
                                .builder
                                .build_or(
                                    flags_iv,
                                    i64t.const_int(
                                        runtime::ARC_STORE_FLAG_NON_HEAP_BASE as u64,
                                        false,
                                    ),
                                    "non_heap_store_flags",
                                )
                                .expect("or non_heap_store_flags");
                            call_args[4] = marked.into();
                        }
                    }
                    // `#171` B3: preserve hard-trap parity outside `try` (`check_null == 1`) for
                    // `talqor_intrinsic_obj_store_any`, leaving `check_null == 2` to soft-raise.
                    if name == "talqor_intrinsic_obj_store_any"
                        && args.get(5).and_then(const_int_low) == Some(1)
                    {
                        if let Some(BasicMetadataValueEnum::IntValue(base_iv)) = call_args.first() {
                            self.emit_llvm_nonnull_trap_guard(*base_iv);
                        }
                    }
                    let site = self
                        .builder
                        .build_call(fn_val, &call_args, "rtcall")
                        .expect("rtcall");

                    self.maybe_emit_runtime_call_sscc_barrier(
                        func,
                        block_id,
                        inst_idx,
                        name,
                        args,
                        values,
                        ptr_offset_values,
                    );

                    if result_ty == LowType::Void {
                        i64t.const_zero().as_basic_value_enum()
                    } else {
                        site.try_as_basic_value()
                            .left()
                            .unwrap_or_else(|| i64t.const_zero().as_basic_value_enum())
                    }
                }
            }
        };

        if let Some(barriers) = inline_barriers {
            for _ in barriers {
                self.call_rt("talqor_sscc_exit_inline_mut", &[], true);
            }
            let mut seen_roots: Vec<LowValueId> = Vec::with_capacity(barriers.len());
            for b in barriers {
                if seen_roots.contains(&b.root) {
                    continue;
                }
                seen_roots.push(b.root);
                let root_op = LowOperand {
                    ty: LowType::Pointer(crate::mir::low::LowPointerKind::Object),
                    kind: LowOperandKind::Value(b.root),
                };
                let root_val = self
                    .load_operand_as(func, &root_op, values, i64t.into())
                    .into_int_value();
                self.emit_low_llvm_sscc_store_barrier_null_guarded(
                    runtime::TAG_OBJECT,
                    root_val,
                    b.site_id,
                    true,
                );
            }
        }

        Ok(call_res)
    }

    // -----------------------------------------------------------------------
    // Runtime Fast-Paths + 2-Level TBAA + @llvm.assume + SSCC Store Barriers
    // -----------------------------------------------------------------------

    /// Returns `None` when no SSCC store barrier is needed (non-SSCC mode or statically
    /// proved acyclic via `witness_by_site`), `Some(Some(site_id))` when an indexed
    /// diagnostic site exists, or `Some(None)` when unindexed (avoids misattributing to site 0).
    fn site_needs_sscc_barrier(
        &self,
        func: &LowFunction,
        block_id: BlockId,
        inst_idx: usize,
    ) -> Option<Option<u32>> {
        if !self.codegen_cfg.cycle_collector.emits_sscc_store_barriers() {
            return None;
        }
        if func.witness_by_site.contains_key(&(block_id, inst_idx)) {
            return None;
        }
        if func
            .unsafe_hazard_elided_sites
            .contains(&(block_id, inst_idx))
        {
            return None;
        }
        Some(func.site_id_by_inst.get(&(block_id, inst_idx)).copied())
    }

    fn hazard_shadow_site_meta(
        &self,
        func: &LowFunction,
        block_id: BlockId,
        inst_idx: usize,
    ) -> Option<(u32, u64)> {
        if !self.sscc_flags.hazard_shadow
            || !self.codegen_cfg.cycle_collector.emits_sscc_store_barriers()
        {
            return None;
        }
        let sid = *func.site_id_by_inst.get(&(block_id, inst_idx))?;
        let flags = func
            .hazard_site_flags
            .get(&(block_id, inst_idx))
            .copied()
            .unwrap_or(0);
        Some((sid, flags))
    }

    fn emit_low_llvm_hazard_shadow_probe(
        &self,
        rx_tag: i64,
        rx_val: IntValue<'ctx>,
        val_tag: IntValue<'ctx>,
        val_val: IntValue<'ctx>,
        site_id: u32,
        flags: u64,
    ) {
        let i64t = self.ctx.i64_type();
        let rx_t = i64t.const_int(rx_tag as u64, true);
        let sid = i64t.const_int(u64::from(site_id), false);
        let fl = i64t.const_int(flags, false);
        self.call_rt(
            "talqor_sscc_hazard_shadow_probe",
            &[
                rx_t.into(),
                rx_val.into(),
                val_tag.into(),
                val_val.into(),
                sid.into(),
                fl.into(),
            ],
            true,
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn maybe_emit_runtime_call_sscc_barrier(
        &self,
        func: &LowFunction,
        block_id: BlockId,
        inst_idx: usize,
        name: &str,
        args: &[LowOperand],
        values: &[Option<BasicValueEnum<'ctx>>],
        non_heap_base_values: &HashSet<LowValueId>,
    ) {
        let hazard_meta = self.hazard_shadow_site_meta(func, block_id, inst_idx);
        let barrier_site = self.site_needs_sscc_barrier(func, block_id, inst_idx);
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
            if rx_tag == runtime::TAG_OBJECT
                && is_non_heap_base_operand_low(rx_op, non_heap_base_values)
            {
                return;
            }
            let i64t = self.ctx.i64_type();
            let rx_val = self
                .load_operand_as(func, rx_op, values, i64t.into())
                .into_int_value();
            if let Some((sid, mut hflags)) = hazard_meta {
                let val_tag_v = if let Some(ti) = tag_idx {
                    if let Some(t_op) = args.get(ti) {
                        self.load_operand_as(func, t_op, values, i64t.into())
                            .into_int_value()
                    } else {
                        i64t.const_int(runtime::TAG_NONE as u64, true)
                    }
                } else if name == "talqor_task_set_awaiting" {
                    i64t.const_int(runtime::TAG_TASK as u64, true)
                } else {
                    i64t.const_int(runtime::TAG_NONE as u64, true)
                };
                let val_v = if let Some(vi) = val_idx {
                    if let Some(v_op) = args.get(vi) {
                        self.load_operand_as(func, v_op, values, i64t.into())
                            .into_int_value()
                    } else {
                        i64t.const_zero()
                    }
                } else if let Some(si) = split_slot_idx {
                    hflags |= runtime::HAZARD_PROBE_VAL_IS_SLOT_IDX;
                    if let Some(s_op) = args.get(si) {
                        self.load_operand_as(func, s_op, values, i64t.into())
                            .into_int_value()
                    } else {
                        i64t.const_zero()
                    }
                } else {
                    i64t.const_zero()
                };
                self.emit_low_llvm_hazard_shadow_probe(
                    rx_tag, rx_val, val_tag_v, val_v, sid, hflags,
                );
            }
            if let Some(site_id) = barrier_site {
                self.emit_low_llvm_sscc_store_barrier_null_guarded(
                    rx_tag,
                    rx_val,
                    site_id,
                    allow_inline,
                );
            }
        }
    }

    fn obj_field_tbaa_for(
        &mut self,
        func: &LowFunction,
        base_op: &LowOperand,
        offset: i64,
        low_mod: &LowModule,
        direct_slot_of: &HashMap<LowValueId, u32>,
        ptr_offset_values: &HashSet<LowValueId>,
    ) -> MetadataValue<'ctx> {
        if offset < runtime::TALQOR_OBJ_HEADER_BYTES as i64 {
            return self.tbaa.obj_field;
        }
        if is_non_heap_base_operand_low(base_op, ptr_offset_values) {
            return self.tbaa.obj_field;
        }
        let LowOperandKind::Value(vid) = base_op.kind else {
            return self.tbaa.obj_field;
        };
        if direct_slot_of.contains_key(&vid) {
            return self.tbaa.obj_field;
        }
        let Some(ty) = func.source_value_types.get(vid as usize) else {
            return self.tbaa.obj_field;
        };
        let (TyKind::Class(class_name) | TyKind::Enum(class_name)) = ty.non_null() else {
            return self.tbaa.obj_field;
        };
        let Some(layout) = low_mod.type_layouts.get(class_name) else {
            return self.tbaa.obj_field;
        };
        if layout.is_structure {
            return self.tbaa.obj_field;
        }
        for field in &layout.fields {
            if let MirFieldStorageKind::InlineStruct { byte_size, .. } = field.storage {
                let start = field.byte_offset;
                let end = start.saturating_add(byte_size as i64);
                if offset >= start && offset < end {
                    return self.tbaa.obj_field;
                }
            }
        }
        // Use the root ancestor class name so `Base` and `Sub` prefix field accesses
        // share the same TBAA leaf and never violate LLVM strict aliasing.
        let root_class = crate::mir::root_ancestor_class(class_name.as_str(), &low_mod.type_layouts);
        self.tbaa.obj_field_leaf(self.ctx, root_class, offset)
    }

    #[allow(clippy::too_many_arguments)]
    fn try_emit_low_runtime_fast_path(
        &mut self,
        func: &LowFunction,
        low_mod: &LowModule,
        block_id: BlockId,
        inst_idx: usize,
        name: &str,
        args: &[LowOperand],
        values: &[Option<BasicValueEnum<'ctx>>],
        slot_ptrs: &HashMap<u32, (PointerValue<'ctx>, LowStackSlot)>,
        stack_list_plan: &StackScalarListPlan,
        direct_slot_of: &HashMap<LowValueId, u32>,
        ptr_offset_values: &HashSet<LowValueId>,
    ) -> Option<BasicValueEnum<'ctx>> {
        let i64t = self.ctx.i64_type();
        let f64t = self.ctx.f64_type();
        match backend_runtime_fast_path(name)? {
            BackendRuntimeFastPath::ContainerLenLoad => {
                let ptr = self
                    .load_operand_as(func, args.first()?, values, i64t.into())
                    .into_int_value();
                if name == "talqor_intrinsic_list_len_known" {
                    Some(self.emit_low_list_len_and_cache(ptr))
                } else {
                    Some(self.emit_nullable_i64_header_load(
                        ptr,
                        TALQOR_CONTAINER_LEN_OFFSET as i64,
                        "rtfast_len",
                    ))
                }
            }
            BackendRuntimeFastPath::GuardedVectorLoad => {
                let ptr = self
                    .load_operand_as(func, args.first()?, values, i64t.into())
                    .into_int_value();
                let idx = self
                    .load_operand_as(func, args.get(1)?, values, i64t.into())
                    .into_int_value();
                Some(self.emit_guarded_vector_load(ptr, idx))
            }
            BackendRuntimeFastPath::UncheckedVectorLoad => {
                let ptr = self
                    .load_operand_as(func, args.first()?, values, i64t.into())
                    .into_int_value();
                let idx = self
                    .load_operand_as(func, args.get(1)?, values, i64t.into())
                    .into_int_value();
                Some(self.emit_unchecked_vector_load(ptr, idx))
            }
            BackendRuntimeFastPath::Identity => {
                Some(self.load_operand_as(func, args.first()?, values, i64t.into()))
            }
            BackendRuntimeFastPath::ObjAllocFixed => {
                let type_id = const_int_low(args.first()?)?;
                let &global = self.type_meta.get(&type_id)?;
                let meta_addr = self.type_meta_addr(global);
                Some(self.call_rt("talqor_obj_alloc_meta", &[meta_addr.into()], false))
            }
            BackendRuntimeFastPath::StructStackAlloc => {
                let slot_id = u32::try_from(const_int_low(args.first()?)?).ok()?;
                let &(slot_ptr, _) = slot_ptrs.get(&slot_id)?;
                Some(
                    self.builder
                        .build_ptr_to_int(slot_ptr, i64t, "struct_slot_addr")
                        .expect("slot ptrtoint")
                        .as_basic_value_enum(),
                )
            }
            BackendRuntimeFastPath::StructBox => {
                let src_ptr = self.load_operand_as(func, args.first()?, values, i64t.into());
                let type_id = const_int_low(args.get(1)?)?;
                let &global = self.type_meta.get(&type_id)?;
                let meta_addr = self.type_meta_addr(global);
                Some(self.call_rt(
                    "talqor_struct_box_meta",
                    &[src_ptr.into(), meta_addr.into()],
                    false,
                ))
            }
            BackendRuntimeFastPath::StructUnbox => {
                let dst_ptr = self.load_operand_as(func, args.first()?, values, i64t.into());
                let box_ptr = self.load_operand_as(func, args.get(1)?, values, i64t.into());
                let type_id = const_int_low(args.get(2)?)?;
                let &global = self.type_meta.get(&type_id)?;
                let meta_addr = self.type_meta_addr(global);
                self.call_rt(
                    "talqor_struct_unbox_meta",
                    &[dst_ptr.into(), box_ptr.into(), meta_addr.into()],
                    true,
                );
                Some(i64t.const_zero().as_basic_value_enum())
            }
            BackendRuntimeFastPath::PtrOffset => {
                let base = self
                    .load_operand_as(func, args.first()?, values, i64t.into())
                    .into_int_value();
                let off = self
                    .load_operand_as(func, args.get(1)?, values, i64t.into())
                    .into_int_value();
                Some(
                    self.builder
                        .build_int_add(base, off, "ptr_offset")
                        .expect("ptr_offset")
                        .as_basic_value_enum(),
                )
            }
            BackendRuntimeFastPath::MemLoadI64 | BackendRuntimeFastPath::MemLoadF64 => {
                let is_f64 = name == "talqor_intrinsic_mem_load_f64";
                let val_ty: BasicTypeEnum<'ctx> = if is_f64 { f64t.into() } else { i64t.into() };
                let base_op = args.first()?;
                let offset = const_int_low(args.get(1)?)?;
                let check_null = const_int_low(args.get(2)?)?;
                let align = slot_align(offset);
                if let Some((slot_ptr, _)) = direct_slot_ptr_for(base_op, direct_slot_of, slot_ptrs)
                {
                    let fp = self.gep_i8(slot_ptr, offset, "struct_field_ptr");
                    return Some(self.build_tbaa_load(
                        val_ty,
                        fp,
                        self.tbaa.obj_field,
                        align,
                        "struct_field_val",
                    ));
                }
                let field_tbaa = self.obj_field_tbaa_for(
                    func,
                    base_op,
                    offset,
                    low_mod,
                    direct_slot_of,
                    ptr_offset_values,
                );
                let base_deref = heap_base_deref_bytes_low(
                    func,
                    base_op,
                    low_mod,
                    direct_slot_of,
                    ptr_offset_values,
                );
                let base_val = self
                    .load_operand_as(func, base_op, values, i64t.into())
                    .into_int_value();
                Some(self.emit_checked_mem_load(
                    val_ty, is_f64, base_val, offset, check_null, field_tbaa, base_deref,
                ))
            }
            BackendRuntimeFastPath::MemStoreI64 | BackendRuntimeFastPath::MemStoreF64 => {
                let is_f64 = name == "talqor_intrinsic_mem_store_f64";
                let val_ty: BasicTypeEnum<'ctx> = if is_f64 { f64t.into() } else { i64t.into() };
                let base_op = args.first()?;
                let offset = const_int_low(args.get(1)?)?;
                let val = self.load_operand_as(func, args.get(2)?, values, val_ty);
                let check_null = const_int_low(args.get(3)?)?;
                let align = slot_align(offset);
                if let Some((slot_ptr, _)) = direct_slot_ptr_for(base_op, direct_slot_of, slot_ptrs)
                {
                    let fp = self.gep_i8(slot_ptr, offset, "struct_field_ptr");
                    self.build_tbaa_store(fp, val, self.tbaa.obj_field, align);
                    return Some(i64t.const_zero().as_basic_value_enum());
                }
                let field_tbaa = self.obj_field_tbaa_for(
                    func,
                    base_op,
                    offset,
                    low_mod,
                    direct_slot_of,
                    ptr_offset_values,
                );
                let base_deref = heap_base_deref_bytes_low(
                    func,
                    base_op,
                    low_mod,
                    direct_slot_of,
                    ptr_offset_values,
                );
                let base_val = self
                    .load_operand_as(func, base_op, values, i64t.into())
                    .into_int_value();
                Some(self.emit_checked_mem_store(
                    val, base_val, offset, check_null, field_tbaa, base_deref,
                ))
            }
            BackendRuntimeFastPath::ObjLoadPtr => {
                let base_op = args.first()?;
                let offset = const_int_low(args.get(1)?)?;
                let tag = const_int_low(args.get(2)?)?;
                let check_null = const_int_low(args.get(3)?)?;
                let align = slot_align(offset);
                if let Some((slot_ptr, _)) = direct_slot_ptr_for(base_op, direct_slot_of, slot_ptrs)
                {
                    let fp = self.gep_i8(slot_ptr, offset, "struct_ptr_field");
                    let val = self
                        .build_tbaa_load(i64t.into(), fp, self.tbaa.obj_field, align, "struct_ptr")
                        .into_int_value();
                    self.emit_low_llvm_retain_if_nonnull(tag, val);
                    return Some(val.as_basic_value_enum());
                }
                let field_tbaa = self.obj_field_tbaa_for(
                    func,
                    base_op,
                    offset,
                    low_mod,
                    direct_slot_of,
                    ptr_offset_values,
                );
                let base_deref = heap_base_deref_bytes_low(
                    func,
                    base_op,
                    low_mod,
                    direct_slot_of,
                    ptr_offset_values,
                );
                let base_val = self
                    .load_operand_as(func, base_op, values, i64t.into())
                    .into_int_value();
                let loaded = self
                    .emit_checked_mem_load(
                        i64t.into(),
                        false,
                        base_val,
                        offset,
                        check_null,
                        field_tbaa,
                        base_deref,
                    )
                    .into_int_value();
                self.emit_low_llvm_retain_if_nonnull(tag, loaded);
                Some(loaded.as_basic_value_enum())
            }
            BackendRuntimeFastPath::ObjStorePtr => {
                let base_op = args.first()?;
                let offset = const_int_low(args.get(1)?)?;
                let tag = const_int_low(args.get(2)?)?;
                let new_val_op = args.get(3)?;
                let store_flags = const_int_low(args.get(4)?)?;
                let check_null = const_int_low(args.get(5)?)?;
                let align = slot_align(offset);
                let is_const_zero = is_const_zero_low(new_val_op);
                let retain_bit = (store_flags & runtime::ARC_STORE_FLAG_RETAIN_NEW) != 0;
                let should_retain_new = retain_bit && !is_const_zero;
                let should_release_old =
                    (store_flags & runtime::ARC_STORE_FLAG_SKIP_RELEASE_OLD) == 0;
                let needs_null_drop = !retain_bit && !is_const_zero;
                let base_is_heap_obj = !is_non_heap_base_operand_low(base_op, ptr_offset_values);
                let sscc_site = if base_is_heap_obj
                    && !is_const_zero
                    && is_cycle_capable_store_tag(tag)
                {
                    self.site_needs_sscc_barrier(func, block_id, inst_idx)
                } else {
                    None
                };
                let hazard_probe = if base_is_heap_obj
                    && !is_const_zero
                    && is_cycle_capable_store_tag(tag)
                {
                    self.hazard_shadow_site_meta(func, block_id, inst_idx)
                } else {
                    None
                };

                if let Some((slot_ptr, _)) = direct_slot_ptr_for(base_op, direct_slot_of, slot_ptrs)
                {
                    let new_val = self
                        .load_operand_as(func, new_val_op, values, i64t.into())
                        .into_int_value();
                    if should_retain_new {
                        self.emit_low_llvm_retain_if_nonnull(tag, new_val);
                    }
                    let fp = self.gep_i8(slot_ptr, offset, "struct_ptr_field");
                    let old_val = should_release_old.then(|| {
                        self.build_tbaa_load(
                            i64t.into(),
                            fp,
                            self.tbaa.obj_field,
                            align,
                            "struct_old_ptr",
                        )
                        .into_int_value()
                    });
                    self.build_tbaa_store(fp, new_val, self.tbaa.obj_field, align);
                    if let Some(old_val) = old_val {
                        self.emit_low_llvm_release_if_nonnull(tag, old_val);
                    }
                    return Some(i64t.const_zero().as_basic_value_enum());
                }

                let field_tbaa = self.obj_field_tbaa_for(
                    func,
                    base_op,
                    offset,
                    low_mod,
                    direct_slot_of,
                    ptr_offset_values,
                );
                let base_deref = heap_base_deref_bytes_low(
                    func,
                    base_op,
                    low_mod,
                    direct_slot_of,
                    ptr_offset_values,
                );
                let base_val = self
                    .load_operand_as(func, base_op, values, i64t.into())
                    .into_int_value();
                let new_val = self
                    .load_operand_as(func, new_val_op, values, i64t.into())
                    .into_int_value();
                Some(self.emit_checked_obj_store_ptr(
                    base_val,
                    offset,
                    tag,
                    new_val,
                    should_retain_new,
                    should_release_old,
                    needs_null_drop,
                    check_null,
                    field_tbaa,
                    base_deref,
                    base_is_heap_obj,
                    sscc_site,
                    hazard_probe,
                ))
            }
            BackendRuntimeFastPath::TypedListLoadI64
            | BackendRuntimeFastPath::TypedListLoadF64
            | BackendRuntimeFastPath::TypedListLoadPtr => {
                let is_f64 = name == "talqor_intrinsic_typed_list_load_f64";
                let is_ptr = name == "talqor_intrinsic_typed_list_load_ptr";
                let elem_ty: BasicTypeEnum<'ctx> = if is_f64 { f64t.into() } else { i64t.into() };
                let list_op = args.first()?;
                let list_val = self
                    .load_operand_as(func, list_op, values, i64t.into())
                    .into_int_value();
                let idx_val = self
                    .load_operand_as(func, args.get(1)?, values, i64t.into())
                    .into_int_value();
                let (retain_tag, check_mode) = if is_ptr {
                    (Some(const_int_low(args.get(2)?)?), const_int_low(args.get(3)?)?)
                } else {
                    (None, const_int_low(args.get(2)?)?)
                };
                if !is_f64 && !is_ptr && stack_list_plan.is_packed_bool_operand(list_op) {
                    return Some(self.emit_low_packed_bool_list_load(
                        list_val, idx_val, check_mode,
                    ));
                }
                Some(self.emit_low_typed_list_load(
                    elem_ty, is_f64, retain_tag, list_val, idx_val, check_mode,
                ))
            }
            BackendRuntimeFastPath::TypedListStoreI64 | BackendRuntimeFastPath::TypedListStoreF64 => {
                let is_f64 = name == "talqor_intrinsic_typed_list_store_f64";
                let elem_ty: BasicTypeEnum<'ctx> = if is_f64 { f64t.into() } else { i64t.into() };
                let list_op = args.first()?;
                let list_val = self
                    .load_operand_as(func, list_op, values, i64t.into())
                    .into_int_value();
                let idx_val = self
                    .load_operand_as(func, args.get(1)?, values, i64t.into())
                    .into_int_value();
                let val = self.load_operand_as(func, args.get(2)?, values, elem_ty);
                let check_mode = const_int_low(args.get(3)?)?;
                if !is_f64 && stack_list_plan.is_packed_bool_operand(list_op) {
                    return Some(self.emit_low_packed_bool_list_store(
                        list_val,
                        idx_val,
                        val.into_int_value(),
                        check_mode,
                    ));
                }
                Some(self.emit_low_typed_list_scalar_store(
                    list_val, idx_val, val, is_f64, check_mode,
                ))
            }
            BackendRuntimeFastPath::TypedListStorePtr => {
                let list_val = self
                    .load_operand_as(func, args.first()?, values, i64t.into())
                    .into_int_value();
                let idx_val = self
                    .load_operand_as(func, args.get(1)?, values, i64t.into())
                    .into_int_value();
                let tag = const_int_low(args.get(2)?)?;
                let new_val_op = args.get(3)?;
                let store_flags = const_int_low(args.get(4)?)?;
                let check_mode = const_int_low(args.get(5)?)?;
                let is_const_zero = is_const_zero_low(new_val_op);
                let new_val = self
                    .load_operand_as(func, new_val_op, values, i64t.into())
                    .into_int_value();
                let sscc_site = if !is_const_zero && is_cycle_capable_store_tag(tag) {
                    self.site_needs_sscc_barrier(func, block_id, inst_idx)
                } else {
                    None
                };
                let hazard_probe = if !is_const_zero && is_cycle_capable_store_tag(tag) {
                    self.hazard_shadow_site_meta(func, block_id, inst_idx)
                } else {
                    None
                };
                Some(self.emit_low_typed_list_store_ptr(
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
                if !self.codegen_cfg.inline_arc_fast_paths {
                    return None;
                }
                let tag = const_int_low(args.first()?)?;
                if tag != runtime::TAG_OBJECT && tag != runtime::TAG_LIST {
                    return None;
                }
                let ptr_op = args.get(1)?;
                if !is_const_zero_low(ptr_op) {
                    let val = self
                        .load_operand_as(func, ptr_op, values, i64t.into())
                        .into_int_value();
                    self.emit_low_llvm_retain_if_nonnull(tag, val);
                }
                Some(i64t.const_zero().as_basic_value_enum())
            }
            BackendRuntimeFastPath::ArcRelease => {
                if !self.codegen_cfg.inline_arc_fast_paths {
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
                    let val = self
                        .load_operand_as(func, ptr_op, values, i64t.into())
                        .into_int_value();
                    let skip_purple_on_br = self.codegen_cfg.br_live_root_filter
                        && !self.codegen_cfg.cycle_collector.is_sscc_family()
                        && func
                            .br_live_root_filtered_releases
                            .contains(&(block_id, inst_idx));
                    self.emit_low_llvm_release_if_nonnull_filtered(tag, val, skip_purple_on_br);
                }
                Some(i64t.const_zero().as_basic_value_enum())
            }
            BackendRuntimeFastPath::MathSqrt => {
                let x = self
                    .load_operand_as(func, args.first()?, values, f64t.into())
                    .into_float_value();
                Some(self.emit_unary_f64_intrinsic("llvm.sqrt", x, "math_sqrt"))
            }
            BackendRuntimeFastPath::MathAbsF64 => {
                let x = self
                    .load_operand_as(func, args.first()?, values, f64t.into())
                    .into_float_value();
                Some(self.emit_unary_f64_intrinsic("llvm.fabs", x, "math_fabs"))
            }
            BackendRuntimeFastPath::MathFloor => {
                let x = self
                    .load_operand_as(func, args.first()?, values, f64t.into())
                    .into_float_value();
                Some(self.emit_unary_f64_intrinsic("llvm.floor", x, "math_floor"))
            }
            BackendRuntimeFastPath::MathCeil => {
                let x = self
                    .load_operand_as(func, args.first()?, values, f64t.into())
                    .into_float_value();
                Some(self.emit_unary_f64_intrinsic("llvm.ceil", x, "math_ceil"))
            }
            BackendRuntimeFastPath::MathAbsI64 => {
                let x = self
                    .load_operand_as(func, args.first()?, values, i64t.into())
                    .into_int_value();
                let zero = i64t.const_zero();
                let neg = self
                    .builder
                    .build_int_compare(IntPredicate::SLT, x, zero, "abs_neg")
                    .expect("slt");
                let nx = self.builder.build_int_sub(zero, x, "abs_sub").expect("sub");
                Some(
                    self.builder
                        .build_select(neg, nx, x, "math_abs_i64")
                        .expect("select"),
                )
            }
            BackendRuntimeFastPath::MathMinI64 => {
                let a = self
                    .load_operand_as(func, args.first()?, values, i64t.into())
                    .into_int_value();
                let b = self
                    .load_operand_as(func, args.get(1)?, values, i64t.into())
                    .into_int_value();
                let lt = self
                    .builder
                    .build_int_compare(IntPredicate::SLT, a, b, "min_lt")
                    .expect("slt");
                Some(self.builder.build_select(lt, a, b, "math_min").expect("sel"))
            }
            BackendRuntimeFastPath::MathMaxI64 => {
                let a = self
                    .load_operand_as(func, args.first()?, values, i64t.into())
                    .into_int_value();
                let b = self
                    .load_operand_as(func, args.get(1)?, values, i64t.into())
                    .into_int_value();
                let gt = self
                    .builder
                    .build_int_compare(IntPredicate::SGT, a, b, "max_gt")
                    .expect("sgt");
                Some(self.builder.build_select(gt, a, b, "math_max").expect("sel"))
            }
            BackendRuntimeFastPath::GuardedListI64Load
            | BackendRuntimeFastPath::BufferPushUnchecked(_)
            | BackendRuntimeFastPath::BufferLoadUnchecked(_)
            | BackendRuntimeFastPath::BufferI64Clear => None,
        }
    }

    // -----------------------------------------------------------------------
    // Memory, Typed-List, Vector, ARC & SSCC LLVM Emission Helpers
    // -----------------------------------------------------------------------

    #[allow(clippy::too_many_arguments)]
    fn emit_checked_mem_load(
        &self,
        val_ty: BasicTypeEnum<'ctx>,
        is_f64: bool,
        base_val: IntValue<'ctx>,
        offset: i64,
        check_null: i64,
        field_tbaa: MetadataValue<'ctx>,
        base_deref: Option<u64>,
    ) -> BasicValueEnum<'ctx> {
        let align = slot_align(offset);
        match check_null {
            0 => {
                let base_ptr = self.ptr_from_i64(base_val, "mem_base_ptr");
                if let Some(n) = base_deref {
                    self.emit_llvm_assume_deref_align(base_ptr, n);
                }
                let fp = self.gep_i8(base_ptr, offset, "mem_field_ptr");
                self.build_tbaa_load(val_ty, fp, field_tbaa, align, "mem_val")
            }
            1 => {
                self.emit_llvm_nonnull_trap_guard(base_val);
                let base_ptr = self.ptr_from_i64(base_val, "mem_base_ptr");
                if let Some(n) = base_deref {
                    self.emit_llvm_assume_deref_align(base_ptr, n);
                }
                let fp = self.gep_i8(base_ptr, offset, "mem_field_ptr");
                self.build_tbaa_load(val_ty, fp, field_tbaa, align, "mem_val")
            }
            _ => {
                let function = self.current_function();
                let zero_i64 = self.ctx.i64_type().const_zero();
                let is_null = self
                    .builder
                    .build_int_compare(IntPredicate::EQ, base_val, zero_i64, "mem_is_null")
                    .expect("null cmp");
                let null_bb = self.ctx.append_basic_block(function, "mem_null_err");
                let load_bb = self.ctx.append_basic_block(function, "mem_nonnull");
                let done_bb = self.ctx.append_basic_block(function, "mem_done");
                self.build_branch_weighted(is_null, null_bb, load_bb, false);

                self.builder.position_at_end(null_bb);
                self.call_rt("talqor_null_obj_error", &[], true);
                let null_end = self.builder.get_insert_block().expect("null end");
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("null done");

                self.builder.position_at_end(load_bb);
                let base_ptr = self.ptr_from_i64(base_val, "mem_base_ptr");
                if let Some(n) = base_deref {
                    self.emit_llvm_assume_deref_align(base_ptr, n);
                }
                let fp = self.gep_i8(base_ptr, offset, "mem_field_ptr");
                let loaded = self.build_tbaa_load(val_ty, fp, field_tbaa, align, "mem_val");
                let load_end = self.builder.get_insert_block().expect("load end");
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("load done");

                self.builder.position_at_end(done_bb);
                let phi = self.builder.build_phi(val_ty, "mem_res").expect("mem phi");
                let zero_val: BasicValueEnum<'ctx> = if is_f64 {
                    self.ctx.f64_type().const_float(0.0).as_basic_value_enum()
                } else {
                    zero_i64.as_basic_value_enum()
                };
                phi.add_incoming(&[(&zero_val, null_end), (&loaded, load_end)]);
                phi.as_basic_value()
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_checked_mem_store(
        &self,
        val: BasicValueEnum<'ctx>,
        base_val: IntValue<'ctx>,
        offset: i64,
        check_null: i64,
        field_tbaa: MetadataValue<'ctx>,
        base_deref: Option<u64>,
    ) -> BasicValueEnum<'ctx> {
        let align = slot_align(offset);
        let zero_i64 = self.ctx.i64_type().const_zero();
        match check_null {
            0 => {
                let base_ptr = self.ptr_from_i64(base_val, "mem_base_ptr");
                if let Some(n) = base_deref {
                    self.emit_llvm_assume_deref_align(base_ptr, n);
                }
                let fp = self.gep_i8(base_ptr, offset, "mem_field_ptr");
                self.build_tbaa_store(fp, val, field_tbaa, align);
                zero_i64.as_basic_value_enum()
            }
            1 => {
                self.emit_llvm_nonnull_trap_guard(base_val);
                let base_ptr = self.ptr_from_i64(base_val, "mem_base_ptr");
                if let Some(n) = base_deref {
                    self.emit_llvm_assume_deref_align(base_ptr, n);
                }
                let fp = self.gep_i8(base_ptr, offset, "mem_field_ptr");
                self.build_tbaa_store(fp, val, field_tbaa, align);
                zero_i64.as_basic_value_enum()
            }
            _ => {
                let function = self.current_function();
                let is_null = self
                    .builder
                    .build_int_compare(IntPredicate::EQ, base_val, zero_i64, "mem_is_null")
                    .expect("null cmp");
                let null_bb = self.ctx.append_basic_block(function, "mem_null_err");
                let store_bb = self.ctx.append_basic_block(function, "mem_nonnull");
                let done_bb = self.ctx.append_basic_block(function, "mem_done");
                self.build_branch_weighted(is_null, null_bb, store_bb, false);

                self.builder.position_at_end(null_bb);
                self.call_rt("talqor_null_obj_error", &[], true);
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("null done");

                self.builder.position_at_end(store_bb);
                let base_ptr = self.ptr_from_i64(base_val, "mem_base_ptr");
                if let Some(n) = base_deref {
                    self.emit_llvm_assume_deref_align(base_ptr, n);
                }
                let fp = self.gep_i8(base_ptr, offset, "mem_field_ptr");
                self.build_tbaa_store(fp, val, field_tbaa, align);
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("store done");

                self.builder.position_at_end(done_bb);
                zero_i64.as_basic_value_enum()
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_checked_obj_store_ptr(
        &self,
        base_val: IntValue<'ctx>,
        offset: i64,
        tag: i64,
        new_val: IntValue<'ctx>,
        should_retain_new: bool,
        should_release_old: bool,
        needs_null_drop: bool,
        check_null: i64,
        field_tbaa: MetadataValue<'ctx>,
        base_deref: Option<u64>,
        base_is_heap_obj: bool,
        sscc_site: Option<Option<u32>>,
        hazard_probe: Option<(u32, u64)>,
    ) -> BasicValueEnum<'ctx> {
        let i64t = self.ctx.i64_type();
        let zero = i64t.const_zero();
        let align = slot_align(offset);
        let need_old_for_compressed = base_is_heap_obj
            && self.codegen_cfg.cycle_collector.emits_sscc_store_barriers()
            && self.sscc_flags.compress_scc
            && is_cycle_capable_store_tag(tag);

        let emit_store_body = || {
            if should_retain_new {
                self.emit_low_llvm_retain_if_nonnull(tag, new_val);
            }
            let base_ptr = self.ptr_from_i64(base_val, "obj_base_ptr");
            if let Some(n) = base_deref {
                self.emit_llvm_assume_deref_align(base_ptr, n);
            }
            let fp = self.gep_i8(base_ptr, offset, "obj_field_ptr");
            let old_val = (should_release_old || need_old_for_compressed).then(|| {
                self.build_tbaa_load(i64t.into(), fp, field_tbaa, align, "obj_old_ptr")
                    .into_int_value()
            });
            self.build_tbaa_store(fp, new_val, field_tbaa, align);
            // Execute compressed-SCC old-value guard BEFORE the store barrier so a major GC
            // triggered inside `talqor_sscc_record_witness` cannot clear `IN_COMPRESSED_SCC`
            // before we inspect it (ADR 0014 Guardrail C).
            if let Some(old_val) = old_val {
                if need_old_for_compressed {
                    self.emit_low_llvm_compressed_scc_old_guard(
                        runtime::TAG_OBJECT,
                        base_val,
                        tag,
                        old_val,
                        should_release_old,
                    );
                } else if should_release_old {
                    self.emit_low_llvm_release_if_nonnull(tag, old_val);
                }
            }
            if let Some((sid, hflags)) = hazard_probe {
                let tag_v = i64t.const_int(tag as u64, true);
                self.emit_low_llvm_hazard_shadow_probe(
                    runtime::TAG_OBJECT,
                    base_val,
                    tag_v,
                    new_val,
                    sid,
                    hflags,
                );
            }
            if let Some(site_id) = sscc_site {
                self.emit_low_llvm_sscc_store_barrier(
                    runtime::TAG_OBJECT,
                    base_val,
                    site_id,
                    true,
                );
            }
        };

        match check_null {
            0 => {
                emit_store_body();
                zero.as_basic_value_enum()
            }
            1 => {
                self.emit_llvm_nonnull_trap_guard(base_val);
                emit_store_body();
                zero.as_basic_value_enum()
            }
            _ => {
                let function = self.current_function();
                let is_null = self
                    .builder
                    .build_int_compare(IntPredicate::EQ, base_val, zero, "obj_is_null")
                    .expect("null cmp");
                let null_bb = self.ctx.append_basic_block(function, "obj_null_err");
                let store_bb = self.ctx.append_basic_block(function, "obj_nonnull");
                let done_bb = self.ctx.append_basic_block(function, "obj_done");
                self.build_branch_weighted(is_null, null_bb, store_bb, false);

                self.builder.position_at_end(null_bb);
                if needs_null_drop {
                    self.emit_low_llvm_release_if_nonnull(tag, new_val);
                }
                self.call_rt("talqor_null_obj_error", &[], true);
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("null done");

                self.builder.position_at_end(store_bb);
                emit_store_body();
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("store done");

                self.builder.position_at_end(done_bb);
                zero.as_basic_value_enum()
            }
        }
    }

    fn emit_low_typed_list_elem_ptr_from_data(
        &self,
        data_ptr: PointerValue<'ctx>,
        norm_idx: IntValue<'ctx>,
    ) -> PointerValue<'ctx> {
        let i64t = self.ctx.i64_type();
        let byte_off = self
            .builder
            .build_left_shift(norm_idx, i64t.const_int(3, false), "tlist_byte_off")
            .expect("shl");
        unsafe {
            self.builder
                .build_in_bounds_gep(self.ctx.i8_type(), data_ptr, &[byte_off], "tlist_elem_ptr")
                .expect("gep")
        }
    }

    fn emit_low_list_len_and_cache(&self, list_val: IntValue<'ctx>) -> BasicValueEnum<'ctx> {
        let list_key = list_val.as_value_ref() as usize;
        if self.enable_tlist_hdr_cache.get() {
            if let Some(&cached_len) = self.cached_tlist_lens.borrow().get(&list_key) {
                return cached_len.as_basic_value_enum();
            }
        }
        if !self.enable_tlist_hdr_cache.get() {
            return self.emit_nullable_i64_header_load(
                list_val,
                TALQOR_CONTAINER_LEN_OFFSET as i64,
                "rtfast_len",
            );
        }
        let i64t = self.ctx.i64_type();
        let zero = i64t.const_zero();
        let ptr_ty = self.ctx.ptr_type(AddressSpace::default());
        let null_ptr = ptr_ty.const_null();
        let function = self.current_function();
        let is_null = self
            .builder
            .build_int_compare(IntPredicate::EQ, list_val, zero, "hdr_is_null")
            .expect("eq");
        let start_end = self.builder.get_insert_block().expect("start");
        let load_bb = self.ctx.append_basic_block(function, "hdr_load");
        let done_bb = self.ctx.append_basic_block(function, "hdr_done");
        self.build_branch_weighted(is_null, done_bb, load_bb, false);

        self.builder.position_at_end(load_bb);
        let base_ptr = self.ptr_from_i64(list_val, "hdr_ptr");
        self.emit_llvm_assume_deref_align(base_ptr, TALQOR_LIST_DEREF_BYTES);
        let len_ptr = self.gep_i8(
            base_ptr,
            i64::from(TALQOR_CONTAINER_LEN_OFFSET),
            "hdr_len_ptr",
        );
        let loaded_len = self
            .build_tbaa_load(i64t.into(), len_ptr, self.tbaa.list_hdr, 8, "rtfast_len")
            .into_int_value();
        let need_data = !self.cached_tlist_data_ptrs.borrow().contains_key(&list_key);
        let loaded_data = need_data.then(|| {
            let data_slot = self.gep_i8(
                base_ptr,
                i64::from(TALQOR_LIST_DATA_PTR_OFFSET),
                "hdr_data_slot",
            );
            let data_i64 = self
                .build_tbaa_load(
                    i64t.into(),
                    data_slot,
                    self.tbaa.list_hdr,
                    8,
                    "hdr_data_i64",
                )
                .into_int_value();
            self.ptr_from_i64(data_i64, "hdr_data_ptr")
        });
        let load_end = self.builder.get_insert_block().expect("load end");
        self.builder
            .build_unconditional_branch(done_bb)
            .expect("br");

        self.builder.position_at_end(done_bb);
        let len_phi = self.builder.build_phi(i64t, "hdr_res").expect("phi");
        len_phi.add_incoming(&[(&zero, start_end), (&loaded_len, load_end)]);
        let len_val = len_phi.as_basic_value().into_int_value();
        self.cached_tlist_lens
            .borrow_mut()
            .insert(list_key, len_val);
        if let Some(dp) = loaded_data {
            let data_phi = self
                .builder
                .build_phi(ptr_ty, "hdr_data_res")
                .expect("data phi");
            data_phi.add_incoming(&[(&null_ptr, start_end), (&dp, load_end)]);
            self.cached_tlist_data_ptrs
                .borrow_mut()
                .insert(list_key, data_phi.as_basic_value().into_pointer_value());
        }
        len_val.as_basic_value_enum()
    }

    fn cache_tlist_hdr_mode1(
        &self,
        list_val: IntValue<'ctx>,
        len: IntValue<'ctx>,
        data_ptr: PointerValue<'ctx>,
    ) {
        if !self.enable_tlist_hdr_cache.get() {
            return;
        }
        let list_key = list_val.as_value_ref() as usize;
        self.cached_tlist_lens
            .borrow_mut()
            .entry(list_key)
            .or_insert(len);
        self.cached_tlist_data_ptrs
            .borrow_mut()
            .entry(list_key)
            .or_insert(data_ptr);
    }

    fn cache_tlist_hdr_mode2_at_done(
        &self,
        list_val: IntValue<'ctx>,
        len: IntValue<'ctx>,
        data_ptr: PointerValue<'ctx>,
        start_end: BasicBlock<'ctx>,
        bounds_end: BasicBlock<'ctx>,
        hit_end: BasicBlock<'ctx>,
    ) {
        if !self.enable_tlist_hdr_cache.get() {
            return;
        }
        let list_key = list_val.as_value_ref() as usize;
        let need_len = !self.cached_tlist_lens.borrow().contains_key(&list_key);
        let need_data = !self.cached_tlist_data_ptrs.borrow().contains_key(&list_key);
        if need_len {
            let i64t = self.ctx.i64_type();
            let zero = i64t.const_zero();
            let len_phi = self
                .builder
                .build_phi(i64t, "tlist_cached_len")
                .expect("len phi");
            len_phi.add_incoming(&[(&zero, start_end), (&len, bounds_end), (&len, hit_end)]);
            self.cached_tlist_lens
                .borrow_mut()
                .insert(list_key, len_phi.as_basic_value().into_int_value());
        }
        if need_data {
            let ptr_ty = self.ctx.ptr_type(AddressSpace::default());
            let null_ptr = ptr_ty.const_null();
            let data_phi = self
                .builder
                .build_phi(ptr_ty, "tlist_cached_data")
                .expect("data phi");
            data_phi.add_incoming(&[
                (&null_ptr, start_end),
                (&data_ptr, bounds_end),
                (&data_ptr, hit_end),
            ]);
            self.cached_tlist_data_ptrs
                .borrow_mut()
                .insert(list_key, data_phi.as_basic_value().into_pointer_value());
        }
    }

    fn emit_low_typed_list_elem_ptr(
        &self,
        list_val: IntValue<'ctx>,
        norm_idx: IntValue<'ctx>,
        assume_nonnull_hdr: bool,
    ) -> PointerValue<'ctx> {
        let list_key = list_val.as_value_ref() as usize;
        if self.enable_tlist_hdr_cache.get() {
            if let Some(&cached_data) = self.cached_tlist_data_ptrs.borrow().get(&list_key) {
                return self.emit_low_typed_list_elem_ptr_from_data(cached_data, norm_idx);
            }
        }
        let i64t = self.ctx.i64_type();
        let list_ptr = self.ptr_from_i64(list_val, "tlist_ptr");
        if assume_nonnull_hdr {
            self.emit_llvm_assume_deref_align(list_ptr, TALQOR_LIST_DEREF_BYTES);
        }
        let data_slot_ptr = self.gep_i8(
            list_ptr,
            i64::from(TALQOR_LIST_DATA_PTR_OFFSET),
            "tlist_data_slot",
        );
        let data_i64 = self
            .build_tbaa_load(
                i64t.into(),
                data_slot_ptr,
                self.tbaa.list_hdr,
                8,
                "tlist_data_i64",
            )
            .into_int_value();
        let data_ptr = self.ptr_from_i64(data_i64, "tlist_data_ptr");
        if self.enable_tlist_hdr_cache.get() {
            self.cached_tlist_data_ptrs
                .borrow_mut()
                .insert(list_key, data_ptr);
        }
        self.emit_low_typed_list_elem_ptr_from_data(data_ptr, norm_idx)
    }

    fn emit_low_typed_list_bounds_check(
        &self,
        list_val: IntValue<'ctx>,
        idx_val: IntValue<'ctx>,
    ) -> (
        IntValue<'ctx>,
        IntValue<'ctx>,
        IntValue<'ctx>,
        PointerValue<'ctx>,
    ) {
        let i64t = self.ctx.i64_type();
        let zero = i64t.const_zero();
        let list_key = list_val.as_value_ref() as usize;
        let cached_len = if self.enable_tlist_hdr_cache.get() {
            self.cached_tlist_lens.borrow().get(&list_key).copied()
        } else {
            None
        };
        let cached_data = if self.enable_tlist_hdr_cache.get() {
            self.cached_tlist_data_ptrs.borrow().get(&list_key).copied()
        } else {
            None
        };
        let hdr_ptr = (cached_len.is_none() || cached_data.is_none()).then(|| {
            let p = self.ptr_from_i64(list_val, "tlist_hdr_ptr");
            self.emit_llvm_assume_deref_align(p, TALQOR_LIST_DEREF_BYTES);
            p
        });
        let len = match cached_len {
            Some(l) => l,
            None => {
                let len_ptr = self.gep_i8(
                    hdr_ptr.expect("hdr_ptr"),
                    i64::from(TALQOR_CONTAINER_LEN_OFFSET),
                    "tlist_len_ptr",
                );
                self.build_tbaa_load(i64t.into(), len_ptr, self.tbaa.list_hdr, 8, "tlist_len")
                    .into_int_value()
            }
        };
        let is_neg = self
            .builder
            .build_int_compare(IntPredicate::SLT, idx_val, zero, "tlist_idx_neg")
            .expect("slt");
        let idx_plus_len = self
            .builder
            .build_int_add(idx_val, len, "tlist_idx_add_len")
            .expect("add");
        let norm = self
            .builder
            .build_select(is_neg, idx_plus_len, idx_val, "tlist_idx_norm")
            .expect("sel")
            .into_int_value();
        let ok = self
            .builder
            .build_int_compare(IntPredicate::ULT, norm, len, "tlist_in_bounds")
            .expect("ult");
        // Hoist `data_ptr` load into the post-null-check bounds block (header is already
        // `dereferenceable(56)`) so LLVM CSEs repeated `data_ptr` loads across adjacent accesses.
        let data_ptr = match cached_data {
            Some(dp) => dp,
            None => {
                let data_slot_ptr = self.gep_i8(
                    hdr_ptr.expect("hdr_ptr"),
                    i64::from(TALQOR_LIST_DATA_PTR_OFFSET),
                    "tlist_data_slot",
                );
                let data_i64 = self
                    .build_tbaa_load(
                        i64t.into(),
                        data_slot_ptr,
                        self.tbaa.list_hdr,
                        8,
                        "tlist_data_i64",
                    )
                    .into_int_value();
                self.ptr_from_i64(data_i64, "tlist_data_ptr")
            }
        };
        (norm, ok, len, data_ptr)
    }

    fn emit_low_container_bounds_check(
        &self,
        hdr_val: IntValue<'ctx>,
        idx_val: IntValue<'ctx>,
        deref_bytes: u64,
    ) -> (PointerValue<'ctx>, IntValue<'ctx>, IntValue<'ctx>) {
        let i64t = self.ctx.i64_type();
        let zero = i64t.const_zero();
        let hdr_ptr = self.ptr_from_i64(hdr_val, "tlist_hdr_ptr");
        self.emit_llvm_assume_deref_align(hdr_ptr, deref_bytes);
        let len_ptr = self.gep_i8(
            hdr_ptr,
            i64::from(TALQOR_CONTAINER_LEN_OFFSET),
            "tlist_len_ptr",
        );
        let len = self
            .build_tbaa_load(i64t.into(), len_ptr, self.tbaa.list_hdr, 8, "tlist_len")
            .into_int_value();
        let is_neg = self
            .builder
            .build_int_compare(IntPredicate::SLT, idx_val, zero, "tlist_idx_neg")
            .expect("slt");
        let idx_plus_len = self
            .builder
            .build_int_add(idx_val, len, "tlist_idx_add_len")
            .expect("add");
        let norm = self
            .builder
            .build_select(is_neg, idx_plus_len, idx_val, "tlist_idx_norm")
            .expect("sel")
            .into_int_value();
        let ok = self
            .builder
            .build_int_compare(IntPredicate::ULT, norm, len, "tlist_in_bounds")
            .expect("ult");
        (hdr_ptr, norm, ok)
    }

    fn emit_low_typed_list_load(
        &self,
        elem_ty: BasicTypeEnum<'ctx>,
        is_f64: bool,
        retain_tag: Option<i64>,
        list_val: IntValue<'ctx>,
        idx_val: IntValue<'ctx>,
        check_mode: i64,
    ) -> BasicValueEnum<'ctx> {
        let data_tbaa = if is_f64 {
            self.tbaa.list_data_f64
        } else {
            self.tbaa.list_data_word
        };
        let zero_val: BasicValueEnum<'ctx> = if is_f64 {
            self.ctx.f64_type().const_float(0.0).as_basic_value_enum()
        } else {
            self.ctx.i64_type().const_zero().as_basic_value_enum()
        };
        let ptr_ty = self.ctx.ptr_type(AddressSpace::default());
        let null_ptr = ptr_ty.const_null();
        let slot_key = (
            list_val.as_value_ref() as usize,
            idx_val.as_value_ref() as usize,
            8u8,
        );
        match check_mode {
            0 => {
                let elem_ptr = self.emit_low_typed_list_elem_ptr(list_val, idx_val, true);
                self.checked_tlist_slots
                    .borrow_mut()
                    .insert(slot_key, elem_ptr);
                let loaded = self.build_tbaa_load(elem_ty, elem_ptr, data_tbaa, 8, "tlist_val");
                if let Some(tag) = retain_tag {
                    self.emit_low_llvm_retain_if_nonnull(tag, loaded.into_int_value());
                }
                loaded
            }
            1 => {
                if let Some(&cached_elem) = self.checked_tlist_slots.borrow().get(&slot_key) {
                    let function = self.current_function();
                    let ok = self
                        .builder
                        .build_is_not_null(cached_elem, "tlist_cached_ok")
                        .expect("is_not_null");
                    let start_end = self.builder.get_insert_block().expect("start");
                    let hit_bb = self.ctx.append_basic_block(function, "tlist_load_hit");
                    let done_bb = self.ctx.append_basic_block(function, "tlist_load_done");
                    self.build_branch_weighted(ok, hit_bb, done_bb, true);

                    self.builder.position_at_end(hit_bb);
                    let loaded = self.build_tbaa_load(elem_ty, cached_elem, data_tbaa, 8, "tlist_val");
                    if let Some(tag) = retain_tag {
                        self.emit_low_llvm_retain_if_nonnull(tag, loaded.into_int_value());
                    }
                    let hit_end = self.builder.get_insert_block().expect("hit end");
                    self.builder
                        .build_unconditional_branch(done_bb)
                        .expect("done");

                    self.builder.position_at_end(done_bb);
                    let phi = self
                        .builder
                        .build_phi(elem_ty, "tlist_load_res")
                        .expect("phi");
                    phi.add_incoming(&[(&zero_val, start_end), (&loaded, hit_end)]);
                    return phi.as_basic_value();
                }
                let function = self.current_function();
                let (norm, ok, len, data_ptr) =
                    self.emit_low_typed_list_bounds_check(list_val, idx_val);
                self.cache_tlist_hdr_mode1(list_val, len, data_ptr);
                let start_end = self.builder.get_insert_block().expect("start");
                let hit_bb = self.ctx.append_basic_block(function, "tlist_load_hit");
                let done_bb = self.ctx.append_basic_block(function, "tlist_load_done");
                self.build_branch_weighted(ok, hit_bb, done_bb, true);

                self.builder.position_at_end(hit_bb);
                let elem_ptr = self.emit_low_typed_list_elem_ptr_from_data(data_ptr, norm);
                let loaded = self.build_tbaa_load(elem_ty, elem_ptr, data_tbaa, 8, "tlist_val");
                if let Some(tag) = retain_tag {
                    self.emit_low_llvm_retain_if_nonnull(tag, loaded.into_int_value());
                }
                let hit_end = self.builder.get_insert_block().expect("hit end");
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("done");

                self.builder.position_at_end(done_bb);
                let phi = self
                    .builder
                    .build_phi(elem_ty, "tlist_load_res")
                    .expect("phi");
                phi.add_incoming(&[(&zero_val, start_end), (&loaded, hit_end)]);
                let elem_phi = self
                    .builder
                    .build_phi(ptr_ty, "tlist_cached_elem")
                    .expect("elem phi");
                elem_phi.add_incoming(&[(&null_ptr, start_end), (&elem_ptr, hit_end)]);
                self.checked_tlist_slots
                    .borrow_mut()
                    .insert(slot_key, elem_phi.as_basic_value().into_pointer_value());
                phi.as_basic_value()
            }
            _ => {
                if let Some(&cached_elem) = self.checked_tlist_slots.borrow().get(&slot_key) {
                    let function = self.current_function();
                    let ok = self
                        .builder
                        .build_is_not_null(cached_elem, "tlist_cached_ok")
                        .expect("is_not_null");
                    let start_end = self.builder.get_insert_block().expect("start");
                    let hit_bb = self.ctx.append_basic_block(function, "tlist_load_hit");
                    let done_bb = self.ctx.append_basic_block(function, "tlist_load_done");
                    self.build_branch_weighted(ok, hit_bb, done_bb, true);

                    self.builder.position_at_end(hit_bb);
                    let loaded = self.build_tbaa_load(elem_ty, cached_elem, data_tbaa, 8, "tlist_val");
                    if let Some(tag) = retain_tag {
                        self.emit_low_llvm_retain_if_nonnull(tag, loaded.into_int_value());
                    }
                    let hit_end = self.builder.get_insert_block().expect("hit end");
                    self.builder
                        .build_unconditional_branch(done_bb)
                        .expect("done");

                    self.builder.position_at_end(done_bb);
                    let phi = self
                        .builder
                        .build_phi(elem_ty, "tlist_load_res")
                        .expect("phi");
                    phi.add_incoming(&[(&zero_val, start_end), (&loaded, hit_end)]);
                    return phi.as_basic_value();
                }
                let function = self.current_function();
                let zero_i64 = self.ctx.i64_type().const_zero();
                let is_null = self
                    .builder
                    .build_int_compare(IntPredicate::EQ, list_val, zero_i64, "tlist_is_null")
                    .expect("eq");
                let start_end = self.builder.get_insert_block().expect("start");
                let bounds_bb = self.ctx.append_basic_block(function, "tlist_load_bounds");
                let hit_bb = self.ctx.append_basic_block(function, "tlist_load_hit");
                let done_bb = self.ctx.append_basic_block(function, "tlist_load_done");
                self.build_branch_weighted(is_null, done_bb, bounds_bb, false);

                self.builder.position_at_end(bounds_bb);
                let (norm, ok, len, data_ptr) =
                    self.emit_low_typed_list_bounds_check(list_val, idx_val);
                let bounds_end = self.builder.get_insert_block().expect("bounds end");
                self.build_branch_weighted(ok, hit_bb, done_bb, true);

                self.builder.position_at_end(hit_bb);
                let elem_ptr = self.emit_low_typed_list_elem_ptr_from_data(data_ptr, norm);
                let loaded = self.build_tbaa_load(elem_ty, elem_ptr, data_tbaa, 8, "tlist_val");
                if let Some(tag) = retain_tag {
                    self.emit_low_llvm_retain_if_nonnull(tag, loaded.into_int_value());
                }
                let hit_end = self.builder.get_insert_block().expect("hit end");
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("done");

                self.builder.position_at_end(done_bb);
                let phi = self
                    .builder
                    .build_phi(elem_ty, "tlist_load_res")
                    .expect("phi");
                phi.add_incoming(&[
                    (&zero_val, start_end),
                    (&zero_val, bounds_end),
                    (&loaded, hit_end),
                ]);
                let elem_phi = self
                    .builder
                    .build_phi(ptr_ty, "tlist_cached_elem")
                    .expect("elem phi");
                elem_phi.add_incoming(&[
                    (&null_ptr, start_end),
                    (&null_ptr, bounds_end),
                    (&elem_ptr, hit_end),
                ]);
                self.cache_tlist_hdr_mode2_at_done(
                    list_val, len, data_ptr, start_end, bounds_end, hit_end,
                );
                self.checked_tlist_slots
                    .borrow_mut()
                    .insert(slot_key, elem_phi.as_basic_value().into_pointer_value());
                phi.as_basic_value()
            }
        }
    }

    fn emit_low_typed_list_scalar_store(
        &self,
        list_val: IntValue<'ctx>,
        idx_val: IntValue<'ctx>,
        val: BasicValueEnum<'ctx>,
        is_f64: bool,
        check_mode: i64,
    ) -> BasicValueEnum<'ctx> {
        let data_tbaa = if is_f64 {
            self.tbaa.list_data_f64
        } else {
            self.tbaa.list_data_word
        };
        let zero_i64 = self.ctx.i64_type().const_zero();
        let ptr_ty = self.ctx.ptr_type(AddressSpace::default());
        let null_ptr = ptr_ty.const_null();
        let slot_key = (
            list_val.as_value_ref() as usize,
            idx_val.as_value_ref() as usize,
            8u8,
        );
        match check_mode {
            0 => {
                let elem_ptr = self.emit_low_typed_list_elem_ptr(list_val, idx_val, true);
                self.checked_tlist_slots
                    .borrow_mut()
                    .insert(slot_key, elem_ptr);
                self.build_tbaa_store(elem_ptr, val, data_tbaa, 8);
                zero_i64.as_basic_value_enum()
            }
            1 => {
                if let Some(&cached_elem) = self.checked_tlist_slots.borrow().get(&slot_key) {
                    let function = self.current_function();
                    let ok = self
                        .builder
                        .build_is_not_null(cached_elem, "tlist_cached_ok")
                        .expect("is_not_null");
                    let hit_bb = self.ctx.append_basic_block(function, "tlist_store_hit");
                    let done_bb = self.ctx.append_basic_block(function, "tlist_store_done");
                    self.build_branch_weighted(ok, hit_bb, done_bb, true);
                    self.builder.position_at_end(hit_bb);
                    self.build_tbaa_store(cached_elem, val, data_tbaa, 8);
                    self.builder
                        .build_unconditional_branch(done_bb)
                        .expect("done");
                    self.builder.position_at_end(done_bb);
                    return zero_i64.as_basic_value_enum();
                }
                let function = self.current_function();
                let (norm, ok, len, data_ptr) =
                    self.emit_low_typed_list_bounds_check(list_val, idx_val);
                self.cache_tlist_hdr_mode1(list_val, len, data_ptr);
                let start_end = self.builder.get_insert_block().expect("start");
                let hit_bb = self.ctx.append_basic_block(function, "tlist_store_hit");
                let done_bb = self.ctx.append_basic_block(function, "tlist_store_done");
                self.build_branch_weighted(ok, hit_bb, done_bb, true);
                self.builder.position_at_end(hit_bb);
                let elem_ptr = self.emit_low_typed_list_elem_ptr_from_data(data_ptr, norm);
                self.build_tbaa_store(elem_ptr, val, data_tbaa, 8);
                let hit_end = self.builder.get_insert_block().expect("hit end");
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("done");
                self.builder.position_at_end(done_bb);
                let elem_phi = self
                    .builder
                    .build_phi(ptr_ty, "tlist_cached_elem")
                    .expect("elem phi");
                elem_phi.add_incoming(&[(&null_ptr, start_end), (&elem_ptr, hit_end)]);
                self.checked_tlist_slots
                    .borrow_mut()
                    .insert(slot_key, elem_phi.as_basic_value().into_pointer_value());
                zero_i64.as_basic_value_enum()
            }
            _ => {
                if let Some(&cached_elem) = self.checked_tlist_slots.borrow().get(&slot_key) {
                    let function = self.current_function();
                    let ok = self
                        .builder
                        .build_is_not_null(cached_elem, "tlist_cached_ok")
                        .expect("is_not_null");
                    let hit_bb = self.ctx.append_basic_block(function, "tlist_store_hit");
                    let done_bb = self.ctx.append_basic_block(function, "tlist_store_done");
                    self.build_branch_weighted(ok, hit_bb, done_bb, true);
                    self.builder.position_at_end(hit_bb);
                    self.build_tbaa_store(cached_elem, val, data_tbaa, 8);
                    self.builder
                        .build_unconditional_branch(done_bb)
                        .expect("done");
                    self.builder.position_at_end(done_bb);
                    return zero_i64.as_basic_value_enum();
                }
                let function = self.current_function();
                let is_null = self
                    .builder
                    .build_int_compare(IntPredicate::EQ, list_val, zero_i64, "tlist_is_null")
                    .expect("eq");
                let start_end = self.builder.get_insert_block().expect("start");
                let bounds_bb = self.ctx.append_basic_block(function, "tlist_store_bounds");
                let hit_bb = self.ctx.append_basic_block(function, "tlist_store_hit");
                let done_bb = self.ctx.append_basic_block(function, "tlist_store_done");
                self.build_branch_weighted(is_null, done_bb, bounds_bb, false);
                self.builder.position_at_end(bounds_bb);
                let (norm, ok, len, data_ptr) =
                    self.emit_low_typed_list_bounds_check(list_val, idx_val);
                let bounds_end = self.builder.get_insert_block().expect("bounds end");
                self.build_branch_weighted(ok, hit_bb, done_bb, true);
                self.builder.position_at_end(hit_bb);
                let elem_ptr = self.emit_low_typed_list_elem_ptr_from_data(data_ptr, norm);
                self.build_tbaa_store(elem_ptr, val, data_tbaa, 8);
                let hit_end = self.builder.get_insert_block().expect("hit end");
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("done");
                self.builder.position_at_end(done_bb);
                let elem_phi = self
                    .builder
                    .build_phi(ptr_ty, "tlist_cached_elem")
                    .expect("elem phi");
                elem_phi.add_incoming(&[
                    (&null_ptr, start_end),
                    (&null_ptr, bounds_end),
                    (&elem_ptr, hit_end),
                ]);
                self.cache_tlist_hdr_mode2_at_done(
                    list_val, len, data_ptr, start_end, bounds_end, hit_end,
                );
                self.checked_tlist_slots
                    .borrow_mut()
                    .insert(slot_key, elem_phi.as_basic_value().into_pointer_value());
                zero_i64.as_basic_value_enum()
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_low_typed_list_store_ptr(
        &self,
        list_val: IntValue<'ctx>,
        idx_val: IntValue<'ctx>,
        tag: i64,
        new_val: IntValue<'ctx>,
        is_const_zero: bool,
        store_flags: i64,
        check_mode: i64,
        sscc_site: Option<Option<u32>>,
        hazard_probe: Option<(u32, u64)>,
    ) -> BasicValueEnum<'ctx> {
        let i64t = self.ctx.i64_type();
        let zero_i64 = i64t.const_zero();
        let ptr_ty = self.ctx.ptr_type(AddressSpace::default());
        let null_ptr = ptr_ty.const_null();
        let slot_key = (
            list_val.as_value_ref() as usize,
            idx_val.as_value_ref() as usize,
            8u8,
        );
        let retain_bit = (store_flags & runtime::ARC_STORE_FLAG_RETAIN_NEW) != 0;
        let should_retain_new = retain_bit && !is_const_zero;
        let should_release_old = (store_flags & runtime::ARC_STORE_FLAG_SKIP_RELEASE_OLD) == 0;
        let needs_oob_drop = !retain_bit && !is_const_zero;
        let need_old_for_compressed =
            self.codegen_cfg.cycle_collector.emits_sscc_store_barriers()
                && self.sscc_flags.compress_scc
                && is_cycle_capable_store_tag(tag);

        let emit_hit_with_elem = |elem_ptr: PointerValue<'ctx>| {
            if should_retain_new {
                self.emit_low_llvm_retain_if_nonnull(tag, new_val);
            }
            let old_val = (should_release_old || need_old_for_compressed).then(|| {
                self.build_tbaa_load(
                    i64t.into(),
                    elem_ptr,
                    self.tbaa.list_data_word,
                    8,
                    "tlist_old_ptr",
                )
                .into_int_value()
            });
            self.build_tbaa_store(elem_ptr, new_val, self.tbaa.list_data_word, 8);
            // Execute compressed-SCC old-value guard BEFORE the store barrier (ADR 0014 Guardrail C).
            if let Some(old_val) = old_val {
                if need_old_for_compressed {
                    self.emit_low_llvm_compressed_scc_old_guard(
                        runtime::TAG_LIST,
                        list_val,
                        tag,
                        old_val,
                        should_release_old,
                    );
                } else if should_release_old {
                    self.emit_low_llvm_release_if_nonnull(tag, old_val);
                }
            }
            if let Some((sid, hflags)) = hazard_probe {
                let tag_v = i64t.const_int(tag as u64, true);
                self.emit_low_llvm_hazard_shadow_probe(
                    runtime::TAG_LIST,
                    list_val,
                    tag_v,
                    new_val,
                    sid,
                    hflags,
                );
            }
            if let Some(site_id) = sscc_site {
                self.emit_low_llvm_sscc_store_barrier(
                    runtime::TAG_LIST,
                    list_val,
                    site_id,
                    true,
                );
            }
        };

        match check_mode {
            0 => {
                let elem_ptr = self.emit_low_typed_list_elem_ptr(list_val, idx_val, true);
                self.checked_tlist_slots
                    .borrow_mut()
                    .insert(slot_key, elem_ptr);
                emit_hit_with_elem(elem_ptr);
                zero_i64.as_basic_value_enum()
            }
            1 => {
                if let Some(&cached_elem) = self.checked_tlist_slots.borrow().get(&slot_key) {
                    let function = self.current_function();
                    let ok = self
                        .builder
                        .build_is_not_null(cached_elem, "tlist_cached_ok")
                        .expect("is_not_null");
                    let hit_bb = self.ctx.append_basic_block(function, "tlist_store_hit");
                    let oob_drop_opt = needs_oob_drop
                        .then(|| self.ctx.append_basic_block(function, "tlist_oob_drop"));
                    let done_bb = self.ctx.append_basic_block(function, "tlist_store_done");
                    let miss_bb = oob_drop_opt.unwrap_or(done_bb);
                    self.build_branch_weighted(ok, hit_bb, miss_bb, true);

                    self.builder.position_at_end(hit_bb);
                    emit_hit_with_elem(cached_elem);
                    self.builder
                        .build_unconditional_branch(done_bb)
                        .expect("done");

                    if let Some(oob_bb) = oob_drop_opt {
                        self.builder.position_at_end(oob_bb);
                        self.emit_low_llvm_release_if_nonnull(tag, new_val);
                        self.builder
                            .build_unconditional_branch(done_bb)
                            .expect("oob done");
                    }

                    self.builder.position_at_end(done_bb);
                    return zero_i64.as_basic_value_enum();
                }
                let function = self.current_function();
                let (norm, ok, len, data_ptr) =
                    self.emit_low_typed_list_bounds_check(list_val, idx_val);
                self.cache_tlist_hdr_mode1(list_val, len, data_ptr);
                let start_end = self.builder.get_insert_block().expect("start");
                let hit_bb = self.ctx.append_basic_block(function, "tlist_store_hit");
                let oob_drop_opt = needs_oob_drop
                    .then(|| self.ctx.append_basic_block(function, "tlist_oob_drop"));
                let done_bb = self.ctx.append_basic_block(function, "tlist_store_done");
                let miss_bb = oob_drop_opt.unwrap_or(done_bb);
                self.build_branch_weighted(ok, hit_bb, miss_bb, true);

                self.builder.position_at_end(hit_bb);
                let elem_ptr = self.emit_low_typed_list_elem_ptr_from_data(data_ptr, norm);
                emit_hit_with_elem(elem_ptr);
                let hit_end = self.builder.get_insert_block().expect("hit end");
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("done");

                let oob_end_opt = oob_drop_opt.map(|oob_bb| {
                    self.builder.position_at_end(oob_bb);
                    self.emit_low_llvm_release_if_nonnull(tag, new_val);
                    let end = self.builder.get_insert_block().expect("oob end");
                    self.builder
                        .build_unconditional_branch(done_bb)
                        .expect("oob done");
                    end
                });

                self.builder.position_at_end(done_bb);
                let elem_phi = self
                    .builder
                    .build_phi(ptr_ty, "tlist_cached_elem")
                    .expect("elem phi");
                if let Some(oob_end) = oob_end_opt {
                    elem_phi.add_incoming(&[(&null_ptr, oob_end), (&elem_ptr, hit_end)]);
                } else {
                    elem_phi.add_incoming(&[(&null_ptr, start_end), (&elem_ptr, hit_end)]);
                }
                self.checked_tlist_slots
                    .borrow_mut()
                    .insert(slot_key, elem_phi.as_basic_value().into_pointer_value());
                zero_i64.as_basic_value_enum()
            }
            _ => {
                if let Some(&cached_elem) = self.checked_tlist_slots.borrow().get(&slot_key) {
                    let function = self.current_function();
                    let ok = self
                        .builder
                        .build_is_not_null(cached_elem, "tlist_cached_ok")
                        .expect("is_not_null");
                    let hit_bb = self.ctx.append_basic_block(function, "tlist_store_hit");
                    let oob_drop_opt = needs_oob_drop
                        .then(|| self.ctx.append_basic_block(function, "tlist_oob_drop"));
                    let done_bb = self.ctx.append_basic_block(function, "tlist_store_done");
                    let miss_bb = oob_drop_opt.unwrap_or(done_bb);
                    self.build_branch_weighted(ok, hit_bb, miss_bb, true);

                    self.builder.position_at_end(hit_bb);
                    emit_hit_with_elem(cached_elem);
                    self.builder
                        .build_unconditional_branch(done_bb)
                        .expect("done");

                    if let Some(oob_bb) = oob_drop_opt {
                        self.builder.position_at_end(oob_bb);
                        self.emit_low_llvm_release_if_nonnull(tag, new_val);
                        self.builder
                            .build_unconditional_branch(done_bb)
                            .expect("oob done");
                    }

                    self.builder.position_at_end(done_bb);
                    return zero_i64.as_basic_value_enum();
                }
                let function = self.current_function();
                let is_null = self
                    .builder
                    .build_int_compare(IntPredicate::EQ, list_val, zero_i64, "tlist_is_null")
                    .expect("eq");
                let start_end = self.builder.get_insert_block().expect("start");
                let bounds_bb = self.ctx.append_basic_block(function, "tlist_store_bounds");
                let hit_bb = self.ctx.append_basic_block(function, "tlist_store_hit");
                let oob_drop_opt = needs_oob_drop
                    .then(|| self.ctx.append_basic_block(function, "tlist_oob_drop"));
                let done_bb = self.ctx.append_basic_block(function, "tlist_store_done");
                let miss_bb = oob_drop_opt.unwrap_or(done_bb);
                self.build_branch_weighted(is_null, miss_bb, bounds_bb, false);

                self.builder.position_at_end(bounds_bb);
                let (norm, ok, len, data_ptr) =
                    self.emit_low_typed_list_bounds_check(list_val, idx_val);
                let bounds_end = self.builder.get_insert_block().expect("bounds end");
                self.build_branch_weighted(ok, hit_bb, miss_bb, true);

                self.builder.position_at_end(hit_bb);
                let elem_ptr = self.emit_low_typed_list_elem_ptr_from_data(data_ptr, norm);
                emit_hit_with_elem(elem_ptr);
                let hit_end = self.builder.get_insert_block().expect("hit end");
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("done");

                let oob_end_opt = oob_drop_opt.map(|oob_bb| {
                    self.builder.position_at_end(oob_bb);
                    self.emit_low_llvm_release_if_nonnull(tag, new_val);
                    let end = self.builder.get_insert_block().expect("oob end");
                    self.builder
                        .build_unconditional_branch(done_bb)
                        .expect("oob done");
                    end
                });

                self.builder.position_at_end(done_bb);
                let elem_phi = self
                    .builder
                    .build_phi(ptr_ty, "tlist_cached_elem")
                    .expect("elem phi");
                if let Some(oob_end) = oob_end_opt {
                    elem_phi.add_incoming(&[(&null_ptr, oob_end), (&elem_ptr, hit_end)]);
                } else {
                    elem_phi.add_incoming(&[
                        (&null_ptr, start_end),
                        (&null_ptr, bounds_end),
                        (&elem_ptr, hit_end),
                    ]);
                    self.cache_tlist_hdr_mode2_at_done(
                        list_val, len, data_ptr, start_end, bounds_end, hit_end,
                    );
                }
                self.checked_tlist_slots
                    .borrow_mut()
                    .insert(slot_key, elem_phi.as_basic_value().into_pointer_value());
                zero_i64.as_basic_value_enum()
            }
        }
    }

    fn emit_low_packed_bool_list_elem_ptr_from_data(
        &self,
        data_ptr: PointerValue<'ctx>,
        norm_idx: IntValue<'ctx>,
    ) -> PointerValue<'ctx> {
        unsafe {
            self.builder
                .build_in_bounds_gep(self.ctx.i8_type(), data_ptr, &[norm_idx], "tlist_belem_ptr")
                .expect("gep")
        }
    }

    fn emit_low_packed_bool_list_elem_ptr(
        &self,
        list_val: IntValue<'ctx>,
        norm_idx: IntValue<'ctx>,
    ) -> PointerValue<'ctx> {
        let list_key = list_val.as_value_ref() as usize;
        if self.enable_tlist_hdr_cache.get() {
            if let Some(&cached_data) = self.cached_tlist_data_ptrs.borrow().get(&list_key) {
                return self.emit_low_packed_bool_list_elem_ptr_from_data(cached_data, norm_idx);
            }
        }
        let i64t = self.ctx.i64_type();
        let list_ptr = self.ptr_from_i64(list_val, "tlist_ptr");
        self.emit_llvm_assume_deref_align(list_ptr, TALQOR_LIST_DEREF_BYTES);
        let data_slot_ptr = self.gep_i8(
            list_ptr,
            i64::from(TALQOR_LIST_DATA_PTR_OFFSET),
            "tlist_data_slot",
        );
        let data_i64 = self
            .build_tbaa_load(
                i64t.into(),
                data_slot_ptr,
                self.tbaa.list_hdr,
                8,
                "tlist_data_i64",
            )
            .into_int_value();
        let data_ptr = self.ptr_from_i64(data_i64, "tlist_data_ptr");
        if self.enable_tlist_hdr_cache.get() {
            self.cached_tlist_data_ptrs
                .borrow_mut()
                .insert(list_key, data_ptr);
        }
        self.emit_low_packed_bool_list_elem_ptr_from_data(data_ptr, norm_idx)
    }

    fn emit_low_packed_bool_list_load(
        &self,
        list_val: IntValue<'ctx>,
        idx_val: IntValue<'ctx>,
        check_mode: i64,
    ) -> BasicValueEnum<'ctx> {
        let i64t = self.ctx.i64_type();
        let i8t = self.ctx.i8_type();
        let zero_val = i64t.const_zero().as_basic_value_enum();
        let ptr_ty = self.ctx.ptr_type(AddressSpace::default());
        let null_ptr = ptr_ty.const_null();
        let slot_key = (
            list_val.as_value_ref() as usize,
            idx_val.as_value_ref() as usize,
            1u8,
        );
        let load_byte_as_i64 = |elem_ptr: PointerValue<'ctx>| -> BasicValueEnum<'ctx> {
            let b = self
                .build_tbaa_load(
                    i8t.into(),
                    elem_ptr,
                    self.tbaa.list_data_word,
                    1,
                    "tlist_bval",
                )
                .into_int_value();
            self.builder
                .build_int_z_extend(b, i64t, "tlist_bool_i64")
                .expect("zext")
                .as_basic_value_enum()
        };
        match check_mode {
            0 => {
                let elem_ptr = self.emit_low_packed_bool_list_elem_ptr(list_val, idx_val);
                self.checked_tlist_slots
                    .borrow_mut()
                    .insert(slot_key, elem_ptr);
                load_byte_as_i64(elem_ptr)
            }
            1 => {
                if let Some(&cached_elem) = self.checked_tlist_slots.borrow().get(&slot_key) {
                    let function = self.current_function();
                    let ok = self
                        .builder
                        .build_is_not_null(cached_elem, "tlist_cached_ok")
                        .expect("is_not_null");
                    let start_end = self.builder.get_insert_block().expect("start");
                    let hit_bb = self.ctx.append_basic_block(function, "tlist_bload_hit");
                    let done_bb = self.ctx.append_basic_block(function, "tlist_bload_done");
                    self.build_branch_weighted(ok, hit_bb, done_bb, true);

                    self.builder.position_at_end(hit_bb);
                    let loaded = load_byte_as_i64(cached_elem);
                    let hit_end = self.builder.get_insert_block().expect("hit end");
                    self.builder
                        .build_unconditional_branch(done_bb)
                        .expect("done");

                    self.builder.position_at_end(done_bb);
                    let phi = self
                        .builder
                        .build_phi(i64t, "tlist_bload_res")
                        .expect("phi");
                    phi.add_incoming(&[(&zero_val, start_end), (&loaded, hit_end)]);
                    return phi.as_basic_value();
                }
                let function = self.current_function();
                let (norm, ok, len, data_ptr) =
                    self.emit_low_typed_list_bounds_check(list_val, idx_val);
                self.cache_tlist_hdr_mode1(list_val, len, data_ptr);
                let start_end = self.builder.get_insert_block().expect("start");
                let hit_bb = self.ctx.append_basic_block(function, "tlist_bload_hit");
                let done_bb = self.ctx.append_basic_block(function, "tlist_bload_done");
                self.build_branch_weighted(ok, hit_bb, done_bb, true);

                self.builder.position_at_end(hit_bb);
                let elem_ptr = self.emit_low_packed_bool_list_elem_ptr_from_data(data_ptr, norm);
                let loaded = load_byte_as_i64(elem_ptr);
                let hit_end = self.builder.get_insert_block().expect("hit end");
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("done");

                self.builder.position_at_end(done_bb);
                let phi = self
                    .builder
                    .build_phi(i64t, "tlist_bload_res")
                    .expect("phi");
                phi.add_incoming(&[(&zero_val, start_end), (&loaded, hit_end)]);
                let elem_phi = self
                    .builder
                    .build_phi(ptr_ty, "tlist_cached_belem")
                    .expect("elem phi");
                elem_phi.add_incoming(&[(&null_ptr, start_end), (&elem_ptr, hit_end)]);
                self.checked_tlist_slots
                    .borrow_mut()
                    .insert(slot_key, elem_phi.as_basic_value().into_pointer_value());
                phi.as_basic_value()
            }
            _ => {
                if let Some(&cached_elem) = self.checked_tlist_slots.borrow().get(&slot_key) {
                    let function = self.current_function();
                    let ok = self
                        .builder
                        .build_is_not_null(cached_elem, "tlist_cached_ok")
                        .expect("is_not_null");
                    let start_end = self.builder.get_insert_block().expect("start");
                    let hit_bb = self.ctx.append_basic_block(function, "tlist_bload_hit");
                    let done_bb = self.ctx.append_basic_block(function, "tlist_bload_done");
                    self.build_branch_weighted(ok, hit_bb, done_bb, true);

                    self.builder.position_at_end(hit_bb);
                    let loaded = load_byte_as_i64(cached_elem);
                    let hit_end = self.builder.get_insert_block().expect("hit end");
                    self.builder
                        .build_unconditional_branch(done_bb)
                        .expect("done");

                    self.builder.position_at_end(done_bb);
                    let phi = self
                        .builder
                        .build_phi(i64t, "tlist_bload_res")
                        .expect("phi");
                    phi.add_incoming(&[(&zero_val, start_end), (&loaded, hit_end)]);
                    return phi.as_basic_value();
                }
                let function = self.current_function();
                let zero_i64 = i64t.const_zero();
                let is_null = self
                    .builder
                    .build_int_compare(IntPredicate::EQ, list_val, zero_i64, "tlist_is_null")
                    .expect("eq");
                let start_end = self.builder.get_insert_block().expect("start");
                let bounds_bb = self.ctx.append_basic_block(function, "tlist_bload_bounds");
                let hit_bb = self.ctx.append_basic_block(function, "tlist_bload_hit");
                let done_bb = self.ctx.append_basic_block(function, "tlist_bload_done");
                self.build_branch_weighted(is_null, done_bb, bounds_bb, false);

                self.builder.position_at_end(bounds_bb);
                let (norm, ok, len, data_ptr) =
                    self.emit_low_typed_list_bounds_check(list_val, idx_val);
                let bounds_end = self.builder.get_insert_block().expect("bounds end");
                self.build_branch_weighted(ok, hit_bb, done_bb, true);

                self.builder.position_at_end(hit_bb);
                let elem_ptr = self.emit_low_packed_bool_list_elem_ptr_from_data(data_ptr, norm);
                let loaded = load_byte_as_i64(elem_ptr);
                let hit_end = self.builder.get_insert_block().expect("hit end");
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("done");

                self.builder.position_at_end(done_bb);
                let phi = self
                    .builder
                    .build_phi(i64t, "tlist_bload_res")
                    .expect("phi");
                phi.add_incoming(&[
                    (&zero_val, start_end),
                    (&zero_val, bounds_end),
                    (&loaded, hit_end),
                ]);
                let elem_phi = self
                    .builder
                    .build_phi(ptr_ty, "tlist_cached_belem")
                    .expect("elem phi");
                elem_phi.add_incoming(&[
                    (&null_ptr, start_end),
                    (&null_ptr, bounds_end),
                    (&elem_ptr, hit_end),
                ]);
                self.cache_tlist_hdr_mode2_at_done(
                    list_val, len, data_ptr, start_end, bounds_end, hit_end,
                );
                self.checked_tlist_slots
                    .borrow_mut()
                    .insert(slot_key, elem_phi.as_basic_value().into_pointer_value());
                phi.as_basic_value()
            }
        }
    }

    fn emit_low_packed_bool_list_store(
        &self,
        list_val: IntValue<'ctx>,
        idx_val: IntValue<'ctx>,
        val_i64: IntValue<'ctx>,
        check_mode: i64,
    ) -> BasicValueEnum<'ctx> {
        let i64t = self.ctx.i64_type();
        let i8t = self.ctx.i8_type();
        let zero_i64 = i64t.const_zero();
        let ptr_ty = self.ctx.ptr_type(AddressSpace::default());
        let null_ptr = ptr_ty.const_null();
        let nz = self
            .builder
            .build_int_compare(IntPredicate::NE, val_i64, zero_i64, "tlist_bool_nz")
            .expect("ne");
        let val_i8 = self
            .builder
            .build_int_z_extend(nz, i8t, "tlist_bool_i8")
            .expect("zext");
        let slot_key = (
            list_val.as_value_ref() as usize,
            idx_val.as_value_ref() as usize,
            1u8,
        );
        match check_mode {
            0 => {
                let elem_ptr = self.emit_low_packed_bool_list_elem_ptr(list_val, idx_val);
                self.checked_tlist_slots
                    .borrow_mut()
                    .insert(slot_key, elem_ptr);
                self.build_tbaa_store(elem_ptr, val_i8, self.tbaa.list_data_word, 1);
                zero_i64.as_basic_value_enum()
            }
            1 => {
                if let Some(&cached_elem) = self.checked_tlist_slots.borrow().get(&slot_key) {
                    let function = self.current_function();
                    let ok = self
                        .builder
                        .build_is_not_null(cached_elem, "tlist_cached_ok")
                        .expect("is_not_null");
                    let hit_bb = self.ctx.append_basic_block(function, "tlist_bstore_hit");
                    let done_bb = self.ctx.append_basic_block(function, "tlist_bstore_done");
                    self.build_branch_weighted(ok, hit_bb, done_bb, true);
                    self.builder.position_at_end(hit_bb);
                    self.build_tbaa_store(cached_elem, val_i8, self.tbaa.list_data_word, 1);
                    self.builder
                        .build_unconditional_branch(done_bb)
                        .expect("done");
                    self.builder.position_at_end(done_bb);
                    return zero_i64.as_basic_value_enum();
                }
                let function = self.current_function();
                let (norm, ok, len, data_ptr) =
                    self.emit_low_typed_list_bounds_check(list_val, idx_val);
                self.cache_tlist_hdr_mode1(list_val, len, data_ptr);
                let start_end = self.builder.get_insert_block().expect("start");
                let hit_bb = self.ctx.append_basic_block(function, "tlist_bstore_hit");
                let done_bb = self.ctx.append_basic_block(function, "tlist_bstore_done");
                self.build_branch_weighted(ok, hit_bb, done_bb, true);
                self.builder.position_at_end(hit_bb);
                let elem_ptr = self.emit_low_packed_bool_list_elem_ptr_from_data(data_ptr, norm);
                self.build_tbaa_store(elem_ptr, val_i8, self.tbaa.list_data_word, 1);
                let hit_end = self.builder.get_insert_block().expect("hit end");
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("done");
                self.builder.position_at_end(done_bb);
                let elem_phi = self
                    .builder
                    .build_phi(ptr_ty, "tlist_cached_belem")
                    .expect("elem phi");
                elem_phi.add_incoming(&[(&null_ptr, start_end), (&elem_ptr, hit_end)]);
                self.checked_tlist_slots
                    .borrow_mut()
                    .insert(slot_key, elem_phi.as_basic_value().into_pointer_value());
                zero_i64.as_basic_value_enum()
            }
            _ => {
                if let Some(&cached_elem) = self.checked_tlist_slots.borrow().get(&slot_key) {
                    let function = self.current_function();
                    let ok = self
                        .builder
                        .build_is_not_null(cached_elem, "tlist_cached_ok")
                        .expect("is_not_null");
                    let hit_bb = self.ctx.append_basic_block(function, "tlist_bstore_hit");
                    let done_bb = self.ctx.append_basic_block(function, "tlist_bstore_done");
                    self.build_branch_weighted(ok, hit_bb, done_bb, true);
                    self.builder.position_at_end(hit_bb);
                    self.build_tbaa_store(cached_elem, val_i8, self.tbaa.list_data_word, 1);
                    self.builder
                        .build_unconditional_branch(done_bb)
                        .expect("done");
                    self.builder.position_at_end(done_bb);
                    return zero_i64.as_basic_value_enum();
                }
                let function = self.current_function();
                let is_null = self
                    .builder
                    .build_int_compare(IntPredicate::EQ, list_val, zero_i64, "tlist_is_null")
                    .expect("eq");
                let start_end = self.builder.get_insert_block().expect("start");
                let bounds_bb = self.ctx.append_basic_block(function, "tlist_bstore_bounds");
                let hit_bb = self.ctx.append_basic_block(function, "tlist_bstore_hit");
                let done_bb = self.ctx.append_basic_block(function, "tlist_bstore_done");
                self.build_branch_weighted(is_null, done_bb, bounds_bb, false);
                self.builder.position_at_end(bounds_bb);
                let (norm, ok, len, data_ptr) =
                    self.emit_low_typed_list_bounds_check(list_val, idx_val);
                let bounds_end = self.builder.get_insert_block().expect("bounds end");
                self.build_branch_weighted(ok, hit_bb, done_bb, true);
                self.builder.position_at_end(hit_bb);
                let elem_ptr = self.emit_low_packed_bool_list_elem_ptr_from_data(data_ptr, norm);
                self.build_tbaa_store(elem_ptr, val_i8, self.tbaa.list_data_word, 1);
                let hit_end = self.builder.get_insert_block().expect("hit end");
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("done");
                self.builder.position_at_end(done_bb);
                let elem_phi = self
                    .builder
                    .build_phi(ptr_ty, "tlist_cached_belem")
                    .expect("elem phi");
                elem_phi.add_incoming(&[
                    (&null_ptr, start_end),
                    (&null_ptr, bounds_end),
                    (&elem_ptr, hit_end),
                ]);
                self.cache_tlist_hdr_mode2_at_done(
                    list_val, len, data_ptr, start_end, bounds_end, hit_end,
                );
                self.checked_tlist_slots
                    .borrow_mut()
                    .insert(slot_key, elem_phi.as_basic_value().into_pointer_value());
                zero_i64.as_basic_value_enum()
            }
        }
    }

    /// Inline capacity-hit fast path for `talqor_typed_list_push_{i64,f64,ptr}`:
    /// avoids a C call on every non-growing append to a static-typed, tag-sidecar-free list,
    /// falling back to the exact C helper on null, capacity growth, tag widening, or dynamic lists.
    #[allow(clippy::too_many_arguments)]
    fn try_emit_low_typed_list_push_fast_path(
        &self,
        func: &LowFunction,
        block_id: BlockId,
        inst_idx: usize,
        name: &str,
        args: &[LowOperand],
        values: &[Option<BasicValueEnum<'ctx>>],
    ) -> Option<BasicValueEnum<'ctx>> {
        enum PushKind {
            I64,
            F64,
            Ptr {
                tag: i64,
                retain_flags: i64,
                should_retain_new: bool,
            },
        }
        let kind = match name {
            "talqor_typed_list_push_i64" if args.len() == 2 => PushKind::I64,
            "talqor_typed_list_push_f64" if args.len() == 2 => PushKind::F64,
            "talqor_typed_list_push_ptr" if args.len() == 4 => {
                let tag = const_int_low(&args[1])?;
                let retain_flags = const_int_low(&args[3])?;
                let is_const_zero = is_const_zero_low(&args[2]);
                let should_retain_new = (retain_flags & runtime::ARC_STORE_FLAG_RETAIN_NEW) != 0
                    && !is_const_zero
                    && runtime::is_arc_tag(tag);
                if should_retain_new && !self.codegen_cfg.inline_arc_fast_paths {
                    return None;
                }
                if !is_const_zero
                    && is_cycle_capable_store_tag(tag)
                    && (self
                        .site_needs_sscc_barrier(func, block_id, inst_idx)
                        .is_some()
                        || self
                            .hazard_shadow_site_meta(func, block_id, inst_idx)
                            .is_some())
                {
                    return None;
                }
                PushKind::Ptr {
                    tag,
                    retain_flags,
                    should_retain_new,
                }
            }
            _ => return None,
        };

        let i64t = self.ctx.i64_type();
        let f64t = self.ctx.f64_type();
        let zero_i64 = i64t.const_zero();
        let list_val = self
            .load_operand_as(func, &args[0], values, i64t.into())
            .into_int_value();
        let elem_val: BasicValueEnum<'ctx> = match kind {
            PushKind::I64 => self.load_operand_as(func, &args[1], values, i64t.into()),
            PushKind::F64 => self.load_operand_as(func, &args[1], values, f64t.into()),
            PushKind::Ptr { .. } => self.load_operand_as(func, &args[2], values, i64t.into()),
        };

        let function = self.current_function();
        let check_bb = self.ctx.append_basic_block(function, "tpush_check");
        let fast_bb = self.ctx.append_basic_block(function, "tpush_fast");
        let slow_bb = self.ctx.append_basic_block(function, "tpush_slow");
        let done_bb = self.ctx.append_basic_block(function, "tpush_done");

        let is_nonnull = self
            .builder
            .build_int_compare(IntPredicate::NE, list_val, zero_i64, "tpush_nonnull")
            .expect("ne");
        self.build_branch_weighted(is_nonnull, check_bb, slow_bb, true);

        self.builder.position_at_end(check_bb);
        let hdr_ptr = self.ptr_from_i64(list_val, "tpush_hdr");
        self.emit_llvm_assume_deref_align(hdr_ptr, TALQOR_LIST_DEREF_BYTES);
        let len_ptr = self.gep_i8(
            hdr_ptr,
            i64::from(TALQOR_CONTAINER_LEN_OFFSET),
            "tpush_len_ptr",
        );
        let len = self
            .build_tbaa_load(i64t.into(), len_ptr, self.tbaa.list_hdr, 8, "tpush_len")
            .into_int_value();
        let cap_ptr = self.gep_i8(hdr_ptr, TALQOR_LIST_CAP_OFFSET, "tpush_cap_ptr");
        let cap = self
            .build_tbaa_load(i64t.into(), cap_ptr, self.tbaa.list_hdr, 8, "tpush_cap")
            .into_int_value();
        let flags_ptr = self.gep_i8(
            hdr_ptr,
            i64::from(TALQOR_LIST_FLAGS_OFFSET),
            "tpush_flags_ptr",
        );
        let flags = self
            .build_tbaa_load(i64t.into(), flags_ptr, self.tbaa.list_hdr, 8, "tpush_flags")
            .into_int_value();
        let has_cap = self
            .builder
            .build_int_compare(IntPredicate::ULT, len, cap, "tpush_has_cap")
            .expect("ult");
        let tags_mask = self
            .builder
            .build_and(
                flags,
                i64t.const_int(runtime::LIST_FLAG_HAS_TAGS, false),
                "tpush_tags_bit",
            )
            .expect("and");
        let no_tags = self
            .builder
            .build_int_compare(IntPredicate::EQ, tags_mask, zero_i64, "tpush_no_tags")
            .expect("eq");
        let mut can_fast = self
            .builder
            .build_and(has_cap, no_tags, "tpush_can_fast")
            .expect("and");
        if let PushKind::Ptr { tag, .. } = kind {
            let etag_ptr = self.gep_i8(hdr_ptr, TALQOR_LIST_ELEM_TAG_OFFSET, "tpush_etag_ptr");
            let etag = self
                .build_tbaa_load(i64t.into(), etag_ptr, self.tbaa.list_hdr, 8, "tpush_etag")
                .into_int_value();
            let tag_ok = self
                .builder
                .build_int_compare(
                    IntPredicate::EQ,
                    etag,
                    i64t.const_int(tag as u64, true),
                    "tpush_tag_ok",
                )
                .expect("eq");
            can_fast = self
                .builder
                .build_and(can_fast, tag_ok, "tpush_ptr_can_fast")
                .expect("and");
        }
        self.build_branch_weighted(can_fast, fast_bb, slow_bb, true);

        self.builder.position_at_end(fast_bb);
        let data_slot_ptr = self.gep_i8(
            hdr_ptr,
            i64::from(TALQOR_LIST_DATA_PTR_OFFSET),
            "tpush_data_slot",
        );
        let data_i64 = self
            .build_tbaa_load(
                i64t.into(),
                data_slot_ptr,
                self.tbaa.list_hdr,
                8,
                "tpush_data_i64",
            )
            .into_int_value();
        let data_ptr = self.ptr_from_i64(data_i64, "tpush_data_ptr");
        let elem_ptr = self.emit_low_typed_list_elem_ptr_from_data(data_ptr, len);
        match kind {
            PushKind::I64 => {
                let raw_i64 = elem_val.into_int_value();
                let etag_ptr = self.gep_i8(hdr_ptr, TALQOR_LIST_ELEM_TAG_OFFSET, "tpush_etag_ptr");
                let etag = self
                    .build_tbaa_load(i64t.into(), etag_ptr, self.tbaa.list_hdr, 8, "tpush_etag")
                    .into_int_value();
                let is_bool = self
                    .builder
                    .build_int_compare(
                        IntPredicate::EQ,
                        etag,
                        i64t.const_int(runtime::TAG_BOOL as u64, true),
                        "tpush_is_bool",
                    )
                    .expect("eq");
                let nz = self
                    .builder
                    .build_int_compare(IntPredicate::NE, raw_i64, zero_i64, "tpush_bool_nz")
                    .expect("ne");
                let norm_bool = self
                    .builder
                    .build_int_z_extend(nz, i64t, "tpush_norm_bool")
                    .expect("zext");
                let store_val = self
                    .builder
                    .build_select(is_bool, norm_bool, raw_i64, "tpush_store_val")
                    .expect("select");
                self.build_tbaa_store(elem_ptr, store_val, self.tbaa.list_data_word, 8);
            }
            PushKind::F64 => {
                self.build_tbaa_store(elem_ptr, elem_val, self.tbaa.list_data_f64, 8);
            }
            PushKind::Ptr {
                tag,
                should_retain_new,
                ..
            } => {
                let ptr_i64 = elem_val.into_int_value();
                if should_retain_new {
                    self.emit_low_llvm_retain_if_nonnull(tag, ptr_i64);
                }
                self.build_tbaa_store(elem_ptr, ptr_i64, self.tbaa.list_data_word, 8);
            }
        }
        let next_len = self
            .builder
            .build_int_nuw_add(len, i64t.const_int(1, false), "tpush_next_len")
            .expect("add");
        self.build_tbaa_store(len_ptr, next_len, self.tbaa.list_hdr, 8);
        self.builder
            .build_unconditional_branch(done_bb)
            .expect("done");

        self.builder.position_at_end(slow_bb);
        match kind {
            PushKind::I64 | PushKind::F64 => {
                self.call_rt(name, &[list_val.into(), elem_val.into()], true);
            }
            PushKind::Ptr {
                tag, retain_flags, ..
            } => {
                let tag_v = i64t.const_int(tag as u64, true);
                let flags_v = i64t.const_int(retain_flags as u64, true);
                self.call_rt(
                    name,
                    &[list_val.into(), tag_v.into(), elem_val.into(), flags_v.into()],
                    true,
                );
            }
        }
        self.builder
            .build_unconditional_branch(done_bb)
            .expect("done");

        self.builder.position_at_end(done_bb);
        Some(zero_i64.as_basic_value_enum())
    }

    fn emit_low_llvm_retain_if_nonnull(&self, tag: i64, val: IntValue<'ctx>) {
        let function = self.current_function();
        let i64t = self.ctx.i64_type();
        let is_nonnull = self
            .builder
            .build_int_compare(IntPredicate::NE, val, i64t.const_zero(), "arc_ret_nonnull")
            .expect("ne");
        let body_bb = self.ctx.append_basic_block(function, "arc_ret_body");
        let cont_bb = self.ctx.append_basic_block(function, "arc_ret_cont");
        self.builder
            .build_conditional_branch(is_nonnull, body_bb, cont_bb)
            .expect("br");
        self.builder.position_at_end(body_bb);
        if self.codegen_cfg.inline_arc_fast_paths
            && (tag == runtime::TAG_OBJECT || tag == runtime::TAG_LIST)
        {
            let hdr_ptr = self.ptr_from_i64(val, "arc_hdr_ptr");
            let rc = self
                .build_tbaa_load(i64t.into(), hdr_ptr, self.tbaa.arc_rc, 8, "arc_rc")
                .into_int_value();
            let next_rc = self
                .builder
                .build_int_add(rc, i64t.const_int(1, false), "arc_rc_inc")
                .expect("add");
            self.build_tbaa_store(hdr_ptr, next_rc, self.tbaa.arc_rc, 8);
        } else {
            let tag_val = i64t.const_int(tag as u64, true);
            self.call_rt("talqor_arc_retain", &[tag_val.into(), val.into()], true);
        }
        self.builder
            .build_unconditional_branch(cont_bb)
            .expect("br");
        self.builder.position_at_end(cont_bb);
    }

    /// Null-safe ARC release: pure-acyclic decref under `CycleCollectorMode::Sscc` (zero
    /// `+16`/`+40` load, avoiding bit-4 `IN_COMPRESSED_SCC` aliasing); purple-safe fast-dec
    /// under `BrFixed`/`BrAdaptive`.
    fn emit_low_llvm_release_if_nonnull(&self, tag: i64, val: IntValue<'ctx>) {
        self.emit_low_llvm_release_if_nonnull_filtered(tag, val, false);
    }

    fn emit_low_llvm_release_if_nonnull_filtered(
        &self,
        tag: i64,
        val: IntValue<'ctx>,
        skip_purple_on_br: bool,
    ) {
        let function = self.current_function();
        let i64t = self.ctx.i64_type();
        let zero = i64t.const_zero();
        let is_nonnull = self
            .builder
            .build_int_compare(IntPredicate::NE, val, zero, "arc_rel_nonnull")
            .expect("ne");
        let body_bb = self.ctx.append_basic_block(function, "arc_rel_body");
        let cont_bb = self.ctx.append_basic_block(function, "arc_rel_cont");
        self.builder
            .build_conditional_branch(is_nonnull, body_bb, cont_bb)
            .expect("br");

        self.builder.position_at_end(body_bb);
        let release_rt_fn =
            if skip_purple_on_br && !self.codegen_cfg.cycle_collector.is_sscc_family() {
                "talqor_arc_release_live_root_filtered"
            } else {
                "talqor_arc_release"
            };
        let eligible_tag = tag == runtime::TAG_OBJECT
            || (tag == runtime::TAG_LIST && self.codegen_cfg.inline_list_release);
        if self.codegen_cfg.inline_arc_fast_paths && eligible_tag {
            let hdr_ptr = self.ptr_from_i64(val, "arc_rel_hdr_ptr");
            let rc = self
                .build_tbaa_load(i64t.into(), hdr_ptr, self.tbaa.arc_rc, 8, "arc_rel_rc")
                .into_int_value();
            let one = i64t.const_int(1, false);
            let rc_gt_1 = self
                .builder
                .build_int_compare(IntPredicate::SGT, rc, one, "arc_rel_rc_gt_1")
                .expect("sgt");

            let skip_br_flags_check =
                self.codegen_cfg.cycle_collector.is_sscc_family() || skip_purple_on_br;
            let can_fast_dec = if skip_br_flags_check {
                rc_gt_1
            } else {
                let (flags_off, hdr_tbaa, fast_mask) = if tag == runtime::TAG_OBJECT {
                    (
                        i64::from(TALQOR_OBJ_VTABLE_PTR_OFFSET),
                        self.tbaa.obj_hdr,
                        runtime::HDR_VTABLE_FAST_DEC_MASK as u64,
                    )
                } else {
                    (
                        i64::from(TALQOR_LIST_FLAGS_OFFSET),
                        self.tbaa.list_hdr,
                        runtime::LIST_FLAG_FAST_DEC_MASK as u64,
                    )
                };
                let flags_ptr = self.gep_i8(hdr_ptr, flags_off, "arc_rel_flags_ptr");
                let flags_name = if tag == runtime::TAG_OBJECT {
                    "arc_rel_vt"
                } else {
                    "arc_rel_flags"
                };
                let flags_val = self
                    .build_tbaa_load(i64t.into(), flags_ptr, hdr_tbaa, 8, flags_name)
                    .into_int_value();
                let masked = self
                    .builder
                    .build_and(flags_val, i64t.const_int(fast_mask, false), "arc_rel_mask")
                    .expect("and");
                let flag_ok = self
                    .builder
                    .build_int_compare(IntPredicate::NE, masked, zero, "arc_rel_flag_ok")
                    .expect("ne");
                self.builder
                    .build_and(rc_gt_1, flag_ok, "arc_rel_can_fast")
                    .expect("and")
            };

            let fast_bb = self.ctx.append_basic_block(function, "arc_rel_fast_dec");
            let slow_bb = self.ctx.append_basic_block(function, "arc_rel_slow");
            self.build_branch_weighted(can_fast_dec, fast_bb, slow_bb, true);

            self.builder.position_at_end(fast_bb);
            let dec = self
                .builder
                .build_int_sub(rc, one, "arc_rel_rc_dec")
                .expect("sub");
            self.build_tbaa_store(hdr_ptr, dec, self.tbaa.arc_rc, 8);
            self.builder
                .build_unconditional_branch(cont_bb)
                .expect("br");

            self.builder.position_at_end(slow_bb);
            let tag_val = i64t.const_int(tag as u64, true);
            // When `skip_br_flags_check` is true (`Sscc` or Joisha filtered BR), `slow_bb` is
            // reached ONLY on `rc <= 1` (destruction only), so call `talqor_arc_release`
            // directly — zero `talqor_arc_release_live_root_filtered` references in timed builds!
            let slow_rt_fn = if skip_br_flags_check {
                "talqor_arc_release"
            } else {
                release_rt_fn
            };
            self.call_rt(slow_rt_fn, &[tag_val.into(), val.into()], true);
            self.builder
                .build_unconditional_branch(cont_bb)
                .expect("br");
        } else {
            let tag_val = i64t.const_int(tag as u64, true);
            self.call_rt(release_rt_fn, &[tag_val.into(), val.into()], true);
            self.builder
                .build_unconditional_branch(cont_bb)
                .expect("br");
        }
        self.builder.position_at_end(cont_bb);
    }

    fn emit_low_llvm_sscc_store_barrier_null_guarded(
        &self,
        rx_tag: i64,
        rx_val: IntValue<'ctx>,
        site_id: Option<u32>,
        allow_inline: bool,
    ) {
        let i64t = self.ctx.i64_type();
        let function = self.current_function();
        let is_nonnull = self
            .builder
            .build_int_compare(IntPredicate::NE, rx_val, i64t.const_zero(), "sscc_rx_nn")
            .expect("ne");
        let barrier_bb = self.ctx.append_basic_block(function, "sscc_rt_barrier");
        let cont_bb = self.ctx.append_basic_block(function, "sscc_rt_cont");
        self.builder
            .build_conditional_branch(is_nonnull, barrier_bb, cont_bb)
            .expect("br");
        self.builder.position_at_end(barrier_bb);
        self.emit_low_llvm_sscc_store_barrier(rx_tag, rx_val, site_id, allow_inline);
        self.builder
            .build_unconditional_branch(cont_bb)
            .expect("br");
        self.builder.position_at_end(cont_bb);
    }

    fn emit_low_llvm_site_profile_bump(&self, site_id: u32) {
        let Some((counts_global, site_count)) = self.site_profile_counts else {
            return;
        };
        if (site_id as usize) >= site_count {
            return;
        }
        let i64t = self.ctx.i64_type();
        let base_ptr = counts_global.as_pointer_value();
        let byte_off = (site_id as i64).saturating_mul(8);
        let slot_ptr = self.gep_i8(base_ptr, byte_off, "sscc_site_cnt_ptr");
        let cur = self
            .builder
            .build_load(i64t, slot_ptr, "sscc_site_cnt")
            .expect("load site count")
            .into_int_value();
        let next = self
            .builder
            .build_int_add(cur, i64t.const_int(1, false), "sscc_site_cnt_next")
            .expect("inc site count");
        let store = self
            .builder
            .build_store(slot_ptr, next)
            .expect("store site count");
        let _ = store.set_alignment(8);
    }

    fn emit_low_llvm_sscc_store_barrier(
        &self,
        rx_tag: i64,
        rx_val: IntValue<'ctx>,
        site_id: Option<u32>,
        allow_inline: bool,
    ) {
        // Count every eligible dynamic barrier execution per frozen `site_id`
        // strictly BEFORE the inline witness-bit short-circuit (`--sscc-site-profile`).
        if self.sscc_flags.site_profile {
            if let Some(sid_u32) = site_id {
                self.emit_low_llvm_site_profile_bump(sid_u32);
            }
        }
        let i64t = self.ctx.i64_type();
        let emit_call = || {
            let tag_v = i64t.const_int(rx_tag as u64, true);
            if self.sscc_flags.diag_cycles {
                if let Some(sid_u32) = site_id {
                    let sid = i64t.const_int(u64::from(sid_u32), false);
                    self.call_rt(
                        "talqor_sscc_record_witness_site",
                        &[tag_v.into(), rx_val.into(), sid.into()],
                        true,
                    );
                    return;
                }
            }
            self.call_rt(
                "talqor_sscc_record_witness",
                &[tag_v.into(), rx_val.into()],
                true,
            );
        };

        let inline_bit = if !(allow_inline && self.codegen_cfg.inline_arc_fast_paths) {
            None
        } else if rx_tag == runtime::TAG_OBJECT {
            Some((
                i64::from(TALQOR_OBJ_VTABLE_PTR_OFFSET),
                self.tbaa.obj_hdr,
                runtime::HDR_VTABLE_FLAG_IN_WITNESS as u64,
            ))
        } else if rx_tag == runtime::TAG_LIST {
            Some((
                i64::from(TALQOR_LIST_FLAGS_OFFSET),
                self.tbaa.list_hdr,
                runtime::LIST_FLAG_GC_BUFFERED as u64,
            ))
        } else {
            None
        };

        if let Some((hdr_off, hdr_tbaa, bit)) = inline_bit {
            let function = self.current_function();
            let rx_ptr = self.ptr_from_i64(rx_val, "sscc_rx_ptr");
            let hdr_ptr = self.gep_i8(rx_ptr, hdr_off, "sscc_hdr_ptr");
            let hdr_val = self
                .build_tbaa_load(i64t.into(), hdr_ptr, hdr_tbaa, 8, "sscc_hdr_val")
                .into_int_value();
            let masked = self
                .builder
                .build_and(hdr_val, i64t.const_int(bit, false), "sscc_witness_bit")
                .expect("and");
            let needs_record = self
                .builder
                .build_int_compare(
                    IntPredicate::EQ,
                    masked,
                    i64t.const_zero(),
                    "sscc_needs_record",
                )
                .expect("eq");
            let unlikely = self.emit_llvm_expect_false(needs_record, "sscc_record_unlikely");
            let record_bb = self.ctx.append_basic_block(function, "sscc_record");
            let cont_bb = self.ctx.append_basic_block(function, "sscc_cont");
            self.builder
                .build_conditional_branch(unlikely, record_bb, cont_bb)
                .expect("br");
            self.builder.position_at_end(record_bb);
            emit_call();
            self.builder
                .build_unconditional_branch(cont_bb)
                .expect("br");
            self.builder.position_at_end(cont_bb);
        } else {
            emit_call();
        }
    }

    fn emit_low_llvm_compressed_scc_old_guard(
        &self,
        rx_tag: i64,
        rx_val: IntValue<'ctx>,
        old_tag: i64,
        old_val: IntValue<'ctx>,
        should_release_old: bool,
    ) {
        let i64t = self.ctx.i64_type();
        let zero = i64t.const_zero();
        let (hdr_off, hdr_tbaa, comp_bit) = if rx_tag == runtime::TAG_OBJECT {
            (
                i64::from(TALQOR_OBJ_VTABLE_PTR_OFFSET),
                self.tbaa.obj_hdr,
                runtime::HDR_VTABLE_FLAG_IN_COMPRESSED_SCC as u64,
            )
        } else {
            (
                i64::from(TALQOR_LIST_FLAGS_OFFSET),
                self.tbaa.list_hdr,
                runtime::LIST_FLAG_IN_COMPRESSED_SCC,
            )
        };
        let function = self.current_function();
        let rx_ptr = self.ptr_from_i64(rx_val, "sscc_comp_rx_ptr");
        let hdr_ptr = self.gep_i8(rx_ptr, hdr_off, "sscc_comp_hdr_ptr");
        let hdr_val = self
            .build_tbaa_load(i64t.into(), hdr_ptr, hdr_tbaa, 8, "sscc_comp_hdr")
            .into_int_value();
        let masked = self
            .builder
            .build_and(hdr_val, i64t.const_int(comp_bit, false), "sscc_comp_bit")
            .expect("and");
        let is_comp = self
            .builder
            .build_int_compare(IntPredicate::NE, masked, zero, "sscc_is_comp")
            .expect("ne");
        let guard_bb = self.ctx.append_basic_block(function, "sscc_comp_guard");
        let normal_bb = self.ctx.append_basic_block(function, "sscc_comp_normal");
        let done_bb = self.ctx.append_basic_block(function, "sscc_comp_done");
        self.build_branch_weighted(is_comp, guard_bb, normal_bb, false);

        self.builder.position_at_end(guard_bb);
        let old_nonnull = self
            .builder
            .build_int_compare(IntPredicate::NE, old_val, zero, "sscc_old_nonnull")
            .expect("ne");
        let witness_old_bb = self
            .ctx
            .append_basic_block(function, "sscc_comp_witness_old");
        self.builder
            .build_conditional_branch(old_nonnull, witness_old_bb, normal_bb)
            .expect("br");

        self.builder.position_at_end(witness_old_bb);
        let old_tag_v = i64t.const_int(old_tag as u64, true);
        if should_release_old {
            let rx_tag_v = i64t.const_int(rx_tag as u64, true);
            self.call_rt(
                "talqor_sscc_release_and_guard_compressed",
                &[rx_tag_v.into(), rx_val.into(), old_tag_v.into(), old_val.into()],
                true,
            );
        } else {
            self.call_rt(
                "talqor_sscc_record_witness_deferred",
                &[old_tag_v.into(), old_val.into()],
                true,
            );
        }
        self.builder
            .build_unconditional_branch(done_bb)
            .expect("br");

        self.builder.position_at_end(normal_bb);
        if should_release_old {
            self.emit_low_llvm_release_if_nonnull(old_tag, old_val);
        }
        self.builder
            .build_unconditional_branch(done_bb)
            .expect("br");

        self.builder.position_at_end(done_bb);
    }

    // -----------------------------------------------------------------------
    // Binary / Unary / Vector / Assume / TBAA Primitive Helpers
    // -----------------------------------------------------------------------

    fn emit_binary(
        &self,
        op: BinaryOp,
        l: BasicValueEnum<'ctx>,
        r: BasicValueEnum<'ctx>,
    ) -> BasicValueEnum<'ctx> {
        use BinaryOp::*;
        let is_float = l.is_float_value() || r.is_float_value();
        if is_float {
            if op == StrictEq && l.is_float_value() != r.is_float_value() {
                return self.ctx.i64_type().const_zero().as_basic_value_enum();
            }
            let i64t = self.ctx.i64_type();
            let f64t = self.ctx.f64_type();
            let lf = if l.is_float_value() {
                l.into_float_value()
            } else {
                let li = coerce_basic(self.builder, l, i64t.into()).into_int_value();
                self.builder
                    .build_signed_int_to_float(li, f64t, "itof")
                    .expect("itof")
            };
            let rf = if r.is_float_value() {
                r.into_float_value()
            } else {
                let ri = coerce_basic(self.builder, r, i64t.into()).into_int_value();
                self.builder
                    .build_signed_int_to_float(ri, f64t, "itof")
                    .expect("itof")
            };
            match op {
                Add => self.builder.build_float_add(lf, rf, "fadd").expect("fadd").into(),
                Sub => self.builder.build_float_sub(lf, rf, "fsub").expect("fsub").into(),
                Mul => self.builder.build_float_mul(lf, rf, "fmul").expect("fmul").into(),
                Pow => self.call_rt("talqor_pow_float", &[lf.into(), rf.into()], false),
                Div => self.builder.build_float_div(lf, rf, "fdiv").expect("fdiv").into(),
                Mod => self.call_rt("talqor_fmod", &[lf.into(), rf.into()], false),
                Lt => self.fcmp_to_i64(FloatPredicate::OLT, lf, rf),
                Gt => self.fcmp_to_i64(FloatPredicate::OGT, lf, rf),
                Le => self.fcmp_to_i64(FloatPredicate::OLE, lf, rf),
                Ge => self.fcmp_to_i64(FloatPredicate::OGE, lf, rf),
                Eq | StrictEq => self.fcmp_to_i64(FloatPredicate::OEQ, lf, rf),
                Ne => self.fcmp_to_i64(FloatPredicate::UNE, lf, rf),
                _ => self.ctx.i64_type().const_zero().as_basic_value_enum(),
            }
        } else {
            let i64t = self.ctx.i64_type();
            let li = coerce_basic(self.builder, l, i64t.into()).into_int_value();
            let ri = coerce_basic(self.builder, r, i64t.into()).into_int_value();
            let mask63 = i64t.const_int(63, false);
            match op {
                Add => self.builder.build_int_add(li, ri, "iadd").expect("add").into(),
                Sub => self.builder.build_int_sub(li, ri, "isub").expect("sub").into(),
                Mul => self.builder.build_int_mul(li, ri, "imul").expect("mul").into(),
                Pow => self.call_rt("talqor_pow_int", &[li.into(), ri.into()], false),
                Div => self.emit_checked_sdiv(li, ri),
                Mod => self.emit_checked_srem(li, ri),
                BitAnd | And => self.builder.build_and(li, ri, "band").expect("and").into(),
                BitOr | Or => self.builder.build_or(li, ri, "bor").expect("or").into(),
                BitXor => self.builder.build_xor(li, ri, "bxor").expect("xor").into(),
                Shl => {
                    let amt = self.builder.build_and(ri, mask63, "shamt").expect("and");
                    self.builder.build_left_shift(li, amt, "shl").expect("shl").into()
                }
                Shr => {
                    let amt = self.builder.build_and(ri, mask63, "shamt").expect("and");
                    self.builder
                        .build_right_shift(li, amt, true, "ashr")
                        .expect("ashr")
                        .into()
                }
                Lt => self.icmp_to_i64(IntPredicate::SLT, li, ri),
                Gt => self.icmp_to_i64(IntPredicate::SGT, li, ri),
                Le => self.icmp_to_i64(IntPredicate::SLE, li, ri),
                Ge => self.icmp_to_i64(IntPredicate::SGE, li, ri),
                Eq | StrictEq => self.icmp_to_i64(IntPredicate::EQ, li, ri),
                Ne => self.icmp_to_i64(IntPredicate::NE, li, ri),
            }
        }
    }

    fn emit_unary(&self, op: UnaryOp, v: BasicValueEnum<'ctx>) -> BasicValueEnum<'ctx> {
        let i64t = self.ctx.i64_type();
        match op {
            UnaryOp::Neg => {
                if v.is_float_value() {
                    self.builder
                        .build_float_neg(v.into_float_value(), "fneg")
                        .expect("fneg")
                        .into()
                } else {
                    let iv = coerce_basic(self.builder, v, i64t.into()).into_int_value();
                    self.builder
                        .build_int_sub(i64t.const_zero(), iv, "ineg")
                        .expect("ineg")
                        .into()
                }
            }
            UnaryOp::Not => {
                let iv = coerce_basic(self.builder, v, i64t.into()).into_int_value();
                self.icmp_to_i64(IntPredicate::EQ, iv, i64t.const_zero())
            }
            UnaryOp::BitNot => {
                let iv = coerce_basic(self.builder, v, i64t.into()).into_int_value();
                self.builder.build_not(iv, "bnot").expect("bnot").into()
            }
        }
    }

    fn emit_checked_sdiv(&self, li: IntValue<'ctx>, ri: IntValue<'ctx>) -> BasicValueEnum<'ctx> {
        if let Some(c) = ri.get_sign_extended_constant() {
            if c != 0 && c != -1 {
                return self
                    .builder
                    .build_int_signed_div(li, ri, "sdiv")
                    .expect("sdiv")
                    .into();
            }
        }
        let function = self.current_function();
        let i64t = self.ctx.i64_type();
        let is_zero = self
            .builder
            .build_int_compare(IntPredicate::EQ, ri, i64t.const_zero(), "sdiv_z")
            .expect("eq");
        let is_min = self
            .builder
            .build_int_compare(
                IntPredicate::EQ,
                li,
                i64t.const_int(i64::MIN as u64, true),
                "sdiv_min",
            )
            .expect("eq");
        let is_n1 = self
            .builder
            .build_int_compare(
                IntPredicate::EQ,
                ri,
                i64t.const_int((-1i64) as u64, true),
                "sdiv_n1",
            )
            .expect("eq");
        let ovf = self.builder.build_and(is_min, is_n1, "sdiv_ovf").expect("and");
        let trap_raw = self.builder.build_or(is_zero, ovf, "sdiv_trap").expect("or");
        let trap = self.emit_llvm_expect_false(trap_raw, "sdiv_trap_unlikely");
        let trap_bb = self.ctx.append_basic_block(function, "sdiv_trap");
        let ok_bb = self.ctx.append_basic_block(function, "sdiv_ok");
        self.builder
            .build_conditional_branch(trap, trap_bb, ok_bb)
            .expect("br");
        self.builder.position_at_end(trap_bb);
        self.emit_llvm_trap();
        self.builder.position_at_end(ok_bb);
        self.builder
            .build_int_signed_div(li, ri, "sdiv")
            .expect("sdiv")
            .into()
    }

    fn emit_checked_srem(&self, li: IntValue<'ctx>, ri: IntValue<'ctx>) -> BasicValueEnum<'ctx> {
        let i64t = self.ctx.i64_type();
        let zero = i64t.const_zero();
        if let Some(c) = ri.get_sign_extended_constant() {
            if c == -1 {
                return zero.into();
            }
            if c != 0 {
                return self
                    .builder
                    .build_int_signed_rem(li, ri, "srem")
                    .expect("srem")
                    .into();
            }
        }
        let function = self.current_function();
        let is_zero = self
            .builder
            .build_int_compare(IntPredicate::EQ, ri, zero, "srem_z")
            .expect("eq");
        let trap = self.emit_llvm_expect_false(is_zero, "srem_trap_unlikely");
        let trap_bb = self.ctx.append_basic_block(function, "srem_trap");
        let nz_bb = self.ctx.append_basic_block(function, "srem_nonzero");
        let div_bb = self.ctx.append_basic_block(function, "srem_div");
        let done_bb = self.ctx.append_basic_block(function, "srem_done");
        self.builder
            .build_conditional_branch(trap, trap_bb, nz_bb)
            .expect("br");
        self.builder.position_at_end(trap_bb);
        self.emit_llvm_trap();
        self.builder.position_at_end(nz_bb);
        let is_n1 = self
            .builder
            .build_int_compare(
                IntPredicate::EQ,
                ri,
                i64t.const_int((-1i64) as u64, true),
                "srem_n1",
            )
            .expect("eq");
        let nz_end = self.builder.get_insert_block().expect("nz end");
        self.builder
            .build_conditional_branch(is_n1, done_bb, div_bb)
            .expect("br");
        self.builder.position_at_end(div_bb);
        let rem = self
            .builder
            .build_int_signed_rem(li, ri, "srem")
            .expect("srem");
        let div_end = self.builder.get_insert_block().expect("div end");
        self.builder
            .build_unconditional_branch(done_bb)
            .expect("br");
        self.builder.position_at_end(done_bb);
        let phi = self.builder.build_phi(i64t, "srem_res").expect("phi");
        phi.add_incoming(&[(&zero, nz_end), (&rem, div_end)]);
        phi.as_basic_value()
    }

    fn emit_nullable_i64_header_load(
        &self,
        ptr_val: IntValue<'ctx>,
        offset: i64,
        name: &str,
    ) -> BasicValueEnum<'ctx> {
        let i64t = self.ctx.i64_type();
        let zero = i64t.const_zero();
        let function = self.current_function();
        let is_null = self
            .builder
            .build_int_compare(IntPredicate::EQ, ptr_val, zero, "hdr_is_null")
            .expect("eq");
        let start_end = self.builder.get_insert_block().expect("start");
        let load_bb = self.ctx.append_basic_block(function, "hdr_load");
        let done_bb = self.ctx.append_basic_block(function, "hdr_done");
        self.builder
            .build_conditional_branch(is_null, done_bb, load_bb)
            .expect("br");
        self.builder.position_at_end(load_bb);
        let base_ptr = self.ptr_from_i64(ptr_val, "hdr_ptr");
        let field_ptr = self.gep_i8(base_ptr, offset, "hdr_field_ptr");
        let loaded = self.build_tbaa_load(i64t.into(), field_ptr, self.tbaa.list_hdr, 8, name);
        let load_end = self.builder.get_insert_block().expect("load end");
        self.builder
            .build_unconditional_branch(done_bb)
            .expect("br");
        self.builder.position_at_end(done_bb);
        let phi = self.builder.build_phi(i64t, "hdr_res").expect("phi");
        phi.add_incoming(&[(&zero, start_end), (&loaded, load_end)]);
        phi.as_basic_value()
    }

    fn emit_guarded_vector_load(
        &self,
        ptr_val: IntValue<'ctx>,
        idx_val: IntValue<'ctx>,
    ) -> BasicValueEnum<'ctx> {
        let i64t = self.ctx.i64_type();
        let f64t = self.ctx.f64_type();
        let zero_i64 = i64t.const_zero();
        let zero_f64 = f64t.const_float(0.0);
        let function = self.current_function();
        let is_null = self
            .builder
            .build_int_compare(IntPredicate::EQ, ptr_val, zero_i64, "vec_null")
            .expect("eq");
        let start_end = self.builder.get_insert_block().expect("start");
        let check_bb = self.ctx.append_basic_block(function, "vec_check");
        let load_bb = self.ctx.append_basic_block(function, "vec_load");
        let done_bb = self.ctx.append_basic_block(function, "vec_done");
        self.build_branch_weighted(is_null, done_bb, check_bb, false);
        self.builder.position_at_end(check_bb);
        let (_hdr_ptr, norm, ok) =
            self.emit_low_container_bounds_check(ptr_val, idx_val, TALQOR_VECTOR_DEREF_BYTES);
        let check_end = self.builder.get_insert_block().expect("check end");
        self.build_branch_weighted(ok, load_bb, done_bb, true);
        self.builder.position_at_end(load_bb);
        let loaded = self.emit_unchecked_vector_load(ptr_val, norm);
        let load_end = self.builder.get_insert_block().expect("load end");
        self.builder
            .build_unconditional_branch(done_bb)
            .expect("br");
        self.builder.position_at_end(done_bb);
        let phi = self.builder.build_phi(f64t, "vec_res").expect("phi");
        phi.add_incoming(&[
            (&zero_f64, start_end),
            (&zero_f64, check_end),
            (&loaded, load_end),
        ]);
        phi.as_basic_value()
    }

    fn emit_unchecked_vector_load(
        &self,
        ptr_val: IntValue<'ctx>,
        idx_val: IntValue<'ctx>,
    ) -> BasicValueEnum<'ctx> {
        let i64t = self.ctx.i64_type();
        let base_ptr = self.ptr_from_i64(ptr_val, "vec_ptr");
        let data_slot = self.gep_i8(
            base_ptr,
            i64::from(TALQOR_VECTOR_DATA_PTR_OFFSET),
            "vec_data_slot",
        );
        let data_i64 = self
            .build_tbaa_load(i64t.into(), data_slot, self.tbaa.list_hdr, 8, "vec_data")
            .into_int_value();
        let data_ptr = self.ptr_from_i64(data_i64, "vec_data_ptr");
        let byte_off = self
            .builder
            .build_int_mul(
                idx_val,
                i64t.const_int(TALQOR_VECTOR_ELEMENT_BYTES as u64, false),
                "vec_off",
            )
            .expect("mul");
        let elem_ptr = unsafe {
            self.builder
                .build_in_bounds_gep(self.ctx.i8_type(), data_ptr, &[byte_off], "vec_elem_ptr")
                .expect("gep")
        };
        let _ = TALQOR_LIST_I64_ELEMENT_BYTES;
        self.build_tbaa_load(
            self.ctx.f64_type().into(),
            elem_ptr,
            self.tbaa.list_data_f64,
            8,
            "vec_val",
        )
    }

    fn emit_unary_f64_intrinsic(
        &self,
        name: &str,
        x: inkwell::values::FloatValue<'ctx>,
        call_name: &str,
    ) -> BasicValueEnum<'ctx> {
        let f64t = self.ctx.f64_type();
        let intr = Intrinsic::find(name).unwrap_or_else(|| panic!("missing intrinsic {name}"));
        let decl = intr
            .get_declaration(self.module, &[f64t.into()])
            .unwrap_or_else(|| panic!("missing f64 decl for {name}"));
        self.builder
            .build_call(decl, &[x.into()], call_name)
            .expect("call unary f64")
            .try_as_basic_value()
            .left()
            .expect("unary f64 returns f64")
    }

    fn get_or_declare_assume(&self) -> FunctionValue<'ctx> {
        let i1t = self.ctx.bool_type();
        self.module.get_function("llvm.assume").unwrap_or_else(|| {
            let ty = self.ctx.void_type().fn_type(&[i1t.into()], false);
            self.module.add_function("llvm.assume", ty, None)
        })
    }

    fn emit_llvm_assume_deref_align(&self, ptr: PointerValue<'ctx>, deref_bytes: u64) {
        if deref_bytes == 0 {
            return;
        }
        let cur_bb_key = self
            .builder
            .get_insert_block()
            .map(|b| b.as_mut_ptr() as usize)
            .unwrap_or(0);
        let base_key = unsafe {
            let vref = ptr.as_value_ref();
            if !llvm_sys::core::LLVMIsAIntToPtrInst(vref).is_null() {
                llvm_sys::core::LLVMGetOperand(vref, 0) as usize
            } else {
                vref as usize
            }
        };
        let entry_bb_key = self.entry_dominator_bb.get();
        {
            let mut assumed = self.assumed_in_bb.borrow_mut();
            let already_covered = assumed.iter().any(|&(bb, bk, existing)| {
                bk == base_key
                    && existing >= deref_bytes
                    && (bb == cur_bb_key || (entry_bb_key != 0 && bb == entry_bb_key))
            });
            if already_covered {
                return;
            }
            assumed.insert((cur_bb_key, base_key, deref_bytes));
        }
        let i1t = self.ctx.bool_type();
        let i64t = self.ctx.i64_type();
        let assume_fn = self.get_or_declare_assume();
        let fn_ty = assume_fn.get_type();
        let mut call_args = [i1t.const_int(1, false).as_value_ref()];
        let mut deref_args = [
            ptr.as_value_ref(),
            i64t.const_int(deref_bytes, false).as_value_ref(),
        ];
        let mut align_args = [ptr.as_value_ref(), i64t.const_int(8, false).as_value_ref()];
        let deref_tag = b"dereferenceable";
        let align_tag = b"align";
        unsafe {
            let deref_bundle = llvm_sys::core::LLVMCreateOperandBundle(
                deref_tag.as_ptr() as *const c_char,
                deref_tag.len(),
                deref_args.as_mut_ptr(),
                deref_args.len() as c_uint,
            );
            let align_bundle = llvm_sys::core::LLVMCreateOperandBundle(
                align_tag.as_ptr() as *const c_char,
                align_tag.len(),
                align_args.as_mut_ptr(),
                align_args.len() as c_uint,
            );
            let mut bundles = [deref_bundle, align_bundle];
            llvm_sys::core::LLVMBuildCallWithOperandBundles(
                self.builder.as_mut_ptr(),
                fn_ty.as_type_ref(),
                assume_fn.as_value_ref(),
                call_args.as_mut_ptr(),
                call_args.len() as c_uint,
                bundles.as_mut_ptr(),
                bundles.len() as c_uint,
                b"\0".as_ptr() as *const c_char,
            );
            llvm_sys::core::LLVMDisposeOperandBundle(deref_bundle);
            llvm_sys::core::LLVMDisposeOperandBundle(align_bundle);
        }
    }

    fn emit_llvm_trap(&self) {
        let trap_fn = self.module.get_function("llvm.trap").unwrap_or_else(|| {
            self.module
                .add_function("llvm.trap", self.ctx.void_type().fn_type(&[], false), None)
        });
        self.builder.build_call(trap_fn, &[], "").expect("trap");
        self.builder.build_unreachable().expect("unreachable");
    }

    fn emit_llvm_nonnull_trap_guard(&self, base_val: IntValue<'ctx>) {
        let function = self.current_function();
        let is_null = self
            .builder
            .build_int_compare(
                IntPredicate::EQ,
                base_val,
                self.ctx.i64_type().const_zero(),
                "is_null",
            )
            .expect("eq");
        let trap_bb = self.ctx.append_basic_block(function, "null_trap");
        let ok_bb = self.ctx.append_basic_block(function, "nonnull");
        self.build_branch_weighted(is_null, trap_bb, ok_bb, false);
        self.builder.position_at_end(trap_bb);
        self.emit_llvm_trap();
        self.builder.position_at_end(ok_bb);
    }

    fn build_branch_weighted(
        &self,
        cond: IntValue<'ctx>,
        then_bb: BasicBlock<'ctx>,
        else_bb: BasicBlock<'ctx>,
        then_likely: bool,
    ) {
        let br = self
            .builder
            .build_conditional_branch(cond, then_bb, else_bb)
            .expect("br");
        let md = if then_likely {
            self.branch_likely_md
        } else {
            self.branch_unlikely_md
        };
        let _ = br.set_metadata(md, self.prof_kind_id);
    }

    fn emit_llvm_expect_false(&self, cond: IntValue<'ctx>, name: &str) -> IntValue<'ctx> {
        let i1t = self.ctx.bool_type();
        let expect_fn = self.module.get_function("llvm.expect.i1").unwrap_or_else(|| {
            let ty = i1t.fn_type(&[i1t.into(), i1t.into()], false);
            self.module.add_function("llvm.expect.i1", ty, None)
        });
        self.builder
            .build_call(expect_fn, &[cond.into(), i1t.const_zero().into()], name)
            .expect("expect")
            .try_as_basic_value()
            .left()
            .expect("expect i1")
            .into_int_value()
    }

    fn icmp_to_i64(
        &self,
        pred: IntPredicate,
        l: IntValue<'ctx>,
        r: IntValue<'ctx>,
    ) -> BasicValueEnum<'ctx> {
        let c = self.builder.build_int_compare(pred, l, r, "icmp").expect("icmp");
        self.builder
            .build_int_z_extend(c, self.ctx.i64_type(), "zext")
            .expect("zext")
            .into()
    }

    fn fcmp_to_i64(
        &self,
        pred: FloatPredicate,
        l: inkwell::values::FloatValue<'ctx>,
        r: inkwell::values::FloatValue<'ctx>,
    ) -> BasicValueEnum<'ctx> {
        let c = self
            .builder
            .build_float_compare(pred, l, r, "fcmp")
            .expect("fcmp");
        self.builder
            .build_int_z_extend(c, self.ctx.i64_type(), "zext")
            .expect("zext")
            .into()
    }

    fn build_tbaa_load(
        &self,
        ty: BasicTypeEnum<'ctx>,
        ptr: PointerValue<'ctx>,
        tbaa_tag: MetadataValue<'ctx>,
        align: u32,
        name: &str,
    ) -> BasicValueEnum<'ctx> {
        let val = self.builder.build_load(ty, ptr, name).expect("tbaa load");
        if let Some(inst) = val.as_instruction_value() {
            let _ = inst.set_alignment(align);
            inst.set_metadata(tbaa_tag, self.tbaa.kind_id)
                .expect("load tbaa");
        }
        val
    }

    fn build_tbaa_store<V: BasicValue<'ctx>>(
        &self,
        ptr: PointerValue<'ctx>,
        val: V,
        tbaa_tag: MetadataValue<'ctx>,
        align: u32,
    ) {
        let inst = self.builder.build_store(ptr, val).expect("tbaa store");
        let _ = inst.set_alignment(align);
        inst.set_metadata(tbaa_tag, self.tbaa.kind_id)
            .expect("store tbaa");
    }

    fn emit_null_guarded_class_deref_assume(&self, val: IntValue<'ctx>, deref_bytes: u64) {
        let i64t = self.ctx.i64_type();
        let p0 = self.ptr_from_i64(val, "obj_deref_ptr");
        self.known_ptr_for_i64
            .borrow_mut()
            .insert(val.as_value_ref() as usize, p0);
        let function = self.current_function();
        let is_nonnull = self
            .builder
            .build_int_compare(IntPredicate::NE, val, i64t.const_zero(), "obj_deref_nz")
            .expect("ne");
        let ok_bb = self.ctx.append_basic_block(function, "obj_deref_ok");
        let done_bb = self.ctx.append_basic_block(function, "obj_deref_done");
        self.build_branch_weighted(is_nonnull, ok_bb, done_bb, true);
        self.builder.position_at_end(ok_bb);
        self.emit_llvm_assume_deref_align(p0, deref_bytes);
        self.builder
            .build_unconditional_branch(done_bb)
            .expect("br");
        self.builder.position_at_end(done_bb);
    }

    fn ptr_from_i64(&self, val: IntValue<'ctx>, name: &str) -> PointerValue<'ctx> {
        if let Some(&cached) = self
            .known_ptr_for_i64
            .borrow()
            .get(&(val.as_value_ref() as usize))
        {
            return cached;
        }
        self.builder
            .build_int_to_ptr(val, self.ctx.ptr_type(AddressSpace::default()), name)
            .expect("inttoptr")
    }

    fn gep_i8(&self, base_ptr: PointerValue<'ctx>, byte_offset: i64, name: &str) -> PointerValue<'ctx> {
        let off = self.ctx.i64_type().const_int(byte_offset as u64, true);
        unsafe {
            self.builder
                .build_in_bounds_gep(self.ctx.i8_type(), base_ptr, &[off], name)
                .expect("gep i8")
        }
    }

    fn type_meta_addr(&self, global: GlobalValue<'ctx>) -> IntValue<'ctx> {
        self.builder
            .build_ptr_to_int(global.as_pointer_value(), self.ctx.i64_type(), "meta_addr")
            .expect("meta ptrtoint")
    }

    fn current_function(&self) -> FunctionValue<'ctx> {
        self.builder
            .get_insert_block()
            .expect("current block")
            .get_parent()
            .expect("current function")
    }

    fn call_rt(
        &self,
        name: &str,
        args: &[BasicMetadataValueEnum<'ctx>],
        is_void: bool,
    ) -> BasicValueEnum<'ctx> {
        let fv = self.runtime_funcs[name];
        let call_name = if is_void { "" } else { name };
        let site = self.builder.build_call(fv, args, call_name).expect("call_rt");
        if is_void {
            self.ctx.i64_type().const_zero().as_basic_value_enum()
        } else {
            site.try_as_basic_value()
                .left()
                .unwrap_or_else(|| self.ctx.i64_type().const_zero().as_basic_value_enum())
        }
    }
}

// ---------------------------------------------------------------------------
// Free Helpers: Types, Coercions, Provenance & RPO
// ---------------------------------------------------------------------------

const fn slot_align(byte_offset: i64) -> u32 {
    if byte_offset.rem_euclid(8) == 0 {
        8
    } else {
        1
    }
}

/// Greatest fixed-point over `low_mod.functions` identifying functions that can never resize,
/// reallocate, or free any live `TalqorList` (including across direct calls/recursion).
fn collect_list_layout_preserving_funcs(low_mod: &LowModule) -> HashSet<String> {
    let mut preserving: HashSet<String> = low_mod
        .functions
        .iter()
        .map(|f| f.name.clone())
        .collect();
    loop {
        let mut changed = false;
        for func in &low_mod.functions {
            if !preserving.contains(&func.name) {
                continue;
            }
            let ok = func.blocks.iter().all(|b| {
                b.instructions
                    .iter()
                    .all(|inst| low_op_preserves_tlist_layout(&inst.op, &preserving))
            });
            if !ok {
                preserving.remove(&func.name);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    preserving
}

/// Returns `true` iff `op` cannot resize, reallocate, or free any live `TalqorList` backing
/// buffer, so dominating `checked_tlist_slots` / `data_ptr` / `len` caches stay valid.
fn low_op_preserves_tlist_layout(op: &LowOp, preserving_funcs: &HashSet<String>) -> bool {
    match op {
        LowOp::Copy(_)
        | LowOp::Binary { .. }
        | LowOp::Unary { .. }
        | LowOp::Load { .. }
        | LowOp::Store { .. }
        | LowOp::Guard { .. }
        | LowOp::Assume { .. }
        | LowOp::StackSlotAddr { .. }
        | LowOp::FunctionAddress(_)
        | LowOp::StringLiteral(_)
        | LowOp::ImmortalStringLiteral(_)
        | LowOp::ListLoadUnchecked { .. }
        | LowOp::VectorLoadUnchecked { .. }
        | LowOp::BufferLoadUnchecked { .. } => true,
        LowOp::ArcRelease { tag, .. } => {
            *tag == runtime::TAG_STRING || *tag == runtime::TAG_VECTOR
        }
        LowOp::Call {
            callee: LowCallee::Direct(name),
            ..
        } => preserving_funcs.contains(name.as_str()),
        LowOp::Call {
            callee: LowCallee::Runtime(name),
            args,
            ..
        } => match name.as_str() {
            "talqor_intrinsic_mem_load_i64"
            | "talqor_intrinsic_mem_load_f64"
            | "talqor_intrinsic_mem_store_i64"
            | "talqor_intrinsic_mem_store_f64"
            | "talqor_intrinsic_obj_load_ptr"
            | "talqor_intrinsic_typed_list_load_i64"
            | "talqor_intrinsic_typed_list_load_f64"
            | "talqor_intrinsic_typed_list_load_ptr"
            | "talqor_intrinsic_typed_list_store_i64"
            | "talqor_intrinsic_typed_list_store_f64"
            | "talqor_intrinsic_list_len_known"
            | "talqor_list_len"
            | "talqor_intrinsic_ptr_offset"
            | "talqor_arc_retain"
            | "talqor_raise"
            | "talqor_has_exception"
            | "talqor_get_exception"
            | "talqor_clear_exception"
            | "talqor_null_obj_error"
            | "talqor_sscc_record_witness"
            | "talqor_sscc_record_witness_site"
            | "talqor_sscc_record_witness_deferred"
            | "talqor_sscc_hazard_shadow_probe" => true,
            "talqor_arc_release" => args
                .first()
                .and_then(const_int_low)
                .is_some_and(|tag| tag == runtime::TAG_STRING || tag == runtime::TAG_VECTOR),
            "talqor_intrinsic_obj_store_ptr" | "talqor_intrinsic_typed_list_store_ptr" => args
                .get(2)
                .and_then(const_int_low)
                .is_some_and(|tag| {
                    tag != runtime::TAG_LIST
                        && tag != runtime::TAG_UNKNOWN_ANY
                        && tag != runtime::TAG_UNKNOWN_ANY_CONSUME
                }),
            _ => false,
        },
        _ => false,
    }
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

fn direct_slot_ptr_for<'ctx>(
    op: &LowOperand,
    direct_slot_of: &HashMap<LowValueId, u32>,
    slot_ptrs: &HashMap<u32, (PointerValue<'ctx>, LowStackSlot)>,
) -> Option<(PointerValue<'ctx>, LowStackSlot)> {
    let LowOperandKind::Value(vid) = op.kind else {
        return None;
    };
    let sid = direct_slot_of.get(&vid)?;
    slot_ptrs.get(sid).copied()
}

fn low_ty_to_llvm_basic<'ctx>(ctx: &'ctx Context, ty: LowType) -> BasicTypeEnum<'ctx> {
    match ty {
        LowType::Scalar(LowScalarType::F64) => ctx.f64_type().into(),
        _ => ctx.i64_type().into(),
    }
}

fn low_ty_to_llvm_meta<'ctx>(ctx: &'ctx Context, ty: LowType) -> BasicMetadataTypeEnum<'ctx> {
    match ty {
        LowType::Scalar(LowScalarType::F64) => BasicMetadataTypeEnum::FloatType(ctx.f64_type()),
        _ => BasicMetadataTypeEnum::IntType(ctx.i64_type()),
    }
}

fn fn_type_for_low<'ctx>(
    ctx: &'ctx Context,
    params: &[BasicMetadataTypeEnum<'ctx>],
    ret_ty: LowType,
) -> FunctionType<'ctx> {
    match ret_ty {
        LowType::Void => ctx.void_type().fn_type(params, false),
        LowType::Scalar(LowScalarType::F64) => ctx.f64_type().fn_type(params, false),
        _ => ctx.i64_type().fn_type(params, false),
    }
}

fn tykind_to_llvm_meta<'ctx>(ctx: &'ctx Context, ty: &TyKind) -> BasicMetadataTypeEnum<'ctx> {
    match ty {
        TyKind::Float64 => BasicMetadataTypeEnum::FloatType(ctx.f64_type()),
        _ => BasicMetadataTypeEnum::IntType(ctx.i64_type()),
    }
}

fn fn_type_for_tykind<'ctx>(
    ctx: &'ctx Context,
    params: &[BasicMetadataTypeEnum<'ctx>],
    ret_ty: &TyKind,
) -> FunctionType<'ctx> {
    match ret_ty {
        TyKind::Void => ctx.void_type().fn_type(params, false),
        TyKind::Float64 => ctx.f64_type().fn_type(params, false),
        _ => ctx.i64_type().fn_type(params, false),
    }
}

fn zero_for_low_ty<'ctx>(ctx: &'ctx Context, ty: LowType) -> BasicValueEnum<'ctx> {
    match ty {
        LowType::Scalar(LowScalarType::F64) => ctx.f64_type().const_zero().as_basic_value_enum(),
        _ => ctx.i64_type().const_zero().as_basic_value_enum(),
    }
}

fn coerce_basic<'ctx>(
    builder: &Builder<'ctx>,
    val: BasicValueEnum<'ctx>,
    expected: BasicTypeEnum<'ctx>,
) -> BasicValueEnum<'ctx> {
    let actual = val.get_type();
    if actual == expected {
        return val;
    }
    match (actual, expected) {
        (BasicTypeEnum::IntType(_), BasicTypeEnum::FloatType(ft)) => {
            builder.build_bit_cast(val, ft, "i2f").expect("bitcast i2f")
        }
        (BasicTypeEnum::FloatType(_), BasicTypeEnum::IntType(it)) => {
            builder.build_bit_cast(val, it, "f2i").expect("bitcast f2i")
        }
        (BasicTypeEnum::PointerType(_), BasicTypeEnum::IntType(it)) => builder
            .build_ptr_to_int(val.into_pointer_value(), it, "struct_slot_addr")
            .expect("ptrtoint")
            .as_basic_value_enum(),
        _ => val,
    }
}

fn concrete_class_deref_bytes(
    ty: &TyKind,
    layouts: &BTreeMap<String, MirTypeLayout>,
) -> Option<u64> {
    let (TyKind::Class(name) | TyKind::Enum(name)) = ty.non_null() else {
        return None;
    };
    let layout = layouts.get(name)?;
    if layout.is_structure {
        return None;
    }
    let bytes = layout.byte_size.max(runtime::TALQOR_OBJ_HEADER_BYTES) as u64;
    (bytes >= runtime::TALQOR_OBJ_HEADER_BYTES as u64).then_some(bytes)
}

fn llvm_promoted_ptr_deref_bytes(
    ty: &TyKind,
    layouts: &BTreeMap<String, MirTypeLayout>,
) -> Option<u64> {
    match ty {
        TyKind::Class(name) | TyKind::Enum(name) => {
            let layout = layouts.get(name)?;
            if layout.is_structure {
                None
            } else {
                Some(layout.byte_size.max(runtime::TALQOR_OBJ_HEADER_BYTES) as u64)
            }
        }
        TyKind::Nullable(inner) => match inner.non_null() {
            TyKind::Class(name) | TyKind::Enum(name) => {
                let layout = layouts.get(name)?;
                if layout.is_structure {
                    Some((runtime::TALQOR_OBJ_HEADER_BYTES + layout.num_slots * 8) as u64)
                } else {
                    Some(layout.byte_size.max(runtime::TALQOR_OBJ_HEADER_BYTES) as u64)
                }
            }
            TyKind::List(_) => Some(TALQOR_LIST_DEREF_BYTES),
            TyKind::Object => Some(runtime::TALQOR_OBJ_HEADER_BYTES as u64),
            _ => None,
        },
        TyKind::List(_) => Some(TALQOR_LIST_DEREF_BYTES),
        TyKind::Object => Some(runtime::TALQOR_OBJ_HEADER_BYTES as u64),
        _ => None,
    }
}

fn is_non_heap_base_operand_low(
    op: &LowOperand,
    non_heap_base_values: &HashSet<LowValueId>,
) -> bool {
    if matches!(
        op.ty,
        crate::mir::low::LowType::Pointer(
            crate::mir::low::LowPointerKind::StructSlot | crate::mir::low::LowPointerKind::Weak
        )
    ) {
        return true;
    }
    matches!(op.kind, LowOperandKind::Value(vid) if non_heap_base_values.contains(&vid))
}

fn heap_base_deref_bytes_low(
    func: &LowFunction,
    base_op: &LowOperand,
    low_mod: &LowModule,
    direct_slot_of: &HashMap<LowValueId, u32>,
    ptr_offset_values: &HashSet<LowValueId>,
) -> Option<u64> {
    if is_non_heap_base_operand_low(base_op, ptr_offset_values) {
        return None;
    }
    let LowOperandKind::Value(vid) = base_op.kind else {
        return None;
    };
    if direct_slot_of.contains_key(&vid) {
        return None;
    }
    let ty = func.source_value_types.get(vid as usize)?;
    llvm_promoted_ptr_deref_bytes(ty, &low_mod.type_layouts)
}

fn collect_direct_stack_slot_values(func: &LowFunction) -> HashMap<LowValueId, u32> {
    let mut direct = HashMap::new();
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
                    if let Some(&sid) = direct.get(&src) {
                        if direct.insert(inst.result, sid).is_none() {
                            changed = true;
                        }
                    }
                }
            }
        }
    }
    direct
}

fn compute_low_idoms(
    num_blocks: usize,
    rpo_indices: &[usize],
    block_preds: &[Vec<usize>],
) -> Vec<Option<usize>> {
    let mut idom: Vec<Option<usize>> = vec![None; num_blocks];
    if rpo_indices.is_empty() {
        return idom;
    }
    let mut rpo_pos: Vec<usize> = vec![usize::MAX; num_blocks];
    for (pos, &b) in rpo_indices.iter().enumerate() {
        rpo_pos[b] = pos;
    }
    let entry = rpo_indices[0];
    idom[entry] = Some(entry);

    let intersect = |mut a: usize, mut b: usize, idom: &[Option<usize>]| -> usize {
        while a != b {
            while rpo_pos[a] > rpo_pos[b] {
                a = idom[a].expect("visited rpo ancestor");
            }
            while rpo_pos[b] > rpo_pos[a] {
                b = idom[b].expect("visited rpo ancestor");
            }
        }
        a
    };

    let mut changed = true;
    while changed {
        changed = false;
        for &b in &rpo_indices[1..] {
            let mut new_idom: Option<usize> = None;
            for &p in &block_preds[b] {
                if idom[p].is_some() {
                    new_idom = Some(match new_idom {
                        None => p,
                        Some(cur) => intersect(p, cur, &idom),
                    });
                }
            }
            if new_idom.is_some() && idom[b] != new_idom {
                idom[b] = new_idom;
                changed = true;
            }
        }
    }
    idom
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
