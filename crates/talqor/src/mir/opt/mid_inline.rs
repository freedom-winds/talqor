//! Module-level MidMIR inliner supporting small non-recursive helpers and
//! fixed-layout `class` / `struct` / `list[T]` methods with multiple returns
//! and pointer returns (Milestone 3B Track 1).
//!
//! Incorporates all `#43` §2 locks:
//! - Clones ALL callee locals (including parameters `0..num_params`) into fresh
//!   `caller.source_locals` slots and marks them in `caller_moved_locals`.
//! - Emits explicit `talqor_arc_release(tag, cur_val)` on every cloned return
//!   block for every callee local `lid` (incl. `0..num_params`) with
//!   `!callee_moved_locals.contains(&lid)` and `Some(lid) != returned_source_local`.
//! - Re-zeros non-`Void` callee `ZeroInit` locals via explicit `Use(typed_zero)`
//!   at the cloned entry block so inlining inside a loop never carries stale values;
//!   never emits `Use(typed_zero)` for `TyKind::Void`.
//! - Skips `sret` callees, callees with `StructStackAlloc` whose layout has
//!   `!META_NO_ARC_SLOTS` / `DynamicAny`, and `StructStackAlloc` callees called
//!   from inside a natural loop (preventing unbounded stack growth, ADR 0014 §4.2).

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::hir::TyKind;
use crate::mir::mid::{
    MidAliasClass, MidBlock, MidBlockParam, MidEffectKind, MidFunction, MidInstruction,
    MidMemoryOp, MidOperand, MidOperandKind, MidRValue, MidTerminator, MidValue,
    MidValueDefinition, MidValueId,
};
use crate::mir::{BlockId, LocalId, MirLocal, MirTypeLayout};

use super::mid_opt::{
    discover_natural_loops, for_each_rvalue_operand_mut, prune_unreachable_blocks,
    rebuild_tables_and_effects, terminator_successors, typed_zero_operand, MidCfg, MidDomTree,
    MidModule,
};

const MAX_INLINE_INSTS: usize = 48;
const MAX_SINGLE_CALLSITE_INSTS: usize = 64;
const MAX_INLINE_BLOCKS: usize = 14;
const MAX_SINGLE_CALLSITE_BLOCKS: usize = 18;
const MODULE_INLINE_BUDGET: usize = 384;
const MAX_INLINE_DEPTH: usize = 4;
const MAX_INLINES_PER_CALLER: usize = 16;

fn find_recursive_functions(
    functions: &[MidFunction],
    type_layouts: &BTreeMap<String, MirTypeLayout>,
) -> BTreeSet<String> {
    let names: HashSet<&str> = functions.iter().map(|f| f.name.as_str()).collect();
    let subclasses = super::devirt::build_subclass_map(type_layouts);
    let mut edges = HashMap::<&str, Vec<&str>>::new();
    for f in functions {
        let mut out = Vec::new();
        for b in &f.blocks {
            for inst in &b.instructions {
                match &inst.rvalue {
                    MidRValue::Call { func, .. } => {
                        if let Some(&target) = names.get(func.as_str()) {
                            out.push(target);
                        }
                    }
                    MidRValue::VirtualCall {
                        base_class,
                        vtable_slot,
                        ..
                    } => {
                        for cls in super::devirt::transitive_subclasses(base_class, &subclasses) {
                            if let Some(slot) = type_layouts
                                .get(&cls)
                                .and_then(|l| l.vtable_slots.get(*vtable_slot))
                            {
                                if let Some(&target) = names.get(slot.target_func.as_str()) {
                                    out.push(target);
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        edges.insert(f.name.as_str(), out);
    }
    let mut recursive = BTreeSet::new();
    for f in functions {
        let start = f.name.as_str();
        let mut stack = edges.get(start).cloned().unwrap_or_default();
        let mut seen = HashSet::new();
        while let Some(cur) = stack.pop() {
            if cur == start {
                recursive.insert(start.to_string());
                break;
            }
            if seen.insert(cur) {
                if let Some(nexts) = edges.get(cur) {
                    stack.extend(nexts.iter().copied());
                }
            }
        }
    }
    recursive
}

fn is_value_struct_ty(ty: &TyKind, layouts: &BTreeMap<String, MirTypeLayout>) -> bool {
    // Do NOT strip `Nullable`: `Struct?` is heap-boxed and requires ARC release.
    matches!(ty, TyKind::Class(name) if layouts.get(name).is_some_and(|l| l.is_structure))
}

fn callee_stack_addr_locals(
    callee: &MidFunction,
    layouts: &BTreeMap<String, MirTypeLayout>,
) -> HashSet<LocalId> {
    let mut stack_locals: HashSet<LocalId> = callee
        .source_locals
        .iter()
        .filter(|l| is_value_struct_ty(&l.ty, layouts))
        .map(|l| l.id)
        .collect();
    let mut stack_vals: HashSet<MidValueId> = callee
        .values
        .iter()
        .filter(|v| {
            is_value_struct_ty(&v.ty, layouts)
                || v.source_local.is_some_and(|lid| stack_locals.contains(&lid))
        })
        .map(|v| v.id)
        .collect();
    let mut changed = true;
    while changed {
        changed = false;
        for b in &callee.blocks {
            for p in &b.params {
                let any_stack = p.incoming.iter().any(|(_, op)| {
                    matches!(op.kind, MidOperandKind::Value(id) if stack_vals.contains(&id))
                });
                if any_stack {
                    changed |= stack_vals.insert(p.value);
                    changed |= stack_locals.insert(p.source_local);
                }
            }
            for inst in &b.instructions {
                if let MidRValue::Use(MidOperand {
                    kind: MidOperandKind::Value(src),
                    ..
                }) = &inst.rvalue
                {
                    if stack_vals.contains(src) {
                        changed |= stack_vals.insert(inst.result);
                        changed |= stack_locals.insert(inst.source_local);
                    }
                }
            }
        }
    }
    stack_locals
}

fn is_sret_function(func: &MidFunction, layouts: &BTreeMap<String, MirTypeLayout>) -> bool {
    if let TyKind::Class(name) = &func.sig.return_ty {
        if layouts.get(name).is_some_and(|l| l.is_structure) {
            return true;
        }
    }
    func.source_locals.iter().any(|l| l.name == "__sret")
}

fn is_inline_eligible(
    callee: &MidFunction,
    recursive: &BTreeSet<String>,
    async_ctors: &HashSet<String>,
    layouts: &BTreeMap<String, MirTypeLayout>,
    max_insts: usize,
    max_blocks: usize,
) -> bool {
    if callee.name == "__talqor_main"
        || callee.is_closure_body
        || callee.is_async_resume
        || recursive.contains(&callee.name)
        || async_ctors.contains(&callee.name)
        || is_sret_function(callee, layouts)
    {
        return false;
    }
    let inst_count: usize = callee.blocks.iter().map(|b| b.instructions.len()).sum();
    if inst_count == 0 || inst_count > max_insts || callee.blocks.len() > max_blocks {
        return false;
    }
    if callee.sig.return_ty == TyKind::Any || callee.sig.params.iter().any(|t| *t == TyKind::Any) {
        return false;
    }
    for local in &callee.source_locals {
        if local.ty == TyKind::Any {
            return false;
        }
        if let TyKind::Class(name) = &local.ty {
            if let Some(layout) = layouts.get(name) {
                if layout.is_structure && layout.has_arc_or_dynamic_slots() {
                    return false;
                }
            }
        }
    }
    // Skip callees containing `talqor_intrinsic_struct_stack_alloc` in 3B:
    // args are `[slot_id, type_id, byte_size]` (`codegen/mod.rs:2563`), so inlining
    // would require `slot_id` remapping + avoiding prologue `Use(ConstInt(0))` before
    // `StructStackAlloc` (deferred to 3C `LowStackSlot`, `#60` §6 / `#62` #1).
    for b in &callee.blocks {
        for inst in &b.instructions {
            if matches!(
                &inst.rvalue,
                MidRValue::RuntimeCall { func, .. }
                    if func == "talqor_intrinsic_struct_stack_alloc"
            ) {
                return false;
            }
        }
    }
    true
}

fn inline_ty_compatible(
    from: &TyKind,
    to: &TyKind,
    layouts: &BTreeMap<String, MirTypeLayout>,
) -> bool {
    if from == to {
        return true;
    }
    if *from == TyKind::Any || *to == TyKind::Any || *from == TyKind::Void || *to == TyKind::Void {
        return false;
    }
    if from.is_nullable() && !to.is_nullable() {
        return false;
    }
    let from_inner = from.non_null();
    let to_inner = to.non_null();
    // Never cross distinct nominal classes or unboxed `Struct` vs boxed `Struct?` / `Object`.
    if is_value_struct_ty(from_inner, layouts) || is_value_struct_ty(to_inner, layouts) {
        return from_inner == to_inner && from.is_nullable() == to.is_nullable();
    }
    from_inner == to_inner && !from.is_nullable() && to.is_nullable()
}

fn callsite_compatible(
    callee: &MidFunction,
    args: &[MidOperand],
    dst_ty: &TyKind,
    layouts: &BTreeMap<String, MirTypeLayout>,
) -> bool {
    if args.len() != callee.sig.params.len() {
        return false;
    }
    for (arg, param_ty) in args.iter().zip(&callee.sig.params) {
        if arg.ty == TyKind::Any || arg.ty == TyKind::Void || *param_ty == TyKind::Any {
            return false;
        }
        let null_ok = matches!(arg.kind, MidOperandKind::ConstInt(0))
            && !is_value_struct_ty(param_ty, layouts)
            && (param_ty.is_nullable() || param_ty.is_pointer());
        if !null_ok && !inline_ty_compatible(&arg.ty, param_ty, layouts) {
            return false;
        }
    }
    match &callee.sig.return_ty {
        TyKind::Void => matches!(dst_ty, TyKind::Void | TyKind::Int64 | TyKind::None),
        ret => inline_ty_compatible(ret, dst_ty, layouts),
    }
}

/// Compute the active SSA value of each callee `source_local` at the terminator
/// of every callee block via dominator-tree walk (exact mirror of `MidBuilder`).
fn active_locals_at_block_ends(callee: &MidFunction) -> Vec<Vec<MidValueId>> {
    let cfg = MidCfg::compute(callee);
    let dom = MidDomTree::compute(&cfg);
    let num_locals = callee.source_locals.len();
    let mut stacks = vec![Vec::<MidValueId>::new(); num_locals];
    for val in &callee.values {
        if matches!(
            val.definition,
            MidValueDefinition::Parameter { .. } | MidValueDefinition::ZeroInit
        ) {
            if let Some(lid) = val.source_local {
                if (lid as usize) < num_locals && stacks[lid as usize].is_empty() {
                    stacks[lid as usize].push(val.id);
                }
            }
        }
    }
    let mut out = vec![Vec::new(); callee.blocks.len()];
    fn dfs(
        callee: &MidFunction,
        dom: &MidDomTree,
        b_id: BlockId,
        stacks: &mut [Vec<MidValueId>],
        out: &mut [Vec<MidValueId>],
    ) {
        let mut pushed = Vec::new();
        let block = &callee.blocks[b_id as usize];
        for p in &block.params {
            stacks[p.source_local as usize].push(p.value);
            pushed.push(p.source_local);
        }
        for inst in &block.instructions {
            stacks[inst.source_local as usize].push(inst.result);
            pushed.push(inst.source_local);
        }
        out[b_id as usize] = stacks.iter().map(|s| *s.last().unwrap_or(&0)).collect();
        for &child in &dom.children[b_id as usize] {
            dfs(callee, dom, child, stacks, out);
        }
        for lid in pushed.into_iter().rev() {
            stacks[lid as usize].pop();
        }
    }
    if !callee.blocks.is_empty() {
        dfs(callee, &dom, 0, &mut stacks, &mut out);
    }
    out
}

/// Returns `true` iff `callee`'s entry block still executes an explicit
/// `talqor_arc_retain` on a non-moved, non-value-struct parameter (i.e. neither
/// borrowed-elided by `ArcCleanupPass` nor `Move`-promoted by `MidArcOptPass` T1).
fn has_unelided_entry_param_retain(
    callee: &MidFunction,
    callee_moved: &HashSet<LocalId>,
    layouts: &BTreeMap<String, MirTypeLayout>,
) -> bool {
    let Some(entry) = callee.blocks.first() else {
        return false;
    };
    for inst in &entry.instructions {
        let MidRValue::RuntimeCall { func, args, .. } = &inst.rvalue else {
            continue;
        };
        if func != "talqor_arc_retain" || args.len() < 2 {
            continue;
        }
        let MidOperandKind::Value(vid) = args[1].kind else {
            continue;
        };
        if let Some(MidValueDefinition::Parameter { index }) =
            callee.values.get(vid as usize).map(|v| v.definition)
        {
            if !callee_moved.contains(&(index as LocalId))
                && callee
                    .sig
                    .params
                    .get(index)
                    .is_some_and(|ty| !is_value_struct_ty(ty, layouts))
            {
                return true;
            }
        }
    }
    false
}

/// Returns `true` iff `vid` in `callee` is statically known to hold zero/null (`ZeroInit`
/// or `Use(ConstInt(0))`, following a bounded chain of `Use` copies).
fn is_zero_mid_value(callee: &MidFunction, mut vid: MidValueId) -> bool {
    for _ in 0..16 {
        let Some(vmeta) = callee.values.get(vid as usize) else {
            return false;
        };
        match vmeta.definition {
            MidValueDefinition::ZeroInit => return true,
            MidValueDefinition::Instruction { block, index } => {
                let Some(inst) = callee
                    .blocks
                    .get(block as usize)
                    .and_then(|b| b.instructions.get(index))
                else {
                    return false;
                };
                match &inst.rvalue {
                    MidRValue::Use(MidOperand {
                        kind: MidOperandKind::ConstInt(0),
                        ..
                    }) => return true,
                    MidRValue::Use(MidOperand {
                        kind: MidOperandKind::Value(src),
                        ..
                    }) => vid = *src,
                    _ => return false,
                }
            }
            MidValueDefinition::Parameter { .. } | MidValueDefinition::BlockParam { .. } => {
                return false;
            }
        }
    }
    false
}

/// Inline small non-recursive helpers across `module`. Returns per-function `changed` flags.
pub fn run_mid_inliner(module: &mut MidModule) -> Vec<bool> {
    let n = module.functions.len();
    let mut changed = vec![false; n];
    let mut depths = vec![0usize; n];
    let mut inlines_per_caller = vec![0usize; n];
    let mut rejected = HashSet::<(usize, BlockId, usize)>::new();
    let mut budget = MODULE_INLINE_BUDGET;
    let async_ctors: HashSet<String> = module
        .functions
        .iter()
        .filter_map(|f| f.name.strip_suffix("__resume").map(str::to_string))
        .collect();

    while budget > 0 {
        let recursive = find_recursive_functions(&module.functions, &module.type_layouts);
        let name_to_idx: HashMap<String, usize> = module
            .functions
            .iter()
            .enumerate()
            .map(|(i, f)| (f.name.clone(), i))
            .collect();

        let mut direct_call_counts: HashMap<String, usize> = HashMap::new();
        let mut addr_taken: HashSet<String> = HashSet::new();
        for layout in module.type_layouts.values() {
            for slot in &layout.vtable_slots {
                addr_taken.insert(slot.target_func.clone());
            }
        }
        for f in &module.functions {
            for b in &f.blocks {
                for inst in &b.instructions {
                    match &inst.rvalue {
                        MidRValue::Call { func, .. } => {
                            *direct_call_counts.entry(func.clone()).or_insert(0) += 1;
                        }
                        MidRValue::FuncAddr(name) => {
                            addr_taken.insert(name.clone());
                        }
                        _ => {}
                    }
                }
            }
        }

        // (priority_tier, cost, caller, blk, inst, callee)
        let mut best: Option<(usize, usize, usize, BlockId, usize, usize)> = None;
        for caller_idx in 0..n {
            if depths[caller_idx] >= MAX_INLINE_DEPTH
                || inlines_per_caller[caller_idx] >= MAX_INLINES_PER_CALLER
            {
                continue;
            }
            let caller = &module.functions[caller_idx];
            let mut loop_blocks: Option<HashSet<BlockId>> = None;

            for block in &caller.blocks {
                for (i_idx, inst) in block.instructions.iter().enumerate() {
                    if rejected.contains(&(caller_idx, block.id, i_idx)) {
                        continue;
                    }
                    let MidRValue::Call { func, args, .. } = &inst.rvalue else {
                        continue;
                    };
                    let Some(&callee_idx) = name_to_idx.get(func) else {
                        continue;
                    };
                    if callee_idx == caller_idx {
                        continue;
                    }
                    if depths[callee_idx] + 1 > MAX_INLINE_DEPTH {
                        continue;
                    }
                    let callee = &module.functions[callee_idx];
                    let is_single_callsite = direct_call_counts.get(func).copied() == Some(1)
                        && !addr_taken.contains(func);
                    let (max_insts, max_blocks) = if is_single_callsite {
                        (MAX_SINGLE_CALLSITE_INSTS, MAX_SINGLE_CALLSITE_BLOCKS)
                    } else {
                        (MAX_INLINE_INSTS, MAX_INLINE_BLOCKS)
                    };
                    if !is_inline_eligible(
                        callee,
                        &recursive,
                        &async_ctors,
                        &module.type_layouts,
                        max_insts,
                        max_blocks,
                    ) {
                        continue;
                    }
                    if !callsite_compatible(callee, args, &inst.ty, &module.type_layouts) {
                        continue;
                    }
                    let in_loop = loop_blocks
                        .get_or_insert_with(|| {
                            let cfg = MidCfg::compute(caller);
                            let dom = MidDomTree::compute(&cfg);
                            discover_natural_loops(&cfg, &dom)
                                .into_iter()
                                .flat_map(|lp| lp.body)
                                .collect()
                        })
                        .contains(&block.id);
                    if in_loop
                        && has_unelided_entry_param_retain(
                            callee,
                            &module.moved_locals[callee_idx],
                            &module.type_layouts,
                        )
                    {
                        continue;
                    }
                    let cost: usize = callee.blocks.iter().map(|b| b.instructions.len()).sum();
                    if cost > budget {
                        continue;
                    }
                    let tier = if in_loop || is_single_callsite { 0 } else { 1 };
                    if best.is_none_or(|b| (tier, cost) < (b.0, b.1)) {
                        best = Some((tier, cost, caller_idx, block.id, i_idx, callee_idx));
                    }
                }
            }
        }

        let Some((_, cost, caller_idx, call_block, call_idx, callee_idx)) = best else {
            break;
        };
        let callee_snapshot = module.functions[callee_idx].clone();
        let callee_moved = module.moved_locals[callee_idx].clone();
        let caller_snapshot = module.functions[caller_idx].clone();
        let caller_moved_snapshot = module.moved_locals[caller_idx].clone();

        if inline_callsite(
            &mut module.functions[caller_idx],
            &mut module.moved_locals[caller_idx],
            call_block,
            call_idx,
            &callee_snapshot,
            &callee_moved,
            &module.type_layouts,
        )
        .is_ok()
            && module.functions[caller_idx].verify().is_ok()
        {
            budget = budget.saturating_sub(cost.max(1));
            depths[caller_idx] = depths[caller_idx].max(depths[callee_idx] + 1);
            inlines_per_caller[caller_idx] += 1;
            rejected.retain(|&(c, b, _)| c != caller_idx || b != call_block);
            changed[caller_idx] = true;
        } else {
            module.functions[caller_idx] = caller_snapshot;
            module.moved_locals[caller_idx] = caller_moved_snapshot;
            rejected.insert((caller_idx, call_block, call_idx));
            continue;
        }
    }

    changed
}

fn inline_callsite(
    caller: &mut MidFunction,
    caller_moved: &mut HashSet<LocalId>,
    call_block: BlockId,
    call_idx: usize,
    callee: &MidFunction,
    callee_moved: &HashSet<LocalId>,
    layouts: &BTreeMap<String, MirTypeLayout>,
) -> Result<(), String> {
    let call_inst = caller.blocks[call_block as usize].instructions[call_idx].clone();
    let MidRValue::Call { args, .. } = &call_inst.rvalue else {
        return Err("expected direct call".into());
    };
    let end_actives = active_locals_at_block_ends(callee);
    let stack_addr_locals = callee_stack_addr_locals(callee, layouts);

    // 1. Clone ALL callee `source_locals` (including parameters `0..num_params`, `#43` §2)
    //    and mark cloned locals in `caller_moved` so caller exit cleanup skips them.
    let mut local_map = vec![0 as LocalId; callee.source_locals.len()];
    let mut initial_val_for_cloned_local = vec![0 as MidValueId; callee.source_locals.len()];
    for (lid, local) in callee.source_locals.iter().enumerate() {
        let new_lid = caller.source_locals.len() as LocalId;
        caller.source_locals.push(MirLocal {
            id: new_lid,
            name: format!("__inl_{}_{}", callee.name, local.name),
            ty: local.ty.clone(),
        });
        caller_moved.insert(new_lid);
        local_map[lid] = new_lid;
        let init_vid = caller.values.len() as MidValueId;
        caller.values.push(MidValue {
            id: init_vid,
            ty: local.ty.clone(),
            source_local: Some(new_lid),
            definition: MidValueDefinition::ZeroInit,
        });
        initial_val_for_cloned_local[lid] = init_vid;
    }

    // 2. Reserve caller BlockIds: cloned callee blocks + continuation block `cont`.
    let base_block = caller.blocks.len() as BlockId;
    let callee_entry = base_block;
    let cont_block = base_block + callee.blocks.len() as BlockId;

    // 3. Allocate fresh MidValueIds for callee block params and instructions, plus
    //    explicit entry init instructions for params and non-`Void` `ZeroInit` locals.
    let mut val_map = HashMap::<MidValueId, MidValueId>::new();
    let mut entry_prefix = Vec::<MidInstruction>::new();
    let alloc_val = |caller: &mut MidFunction,
                         ty: TyKind,
                         src_local: LocalId,
                         def: MidValueDefinition|
     -> MidValueId {
        let id = caller.values.len() as MidValueId;
        caller.values.push(MidValue {
            id,
            ty,
            source_local: Some(src_local),
            definition: def,
        });
        id
    };

    // Pass 1: emit entry initializers for parameters and non-`Void` `ZeroInit` locals.
    for cval in &callee.values {
        match cval.definition {
            MidValueDefinition::Parameter { index } => {
                let cloned_lid = local_map[index];
                let param_ty = callee.sig.params[index].clone();
                if param_ty == TyKind::Void {
                    val_map.insert(cval.id, initial_val_for_cloned_local[index]);
                } else {
                    let vid = alloc_val(
                        caller,
                        param_ty.clone(),
                        cloned_lid,
                        MidValueDefinition::Instruction {
                            block: callee_entry,
                            index: entry_prefix.len(),
                        },
                    );
                    entry_prefix.push(MidInstruction {
                        result: vid,
                        source_local: cloned_lid,
                        ty: param_ty,
                        rvalue: MidRValue::Use(args[index].clone()),
                        effect: MidEffectKind::Pure,
                        effect_flow: None,
                    });
                    val_map.insert(cval.id, vid);
                }
            }
            MidValueDefinition::ZeroInit => {
                let lid = cval.source_local.unwrap() as usize;
                let cloned_lid = local_map[lid];
                if let Some(zero_op) = typed_zero_operand(&cval.ty) {
                    let vid = alloc_val(
                        caller,
                        cval.ty.clone(),
                        cloned_lid,
                        MidValueDefinition::Instruction {
                            block: callee_entry,
                            index: entry_prefix.len(),
                        },
                    );
                    entry_prefix.push(MidInstruction {
                        result: vid,
                        source_local: cloned_lid,
                        ty: cval.ty.clone(),
                        rvalue: MidRValue::Use(zero_op),
                        effect: MidEffectKind::Pure,
                        effect_flow: None,
                    });
                    val_map.insert(cval.id, vid);
                } else {
                    // Never emit `Use(typed_zero)` for `TyKind::Void` (`#43` §2).
                    val_map.insert(cval.id, initial_val_for_cloned_local[lid]);
                }
            }
            MidValueDefinition::BlockParam { .. } | MidValueDefinition::Instruction { .. } => {}
        }
    }
    // Pass 2: allocate value IDs for callee block params and instructions with final `entry_shift`.
    let entry_shift = entry_prefix.len();
    for cval in &callee.values {
        match cval.definition {
            MidValueDefinition::BlockParam { block } => {
                let cloned_lid = local_map[cval.source_local.unwrap() as usize];
                let vid = alloc_val(
                    caller,
                    cval.ty.clone(),
                    cloned_lid,
                    MidValueDefinition::BlockParam {
                        block: base_block + block,
                    },
                );
                val_map.insert(cval.id, vid);
            }
            MidValueDefinition::Instruction { block, index } => {
                let cloned_lid = local_map[cval.source_local.unwrap() as usize];
                let shift = if block == 0 { entry_shift } else { 0 };
                let vid = alloc_val(
                    caller,
                    cval.ty.clone(),
                    cloned_lid,
                    MidValueDefinition::Instruction {
                        block: base_block + block,
                        index: index + shift,
                    },
                );
                val_map.insert(cval.id, vid);
            }
            MidValueDefinition::Parameter { .. } | MidValueDefinition::ZeroInit => {}
        }
    }

    let remap_op = |op: &mut MidOperand| {
        if let MidOperandKind::Value(id) = &mut op.kind {
            *id = val_map[id];
        }
    };

    // 4. Clone callee blocks, attaching explicit `talqor_arc_release` cleanup on every
    //    return block for every non-moved, non-returned callee local (incl. params).
    let mut returns = Vec::<(usize, Option<MidOperand>)>::new();
    let mut release_anchor_local: Option<LocalId> = None;
    let mut cloned_blocks = Vec::with_capacity(callee.blocks.len());

    for cblock in &callee.blocks {
        let new_bid = base_block + cblock.id;
        let mut instructions = if cblock.id == 0 {
            std::mem::take(&mut entry_prefix)
        } else {
            Vec::with_capacity(cblock.instructions.len())
        };
        for cinst in &cblock.instructions {
            let mut rv = cinst.rvalue.clone();
            for_each_rvalue_operand_mut(&mut rv, remap_op);
            if let MidRValue::Memory(MidMemoryOp::Load { alias, .. } | MidMemoryOp::Store { alias, .. }) =
                &mut rv
            {
                match alias {
                    MidAliasClass::Stack(lid) => *lid = local_map[*lid as usize],
                    MidAliasClass::ContainerData(id) | MidAliasClass::TaskFrame(id) => {
                        *id = val_map[id];
                    }
                    MidAliasClass::Unknown => {}
                }
            }
            instructions.push(MidInstruction {
                result: val_map[&cinst.result],
                source_local: local_map[cinst.source_local as usize],
                ty: cinst.ty.clone(),
                rvalue: rv,
                effect: cinst.effect,
                effect_flow: None,
            });
        }
        let params = cblock
            .params
            .iter()
            .map(|p| MidBlockParam {
                value: val_map[&p.value],
                source_local: local_map[p.source_local as usize],
                ty: p.ty.clone(),
                incoming: p
                    .incoming
                    .iter()
                    .map(|(pred, op)| {
                        let mut mapped = op.clone();
                        remap_op(&mut mapped);
                        (base_block + *pred, mapped)
                    })
                    .collect(),
            })
            .collect();

        let new_term = match &cblock.terminator {
            MidTerminator::Goto(t) => MidTerminator::Goto(base_block + *t),
            MidTerminator::Branch {
                cond,
                then_block,
                else_block,
            } => {
                let mut c = cond.clone();
                remap_op(&mut c);
                MidTerminator::Branch {
                    cond: c,
                    then_block: base_block + *then_block,
                    else_block: base_block + *else_block,
                }
            }
            ret_term @ (MidTerminator::Return(_) | MidTerminator::ReturnVoid) => {
                let (ret_op_mapped, ret_source_local) = match ret_term {
                    MidTerminator::Return(op) => {
                        let src_lid = match op.kind {
                            MidOperandKind::Value(id) => callee.values[id as usize].source_local,
                            _ => None,
                        };
                        let mut mapped = op.clone();
                        remap_op(&mut mapped);
                        (Some(mapped), src_lid)
                    }
                    _ => (None, None),
                };
                // Emit releases in reverse local order for every non-moved, non-returned ARC local.
                for lid in (0..callee.source_locals.len()).rev() {
                    let lid_u32 = lid as LocalId;
                    if callee_moved.contains(&lid_u32)
                        || ret_source_local == Some(lid_u32)
                        || stack_addr_locals.contains(&lid_u32)
                    {
                        continue;
                    }
                    let local_ty = &callee.source_locals[lid].ty;
                    if is_value_struct_ty(local_ty, layouts) {
                        continue;
                    }
                    let Some(tag) = crate::codegen::arc_cleanup_tag(local_ty) else {
                        continue;
                    };
                    let cur_callee_val = end_actives[cblock.id as usize][lid];
                    if is_zero_mid_value(callee, cur_callee_val) {
                        continue;
                    }
                    let cur_caller_val = val_map[&cur_callee_val];
                    let anchor_lid = *release_anchor_local.get_or_insert_with(|| {
                        let id = caller.source_locals.len() as LocalId;
                        caller.source_locals.push(MirLocal {
                            id,
                            name: format!("__inl_rel_{}", callee.name),
                            ty: TyKind::Int64,
                        });
                        let zvid = caller.values.len() as MidValueId;
                        caller.values.push(MidValue {
                            id: zvid,
                            ty: TyKind::Int64,
                            source_local: Some(id),
                            definition: MidValueDefinition::ZeroInit,
                        });
                        id
                    });
                    let res_vid = alloc_val(
                        caller,
                        TyKind::Int64,
                        anchor_lid,
                        MidValueDefinition::Instruction {
                            block: new_bid,
                            index: instructions.len(),
                        },
                    );
                    instructions.push(MidInstruction {
                        result: res_vid,
                        source_local: anchor_lid,
                        ty: TyKind::Int64,
                        rvalue: MidRValue::RuntimeCall {
                            func: "talqor_arc_release".into(),
                            args: vec![
                                MidOperand {
                                    ty: TyKind::Int64,
                                    kind: MidOperandKind::ConstInt(tag),
                                },
                                MidOperand::value(cur_caller_val, local_ty.clone()),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                        effect: MidEffectKind::Unknown,
                        effect_flow: None,
                    });
                }
                returns.push((cloned_blocks.len(), ret_op_mapped));
                MidTerminator::Goto(cont_block)
            }
        };

        cloned_blocks.push(MidBlock {
            id: new_bid,
            params,
            effect_param: None,
            instructions,
            terminator: new_term,
        });
    }

    // 5. Split caller's `call_block` into head (`..call_idx`) and `cont` (`call_idx+1..`).
    let mut tail_insts = caller.blocks[call_block as usize]
        .instructions
        .split_off(call_idx);
    tail_insts.remove(0); // drop original call instruction
    let orig_term = std::mem::replace(
        &mut caller.blocks[call_block as usize].terminator,
        MidTerminator::Goto(callee_entry),
    );
    let old_succs = terminator_successors(&orig_term);
    for succ in old_succs {
        if let Some(sb) = caller.blocks.get_mut(succ as usize) {
            for p in &mut sb.params {
                for (pred, _) in &mut p.incoming {
                    if *pred == call_block {
                        *pred = cont_block;
                    }
                }
            }
        }
    }

    let mut cont_params = Vec::new();
    let mut cont_insts = Vec::with_capacity(tail_insts.len() + 1);
    if callee.sig.return_ty != TyKind::Void && call_inst.ty != TyKind::Void {
        if returns.len() == 1 {
            if let Some(ret_op) = returns[0].1.clone() {
                cont_insts.push(MidInstruction {
                    result: call_inst.result,
                    source_local: call_inst.source_local,
                    ty: call_inst.ty.clone(),
                    rvalue: MidRValue::Use(ret_op),
                    effect: MidEffectKind::Pure,
                    effect_flow: None,
                });
            }
        } else if returns.len() > 1 {
            // Stage each return operand into `call_inst.source_local` at the end of its
            // cloned return block (after callee releases) so `cont_block`'s `MidBlockParam`
            // keeps a uniform `source_local` and never trips `mid_to_mir_arc_safe` (`#62` #6).
            let mut incoming = Vec::with_capacity(returns.len());
            for &(rb_idx, ref op_opt) in &returns {
                let Some(ret_op) = op_opt.clone() else {
                    return Err("missing return operand in multi-return callee".into());
                };
                let rb_id = cloned_blocks[rb_idx].id;
                let staged_vid = alloc_val(
                    caller,
                    call_inst.ty.clone(),
                    call_inst.source_local,
                    MidValueDefinition::Instruction {
                        block: rb_id,
                        index: cloned_blocks[rb_idx].instructions.len(),
                    },
                );
                cloned_blocks[rb_idx].instructions.push(MidInstruction {
                    result: staged_vid,
                    source_local: call_inst.source_local,
                    ty: call_inst.ty.clone(),
                    rvalue: MidRValue::Use(ret_op),
                    effect: MidEffectKind::Pure,
                    effect_flow: None,
                });
                incoming.push((rb_id, MidOperand::value(staged_vid, call_inst.ty.clone())));
            }
            cont_params.push(MidBlockParam {
                value: call_inst.result,
                source_local: call_inst.source_local,
                ty: call_inst.ty.clone(),
                incoming,
            });
        }
    } else if call_inst.ty != TyKind::Void {
        if let Some(z) = typed_zero_operand(&call_inst.ty) {
            cont_insts.push(MidInstruction {
                result: call_inst.result,
                source_local: call_inst.source_local,
                ty: call_inst.ty.clone(),
                rvalue: MidRValue::Use(z),
                effect: MidEffectKind::Pure,
                effect_flow: None,
            });
        }
    }
    cont_insts.extend(tail_insts);

    caller.blocks.extend(cloned_blocks);
    caller.blocks.push(MidBlock {
        id: cont_block,
        params: cont_params,
        effect_param: None,
        instructions: cont_insts,
        terminator: orig_term,
    });

    prune_unreachable_blocks(caller);
    rebuild_tables_and_effects(caller);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::BinaryOp;
    use crate::mir::{MirBlock, MirFuncSig, MirFunction, MirOperand, MirRValue, MirStmt, MirTerminator};

    #[test]
    fn inliner_emits_explicit_release_for_retained_param_and_rezeros_locals() {
        let node_ty = TyKind::Class("Node".into());
        let callee_mir = MirFunction {
            name: "touch".into(),
            sig: MirFuncSig {
                params: vec![node_ty.clone()],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal { id: 0, name: "p".into(), ty: node_ty.clone() },
                MirLocal { id: 1, name: "tmp".into(), ty: TyKind::Int64 },
                MirLocal { id: 2, name: "v".into(), ty: TyKind::Void },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![MirStmt::Assign(
                    1,
                    MirRValue::BinaryOp(BinaryOp::Add, MirOperand::Local(1), MirOperand::ConstInt(5), TyKind::Int64),
                )],
                terminator: Some(MirTerminator::Return(MirOperand::Local(1))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(), // `p` (local 0) is NOT moved -> must be released on return!
        };
        let caller_mir = MirFunction {
            name: "main_like".into(),
            sig: MirFuncSig {
                params: vec![node_ty.clone()],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal { id: 0, name: "x".into(), ty: node_ty },
                MirLocal { id: 1, name: "r".into(), ty: TyKind::Int64 },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![MirStmt::Assign(
                    1,
                    MirRValue::Call {
                        func: "touch".into(),
                        args: vec![MirOperand::Local(0)],
                        ret_ty: TyKind::Int64,
                    },
                )],
                terminator: Some(MirTerminator::Return(MirOperand::Local(1))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };
        let mut module = MidModule {
            functions: vec![
                MidFunction::from_mir(&caller_mir).unwrap(),
                MidFunction::from_mir(&callee_mir).unwrap(),
            ],
            moved_locals: vec![HashSet::new(), HashSet::new()],
            type_layouts: BTreeMap::new(),
            bce_proofs: BTreeMap::new(),
        };
        let changed = run_mid_inliner(&mut module);
        assert_eq!(changed, vec![true, false]);
        let caller = &module.functions[0];
        caller.verify().unwrap();
        let has_release = caller.blocks.iter().flat_map(|b| &b.instructions).any(|inst| {
            matches!(&inst.rvalue, MidRValue::RuntimeCall { func, .. } if func == "talqor_arc_release")
        });
        assert!(has_release, "entry-retained callee param must be released at inlined return");
    }

    #[test]
    fn inliner_skips_zero_init_and_zeroed_local_releases() {
        let node_ty = TyKind::nullable(TyKind::Class("Node".into()));
        let callee_mir = MirFunction {
            name: "clear_and_ret".into(),
            sig: MirFuncSig {
                params: vec![node_ty.clone()],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal { id: 0, name: "p".into(), ty: node_ty.clone() },
                MirLocal { id: 1, name: "unused_null".into(), ty: node_ty.clone() },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![MirStmt::Assign(0, MirRValue::Use(MirOperand::ConstInt(0)))],
                terminator: Some(MirTerminator::Return(MirOperand::ConstInt(7))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };
        let caller_mir = MirFunction {
            name: "caller".into(),
            sig: MirFuncSig {
                params: vec![node_ty.clone()],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal { id: 0, name: "x".into(), ty: node_ty },
                MirLocal { id: 1, name: "r".into(), ty: TyKind::Int64 },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![MirStmt::Assign(
                    1,
                    MirRValue::Call {
                        func: "clear_and_ret".into(),
                        args: vec![MirOperand::Local(0)],
                        ret_ty: TyKind::Int64,
                    },
                )],
                terminator: Some(MirTerminator::Return(MirOperand::Local(1))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };
        let mut module = MidModule {
            functions: vec![
                MidFunction::from_mir(&caller_mir).unwrap(),
                MidFunction::from_mir(&callee_mir).unwrap(),
            ],
            moved_locals: vec![HashSet::new(), HashSet::new()],
            type_layouts: BTreeMap::new(),
            bce_proofs: BTreeMap::new(),
        };
        assert_eq!(run_mid_inliner(&mut module), vec![true, false]);
        let caller = &module.functions[0];
        caller.verify().unwrap();
        let rel_count = caller
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|inst| {
                matches!(&inst.rvalue, MidRValue::RuntimeCall { func, .. } if func == "talqor_arc_release")
            })
            .count();
        assert_eq!(rel_count, 0, "ZeroInit and zero-cleared locals must not emit null releases");
    }

    #[test]
    fn inliner_skips_unelided_retained_param_in_loop_but_inlines_after_elision() {
        let node_ty = TyKind::Class("Node".into());
        let make_callee = |with_retain: bool| MirFunction {
            name: "step".into(),
            sig: MirFuncSig {
                params: vec![node_ty.clone()],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal { id: 0, name: "p".into(), ty: node_ty.clone() },
                MirLocal { id: 1, name: "tmp".into(), ty: TyKind::Int64 },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: if with_retain {
                    vec![MirStmt::Assign(
                        1,
                        MirRValue::RuntimeCall {
                            func: "talqor_arc_retain".into(),
                            args: vec![
                                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                MirOperand::Local(0),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    )]
                } else {
                    vec![MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(1)))]
                },
                terminator: Some(MirTerminator::Return(MirOperand::ConstInt(1))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };
        let caller_mir = MirFunction {
            name: "loop_caller".into(),
            sig: MirFuncSig {
                params: vec![node_ty.clone()],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal { id: 0, name: "x".into(), ty: node_ty.clone() },
                MirLocal { id: 1, name: "i".into(), ty: TyKind::Int64 },
                MirLocal { id: 2, name: "cond".into(), ty: TyKind::Bool },
                MirLocal { id: 3, name: "r".into(), ty: TyKind::Int64 },
            ],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![MirStmt::Assign(
                        2,
                        MirRValue::BinaryOp(
                            BinaryOp::Lt,
                            MirOperand::Local(1),
                            MirOperand::ConstInt(10),
                            TyKind::Bool,
                        ),
                    )],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(2),
                        then_block: 2,
                        else_block: 3,
                    }),
                },
                MirBlock {
                    id: 2,
                    stmts: vec![
                        MirStmt::Assign(
                            3,
                            MirRValue::Call {
                                func: "step".into(),
                                args: vec![MirOperand::Local(0)],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            1,
                            MirRValue::BinaryOp(
                                BinaryOp::Add,
                                MirOperand::Local(1),
                                MirOperand::ConstInt(1),
                                TyKind::Int64,
                            ),
                        ),
                    ],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 3,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(3))),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };

        let mut retained = MidModule {
            functions: vec![
                MidFunction::from_mir(&caller_mir).unwrap(),
                MidFunction::from_mir(&make_callee(true)).unwrap(),
            ],
            moved_locals: vec![HashSet::new(), HashSet::new()],
            type_layouts: BTreeMap::new(),
            bce_proofs: BTreeMap::new(),
        };
        assert_eq!(run_mid_inliner(&mut retained), vec![false, false]);

        let mut moved_or_stripped = MidModule {
            functions: vec![
                MidFunction::from_mir(&caller_mir).unwrap(),
                MidFunction::from_mir(&make_callee(false)).unwrap(),
            ],
            moved_locals: vec![HashSet::new(), HashSet::new()],
            type_layouts: BTreeMap::new(),
            bce_proofs: BTreeMap::new(),
        };
        assert_eq!(run_mid_inliner(&mut moved_or_stripped), vec![true, false]);
        moved_or_stripped.functions[0].verify().unwrap();
    }

    #[test]
    fn inliner_allows_single_callsite_up_to_64_insts_but_caps_multi_callsite_at_48() {
        let mut stmts = Vec::new();
        for _ in 0..56 {
            stmts.push(MirStmt::Assign(
                0,
                MirRValue::BinaryOp(
                    BinaryOp::Add,
                    MirOperand::Local(0),
                    MirOperand::ConstInt(1),
                    TyKind::Int64,
                ),
            ));
        }
        let helper = MirFunction {
            name: "big_helper".into(),
            sig: MirFuncSig {
                params: vec![TyKind::Int64],
                return_ty: TyKind::Int64,
            },
            locals: vec![MirLocal {
                id: 0,
                name: "x".into(),
                ty: TyKind::Int64,
            }],
            blocks: vec![MirBlock {
                id: 0,
                stmts,
                terminator: Some(MirTerminator::Return(MirOperand::Local(0))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };
        let make_caller = |two_calls: bool| {
            let mut c_stmts = vec![MirStmt::Assign(
                1,
                MirRValue::Call {
                    func: "big_helper".into(),
                    args: vec![MirOperand::Local(0)],
                    ret_ty: TyKind::Int64,
                },
            )];
            if two_calls {
                c_stmts.push(MirStmt::Assign(
                    1,
                    MirRValue::Call {
                        func: "big_helper".into(),
                        args: vec![MirOperand::Local(1)],
                        ret_ty: TyKind::Int64,
                    },
                ));
            }
            MirFunction {
                name: "caller".into(),
                sig: MirFuncSig {
                    params: vec![TyKind::Int64],
                    return_ty: TyKind::Int64,
                },
                locals: vec![
                    MirLocal { id: 0, name: "x".into(), ty: TyKind::Int64 },
                    MirLocal { id: 1, name: "r".into(), ty: TyKind::Int64 },
                ],
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: c_stmts,
                    terminator: Some(MirTerminator::Return(MirOperand::Local(1))),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }
        };

        let mut single = MidModule {
            functions: vec![
                MidFunction::from_mir(&make_caller(false)).unwrap(),
                MidFunction::from_mir(&helper).unwrap(),
            ],
            moved_locals: vec![HashSet::new(), HashSet::new()],
            type_layouts: BTreeMap::new(),
            bce_proofs: BTreeMap::new(),
        };
        assert_eq!(run_mid_inliner(&mut single), vec![true, false]);
        single.functions[0].verify().unwrap();

        let mut multi = MidModule {
            functions: vec![
                MidFunction::from_mir(&make_caller(true)).unwrap(),
                MidFunction::from_mir(&helper).unwrap(),
            ],
            moved_locals: vec![HashSet::new(), HashSet::new()],
            type_layouts: BTreeMap::new(),
            bce_proofs: BTreeMap::new(),
        };
        assert_eq!(run_mid_inliner(&mut multi), vec![false, false]);
    }
}
