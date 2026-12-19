//! Loop-Invariant Code Motion (LICM) on persistent SSA `MidFunction`.
//!
//! Hoists pure loop-invariant expressions and must-execute non-clobbered scalar
//! reads / guards into a lazily synthesized dedicated loop preheader, obeying
//! all `#43` §2 locks:
//! - Never hoists managed (`ARC` / `Any` / `StructSlot`) values or retaining loads.
//! - Never hoists `vtable_ptr` (`+16`) / `flags` (`+40`) / `ref_count` (`+0`) loads
//!   across loops containing `release` or GC.
//! - Never hoists `data_ptr` (`+16` on lists) across `reserve` or `prepare_tag_write`.
//! - Never hoists trapping `Div`/`Mod`, `Guard`, `Assume`, or `check_null != 0`
//!   loads above any preceding `Write`/`Control`/`MayRaise` (or `check_null != 0`)
//!   instruction in the loop header.

use std::collections::{BTreeMap, HashSet, VecDeque};

use crate::ast::BinaryOp;
use crate::hir::TyKind;
use crate::mir::mid::{
    MidEffectKind, MidFunction, MidMemoryOp, MidOperand, MidOperandKind, MidRValue, MidTerminator,
    MidValueDefinition, MidValueId,
};
use crate::mir::{BlockId, LocalId, MirFieldStorageKind, MirTypeLayout};

use super::call_summary::CallSummary;
use super::effect::{classify_runtime_call, RuntimeEffect};
use super::mid_opt::{
    alias_class_to_region, append_hoisted_instruction, clobber_affects, clobbered_regions,
    compute_mid_effect, discover_natural_loops, ensure_loop_preheader, for_each_rvalue_operand,
    for_each_rvalue_operand_mut, for_each_terminator_operand, is_arc_or_managed_ty,
    is_release_or_gc, is_retaining_load, is_trapping_or_may_raise, obj_field_region_for_base,
    operand_const_int, rebuild_tables_and_effects, strip_copy_aliases, terminator_successors,
    MidCfg, MidDomTree, MidLoopInfo, MidMemoryRegion,
};

/// Follow pure `MidRValue::Use(Value(src))` copy chains ONLY while the value type stays
/// identical, so rewriting a hoisted operand to its loop-invariant root never alters any
/// operand/instruction type required by `MidVerifier`.
fn same_ty_strip_copy_aliases(func: &MidFunction, mut id: MidValueId) -> MidValueId {
    let mut seen = HashSet::new();
    while seen.insert(id) {
        let Some(val) = func.values.get(id as usize) else {
            break;
        };
        let MidValueDefinition::Instruction { block, index } = val.definition else {
            break;
        };
        let Some(inst) = func
            .blocks
            .get(block as usize)
            .and_then(|blk| blk.instructions.get(index))
        else {
            break;
        };
        match &inst.rvalue {
            MidRValue::Use(MidOperand {
                kind: MidOperandKind::Value(src),
                ..
            }) if func
                .values
                .get(*src as usize)
                .is_some_and(|sv| sv.ty == val.ty) =>
            {
                id = *src;
            }
            _ => break,
        }
    }
    id
}

fn is_value_invariant(
    func: &MidFunction,
    dom: &MidDomTree,
    lp: &MidLoopInfo,
    id: u32,
) -> bool {
    let root = same_ty_strip_copy_aliases(func, id);
    let Some(val) = func.values.get(root as usize) else {
        return false;
    };
    match val.definition {
        MidValueDefinition::Parameter { .. } | MidValueDefinition::ZeroInit => true,
        MidValueDefinition::BlockParam { block }
        | MidValueDefinition::Instruction { block, .. } => {
            !lp.body.contains(&block) && dom.dominates(block, lp.header)
        }
    }
}

fn operands_invariant(
    func: &MidFunction,
    dom: &MidDomTree,
    lp: &MidLoopInfo,
    rvalue: &MidRValue,
) -> bool {
    let mut ok = true;
    for_each_rvalue_operand(rvalue, |op| {
        if let MidOperandKind::Value(id) = op.kind {
            if !is_value_invariant(func, dom, lp, id) {
                ok = false;
            }
        }
    });
    if let MidRValue::Memory(MidMemoryOp::Load { alias, .. } | MidMemoryOp::Store { alias, .. }) =
        rvalue
    {
        if let crate::mir::mid::MidAliasClass::ContainerData(id)
        | crate::mir::mid::MidAliasClass::TaskFrame(id) = *alias
        {
            if !is_value_invariant(func, dom, lp, id) {
                ok = false;
            }
        }
    }
    ok
}

fn concrete_non_weak_obj_field<'a>(
    region: &'a MidMemoryRegion,
    layouts: &'a BTreeMap<String, MirTypeLayout>,
) -> Option<(&'a str, i64)> {
    let MidMemoryRegion::ObjField {
        class_name: Some(cls),
        offset: Some(off),
    } = region
    else {
        return None;
    };
    if *off < 24 {
        return None;
    }
    let layout = layouts.get(cls.as_str())?;
    if layout.is_structure {
        return None;
    }
    let is_inline_or_weak = layout.fields.iter().any(|f| match f.storage {
        MirFieldStorageKind::InlineStruct { byte_size, .. } => {
            *off >= f.byte_offset && *off < f.byte_offset + (byte_size as i64)
        }
        MirFieldStorageKind::WeakPtr => f.byte_offset == *off,
        _ => false,
    });
    if is_inline_or_weak {
        return None;
    }
    Some((crate::mir::root_ancestor_class(cls.as_str(), layouts), *off))
}

fn read_region_if_hoistable(
    func: &MidFunction,
    rvalue: &MidRValue,
    layouts: &BTreeMap<String, MirTypeLayout>,
    loop_has_release_or_gc: bool,
) -> Option<MidMemoryRegion> {
    if is_retaining_load(rvalue) {
        return None;
    }
    match rvalue {
        MidRValue::Memory(MidMemoryOp::Load { alias, .. }) => Some(alias_class_to_region(*alias)),
        MidRValue::RuntimeCall {
            func: name, args, ..
        } => match name.as_str() {
            "talqor_intrinsic_list_len_known" | "talqor_list_len" if !args.is_empty() => {
                Some(MidMemoryRegion::ListLen)
            }
            "talqor_intrinsic_vector_len_known" | "talqor_vec_len" if !args.is_empty() => {
                Some(MidMemoryRegion::VecLen)
            }
            "talqor_intrinsic_mem_load_i64" | "talqor_intrinsic_mem_load_f64"
                if args.len() >= 3 =>
            {
                let off = operand_const_int(&args[1]);
                let region = obj_field_region_for_base(func, &args[0], off, layouts);
                // Header words (`+0 ref_count`, `+16 vtable_ptr`/`data_ptr`, `+24 cap`,
                // `+40 flags`), weak fields, and untyped `AnyHeap` loads mutate across release/GC.
                let is_header_or_weak = concrete_non_weak_obj_field(&region, layouts).is_none();
                if loop_has_release_or_gc && is_header_or_weak {
                    return None;
                }
                Some(region)
            }
            _ => None,
        },
        _ => None,
    }
}

fn inst_clobbers_region(
    func: &MidFunction,
    rvalue: &MidRValue,
    region: &MidMemoryRegion,
    layouts: &BTreeMap<String, MirTypeLayout>,
    summaries: &BTreeMap<String, CallSummary>,
) -> bool {
    match rvalue {
        MidRValue::Call { func: callee, .. } => {
            if let Some(summary) = summaries.get(callee) {
                if summary.effects.field_writes.precise {
                    if let Some((cls, off)) = concrete_non_weak_obj_field(region, layouts) {
                        return summary.effects.may_write_obj_field_in_layouts(cls, off, layouts);
                    }
                    match region {
                        MidMemoryRegion::ListLen
                        | MidMemoryRegion::ListDataPtr
                        | MidMemoryRegion::VecLen => {
                            return summary.effects.may_write_list_len_or_ptr();
                        }
                        MidMemoryRegion::ListData | MidMemoryRegion::VecData => {
                            return summary.effects.may_write_list_data();
                        }
                        _ => {}
                    }
                }
            }
        }
        MidRValue::RuntimeCall {
            func: name, args, ..
        } if matches!(
            name.as_str(),
            "talqor_intrinsic_mem_store_i64"
                | "talqor_intrinsic_mem_store_f64"
                | "talqor_intrinsic_obj_store_ptr"
                | "talqor_intrinsic_obj_store_any"
        ) =>
        {
            if let Some((rcls, roff)) = concrete_non_weak_obj_field(region, layouts) {
                let woff = args.get(1).and_then(operand_const_int);
                let wreg = args
                    .first()
                    .map(|b| obj_field_region_for_base(func, b, woff, layouts))
                    .unwrap_or(MidMemoryRegion::AnyHeap);
                if let Some((wcls, wo)) = concrete_non_weak_obj_field(&wreg, layouts) {
                    let is_any = name == "talqor_intrinsic_obj_store_any";
                    return wcls == rcls
                        && (wo.abs_diff(roff) < 8 || (is_any && (wo + 8).abs_diff(roff) < 8));
                }
                return true;
            }
        }
        _ => {}
    }
    let clobber = clobbered_regions(rvalue, func, layouts, summaries);
    clobber_affects(&clobber, region)
}

fn loop_clobbers_region(
    func: &MidFunction,
    lp: &MidLoopInfo,
    region: &MidMemoryRegion,
    layouts: &BTreeMap<String, MirTypeLayout>,
    summaries: &BTreeMap<String, CallSummary>,
) -> bool {
    for &b_id in &lp.body {
        for inst in &func.blocks[b_id as usize].instructions {
            if inst_clobbers_region(func, &inst.rvalue, region, layouts, summaries) {
                return true;
            }
        }
    }
    false
}

/// Returns `true` iff `result` is the sole live SSA definition for `source_local` in `func`
/// (allowing dead minimal-SSA loop-header `BlockParam`s that `MidFunction::from_mir` inserts
/// for locals assigned inside a loop, since `de-SSA` backward liveness never marks dead phis live).
fn is_unique_live_source_local_def(
    func: &MidFunction,
    source_local: LocalId,
    result: MidValueId,
) -> bool {
    if (source_local as usize) < func.sig.params.len() {
        return false;
    }
    for block in &func.blocks {
        if block
            .instructions
            .iter()
            .any(|inst| inst.source_local == source_local && inst.result != result)
        {
            return false;
        }
    }
    // Compute backward-reachable (used) SSA values starting from instructions & terminators.
    let mut used = HashSet::<MidValueId>::new();
    let mut work = VecDeque::<MidValueId>::new();
    let mut mark = |id: MidValueId| {
        if used.insert(id) {
            work.push_back(id);
        }
    };
    for block in &func.blocks {
        for inst in &block.instructions {
            for_each_rvalue_operand(&inst.rvalue, |op| {
                if let MidOperandKind::Value(id) = op.kind {
                    mark(id);
                }
            });
            if let MidRValue::Memory(
                MidMemoryOp::Load { alias, .. } | MidMemoryOp::Store { alias, .. },
            ) = &inst.rvalue
            {
                if let crate::mir::mid::MidAliasClass::ContainerData(id)
                | crate::mir::mid::MidAliasClass::TaskFrame(id) = *alias
                {
                    mark(id);
                }
            }
        }
        for_each_terminator_operand(&block.terminator, |op| {
            if let MidOperandKind::Value(id) = op.kind {
                mark(id);
            }
        });
    }
    while let Some(id) = work.pop_front() {
        if let Some(val) = func.values.get(id as usize) {
            if let MidValueDefinition::BlockParam { block } = val.definition {
                if let Some(p) = func.blocks[block as usize]
                    .params
                    .iter()
                    .find(|p| p.value == id)
                {
                    for (_, op) in &p.incoming {
                        if let MidOperandKind::Value(src) = op.kind {
                            if used.insert(src) {
                                work.push_back(src);
                            }
                        }
                    }
                }
            }
        }
    }
    // Reject if any *used* `ZeroInit` or `BlockParam` shares `source_local`.
    for &id in &used {
        if id == result {
            continue;
        }
        if let Some(val) = func.values.get(id as usize) {
            if val.source_local == Some(source_local) {
                return false;
            }
        }
    }
    true
}

fn is_nonnull_alloc_runtime(name: &str) -> bool {
    matches!(
        name,
        "talqor_intrinsic_obj_alloc_fixed"
            | "talqor_obj_alloc_meta"
            | "talqor_obj_new"
            | "talqor_typed_list_with_capacity"
            | "talqor_typed_list_fill_i64"
            | "talqor_typed_list_fill_f64"
            | "talqor_list_fill_dynamic"
            | "talqor_list_with_capacity"
            | "talqor_list_new"
    )
}

fn nonnull_deref_base(rvalue: &MidRValue) -> Option<(MidValueId, i64)> {
    let MidRValue::RuntimeCall { func, args, .. } = rvalue else {
        return None;
    };
    let cm_idx = match func.as_str() {
        "talqor_intrinsic_mem_load_i64"
        | "talqor_intrinsic_mem_load_f64"
        | "talqor_intrinsic_typed_list_load_i64"
        | "talqor_intrinsic_typed_list_load_f64" => Some(2),
        "talqor_intrinsic_mem_store_i64"
        | "talqor_intrinsic_mem_store_f64"
        | "talqor_intrinsic_obj_load_ptr"
        | "talqor_intrinsic_typed_list_load_ptr"
        | "talqor_intrinsic_typed_list_store_i64"
        | "talqor_intrinsic_typed_list_store_f64" => Some(3),
        "talqor_intrinsic_obj_store_ptr"
        | "talqor_intrinsic_obj_store_any"
        | "talqor_intrinsic_typed_list_store_ptr" => Some(5),
        _ => None,
    }?;
    // Only unchecked (`0`) or checked (`1`) derefs are candidates; soft-0 (`2`) never signals null.
    let mode = args.get(cm_idx).and_then(operand_const_int)?;
    if mode != 0 && mode != 1 {
        return None;
    }
    match args.first()?.kind {
        MidOperandKind::Value(id) => Some((id, mode)),
        _ => None,
    }
}

/// Returns `true` if `rvalue` may clear or observe/catch the thread-local exception flag.
/// Any `try/catch` callee fails closed in `CallSummary` (`!field_writes.precise`), so only
/// calls with a precise closed-world summary or allowlisted non-exception intrinsics pass.
fn rvalue_may_clear_or_catch_exception(
    rvalue: &MidRValue,
    summaries: &BTreeMap<String, CallSummary>,
) -> bool {
    match rvalue {
        MidRValue::Use(_)
        | MidRValue::BinaryOp(..)
        | MidRValue::UnaryOp(..)
        | MidRValue::FuncAddr(_)
        | MidRValue::StringLit(_)
        | MidRValue::ImmortalStringLit(_)
        | MidRValue::StrFromInt(_)
        | MidRValue::StrFromFloat(_)
        | MidRValue::StrConcat(..)
        | MidRValue::PowInt(..)
        | MidRValue::PowFloat(..)
        | MidRValue::Memory(_)
        | MidRValue::StringBuilderAppendLiteral { .. } => false,
        MidRValue::Call { func: callee, .. } => summaries
            .get(callee)
            .is_none_or(|s| !s.effects.field_writes.precise),
        MidRValue::RuntimeCall { func: name, .. } => {
            let safe_rt = matches!(
                classify_runtime_call(name),
                RuntimeEffect::Pure | RuntimeEffect::ReadOnly | RuntimeEffect::AllocOnly
            ) || matches!(
                name.as_str(),
                "talqor_intrinsic_mem_load_i64"
                    | "talqor_intrinsic_mem_load_f64"
                    | "talqor_intrinsic_mem_store_i64"
                    | "talqor_intrinsic_mem_store_f64"
                    | "talqor_intrinsic_obj_load_ptr"
                    | "talqor_intrinsic_obj_store_ptr"
                    | "talqor_intrinsic_obj_store_any"
                    | "talqor_intrinsic_typed_list_load_i64"
                    | "talqor_intrinsic_typed_list_load_f64"
                    | "talqor_intrinsic_typed_list_load_ptr"
                    | "talqor_intrinsic_typed_list_store_i64"
                    | "talqor_intrinsic_typed_list_store_f64"
                    | "talqor_intrinsic_typed_list_store_ptr"
                    | "talqor_typed_list_push_i64"
                    | "talqor_typed_list_push_f64"
                    | "talqor_typed_list_push_ptr"
                    | "talqor_list_set"
                    | "talqor_list_set_f64"
                    | "talqor_list_push"
                    | "talqor_list_push_f64"
                    | "talqor_append"
                    | "talqor_arc_retain"
                    | "talqor_arc_release"
            );
            !safe_rt
        }
        _ => true,
    }
}

fn no_exception_clear_between(
    func: &MidFunction,
    cfg: &MidCfg,
    def_b: BlockId,
    def_i: usize,
    header: BlockId,
    summaries: &BTreeMap<String, CallSummary>,
) -> bool {
    if func.blocks[def_b as usize].instructions[(def_i + 1)..]
        .iter()
        .any(|inst| rvalue_may_clear_or_catch_exception(&inst.rvalue, summaries))
    {
        return false;
    }
    let mut forward = HashSet::new();
    let mut fq = VecDeque::new();
    for succ in terminator_successors(&func.blocks[def_b as usize].terminator) {
        if succ != header && succ != def_b && forward.insert(succ) {
            fq.push_back(succ);
        }
    }
    while let Some(cur) = fq.pop_front() {
        for succ in terminator_successors(&func.blocks[cur as usize].terminator) {
            if succ != header && succ != def_b && forward.insert(succ) {
                fq.push_back(succ);
            }
        }
    }
    let mut backward = HashSet::new();
    let mut bq = VecDeque::new();
    for &pred in &cfg.preds[header as usize] {
        if pred != def_b && pred != header && backward.insert(pred) {
            bq.push_back(pred);
        }
    }
    while let Some(cur) = bq.pop_front() {
        for &pred in &cfg.preds[cur as usize] {
            if pred != def_b && pred != header && backward.insert(pred) {
                bq.push_back(pred);
            }
        }
    }
    for &mid_b in forward.intersection(&backward) {
        if func.blocks[mid_b as usize]
            .instructions
            .iter()
            .any(|inst| rvalue_may_clear_or_catch_exception(&inst.rvalue, summaries))
        {
            return false;
        }
    }
    true
}

/// Returns `(strict_nonnull, checked_nonnull)` valid on entry to `header` (strict dominators only;
/// never scans `header` itself, which runs *after* the preheader):
/// - `strict_nonnull`: proven non-null (allocators, `x != 0` branch guards, `check_mode == 0` derefs);
///   safe to hoist both `check_mode == 0` and `check_mode != 0` loads.
/// - `checked_nonnull`: strictly dominated by a `check_mode == 1` deref with zero intervening
///   exception-clearing/catching operations before `header`; safe ONLY when the hoisted load itself
///   has `check_mode != 0` (so null cannot SIGSEGV and `talqor_null_obj_error` is already set).
fn proven_nonnull_at_header(
    func: &MidFunction,
    cfg: &MidCfg,
    dom: &MidDomTree,
    header: BlockId,
    summaries: &BTreeMap<String, CallSummary>,
) -> (HashSet<MidValueId>, HashSet<MidValueId>) {
    let mut strict_nonnull = HashSet::new();
    let mut checked_candidates = Vec::<(BlockId, usize, MidValueId)>::new();
    for &b_id in &dom.dominators[header as usize] {
        if b_id == header {
            continue;
        }
        let block = &func.blocks[b_id as usize];
        // Single-predecessor dominating `x != 0` / `!(x == 0)` branch guards.
        if b_id != 0 && cfg.preds[b_id as usize].len() == 1 {
            let pred = cfg.preds[b_id as usize][0];
            if let MidTerminator::Branch {
                cond:
                    MidOperand {
                        kind: MidOperandKind::Value(cid),
                        ..
                    },
                then_block,
                else_block,
            } = &func.blocks[pred as usize].terminator
            {
                if then_block != else_block {
                    let croot = strip_copy_aliases(func, *cid);
                    if let Some(MidValueDefinition::Instruction { block: cb, index: ci }) =
                        func.values.get(croot as usize).map(|v| v.definition)
                    {
                        if let MidRValue::BinaryOp(op, l, r, TyKind::Bool) =
                            &func.blocks[cb as usize].instructions[ci].rvalue
                        {
                            let is_ne_zero = (*op == BinaryOp::Ne && *then_block == b_id)
                                || (*op == BinaryOp::Eq && *else_block == b_id);
                            if is_ne_zero {
                                if operand_const_int(r) == Some(0) {
                                    if let MidOperandKind::Value(v) = l.kind {
                                        strict_nonnull.insert(strip_copy_aliases(func, v));
                                    }
                                } else if operand_const_int(l) == Some(0) {
                                    if let MidOperandKind::Value(v) = r.kind {
                                        strict_nonnull.insert(strip_copy_aliases(func, v));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        // Strictly dominating allocations and dereferences.
        for (i_idx, inst) in block.instructions.iter().enumerate() {
            if let MidRValue::RuntimeCall { func: name, .. } = &inst.rvalue {
                if is_nonnull_alloc_runtime(name) {
                    strict_nonnull.insert(strip_copy_aliases(func, inst.result));
                }
            }
            if let Some((base, mode)) = nonnull_deref_base(&inst.rvalue) {
                let root = strip_copy_aliases(func, base);
                if mode == 0 {
                    strict_nonnull.insert(root);
                } else {
                    checked_candidates.push((b_id, i_idx, root));
                }
            }
        }
    }
    let mut checked_nonnull = HashSet::new();
    for (def_b, def_i, root) in checked_candidates {
        if strict_nonnull.contains(&root) || checked_nonnull.contains(&root) {
            continue;
        }
        if no_exception_clear_between(func, cfg, def_b, def_i, header, summaries) {
            checked_nonnull.insert(root);
        }
    }
    (strict_nonnull, checked_nonnull)
}

fn resolve_const_int_for_entry(
    func: &MidFunction,
    header: BlockId,
    entry_pred: BlockId,
    op: &MidOperand,
) -> Option<i64> {
    match op.kind {
        MidOperandKind::ConstInt(c) => Some(c),
        MidOperandKind::Value(id) => {
            let root = strip_copy_aliases(func, id);
            match func.values.get(root as usize)?.definition {
                MidValueDefinition::ZeroInit => Some(0),
                MidValueDefinition::BlockParam { block } if block == header => {
                    let param = func.blocks[header as usize]
                        .params
                        .iter()
                        .find(|p| p.value == root)?;
                    let (_, inc) = param.incoming.iter().find(|(p, _)| *p == entry_pred)?;
                    match inc.kind {
                        MidOperandKind::ConstInt(c) => Some(c),
                        MidOperandKind::Value(vid) => {
                            let r = strip_copy_aliases(func, vid);
                            match func.values.get(r as usize)?.definition {
                                MidValueDefinition::ZeroInit => Some(0),
                                MidValueDefinition::Instruction { block: ib, index: ii } => {
                                    match &func.blocks[ib as usize].instructions[ii].rvalue {
                                        MidRValue::Use(u) => operand_const_int(u),
                                        _ => None,
                                    }
                                }
                                _ => None,
                            }
                        }
                        _ => None,
                    }
                }
                MidValueDefinition::Instruction { block: ib, index: ii } => {
                    match &func.blocks[ib as usize].instructions[ii].rvalue {
                        MidRValue::Use(u) => operand_const_int(u),
                        _ => None,
                    }
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// If `lp.header` has zero side effects/traps and its branch condition evaluates to the same
/// compile-time boolean on every non-loop entry edge, returns the guaranteed first body block.
fn must_execute_first_body_block(
    func: &MidFunction,
    cfg: &MidCfg,
    lp: &MidLoopInfo,
) -> Option<BlockId> {
    let header_blk = &func.blocks[lp.header as usize];
    for inst in &header_blk.instructions {
        let eff = compute_mid_effect(&inst.rvalue);
        if matches!(
            eff,
            MidEffectKind::Write | MidEffectKind::Control | MidEffectKind::Allocate
        ) || is_trapping_or_may_raise(&inst.rvalue)
        {
            return None;
        }
    }
    let MidTerminator::Branch {
        cond:
            MidOperand {
                kind: MidOperandKind::Value(cid),
                ..
            },
        then_block,
        else_block,
    } = &header_blk.terminator
    else {
        return None;
    };
    if then_block == else_block {
        return None;
    }
    let croot = strip_copy_aliases(func, *cid);
    let MidValueDefinition::Instruction { block: cb, index: ci } =
        func.values.get(croot as usize)?.definition
    else {
        return None;
    };
    let MidRValue::BinaryOp(op, l, r, TyKind::Bool) =
        &func.blocks[cb as usize].instructions[ci].rvalue
    else {
        return None;
    };
    let entry_preds: Vec<BlockId> = cfg.preds[lp.header as usize]
        .iter()
        .copied()
        .filter(|p| !lp.body.contains(p))
        .collect();
    if entry_preds.is_empty() {
        return None;
    }
    let mut agreed: Option<bool> = None;
    for pred in entry_preds {
        let lv = resolve_const_int_for_entry(func, lp.header, pred, l)?;
        let rv = resolve_const_int_for_entry(func, lp.header, pred, r)?;
        let res = match op {
            BinaryOp::Lt => lv < rv,
            BinaryOp::Le => lv <= rv,
            BinaryOp::Gt => lv > rv,
            BinaryOp::Ge => lv >= rv,
            BinaryOp::Eq => lv == rv,
            BinaryOp::Ne => lv != rv,
            _ => return None,
        };
        match agreed {
            None => agreed = Some(res),
            Some(prev) if prev == res => {}
            Some(_) => return None,
        }
    }
    let target = if agreed? { *then_block } else { *else_block };
    (target != lp.header && lp.body.contains(&target)).then_some(target)
}

pub fn run_mid_licm(
    func: &mut MidFunction,
    layouts: &BTreeMap<String, MirTypeLayout>,
    summaries: &BTreeMap<String, CallSummary>,
) -> bool {
    if func.blocks.is_empty() {
        return false;
    }
    let mut total_changed = false;
    let initial_cfg = MidCfg::compute(func);
    let initial_dom = MidDomTree::compute(&initial_cfg);
    let headers: Vec<BlockId> = discover_natural_loops(&initial_cfg, &initial_dom)
        .into_iter()
        .map(|lp| lp.header)
        .collect();

    for header in headers {
        loop {
            let cfg = MidCfg::compute(func);
            let dom = MidDomTree::compute(&cfg);
            let Some(lp) = discover_natural_loops(&cfg, &dom)
                .into_iter()
                .find(|l| l.header == header)
            else {
                break;
            };
            if header == 0 {
                // Entry block `b0` cannot have predecessors in verified MidMIR.
                break;
            }
            let loop_has_release_or_gc = lp.body.iter().any(|&b| {
                func.blocks[b as usize]
                    .instructions
                    .iter()
                    .any(|inst| is_release_or_gc(&inst.rvalue, summaries))
            });
            let (strict_nonnull, checked_nonnull) =
                proven_nonnull_at_header(func, &cfg, &dom, lp.header, summaries);
            let must_exec_body = must_execute_first_body_block(func, &cfg, &lp);

            let mut candidate: Option<(BlockId, usize)> = None;
            for &b_id in &lp.body {
                let is_header = b_id == lp.header;
                let is_must_exec = must_exec_body == Some(b_id);
                let mut prefix_seen_barrier = false;
                let block = &func.blocks[b_id as usize];
                for (i_idx, inst) in block.instructions.iter().enumerate() {
                    let managed = is_arc_or_managed_ty(&inst.ty, layouts);
                    let eff = compute_mid_effect(&inst.rvalue);
                    let is_pure_non_trap = eff == MidEffectKind::Pure
                        || matches!(
                            &inst.rvalue,
                            MidRValue::RuntimeCall { func: name, .. }
                                if classify_runtime_call(name) == RuntimeEffect::Pure
                        );
                    let is_trap_div_mod = matches!(
                        inst.rvalue,
                        MidRValue::BinaryOp(BinaryOp::Div | BinaryOp::Mod, ..)
                    ) && eff == MidEffectKind::Control;
                    let is_guard = matches!(
                        inst.rvalue,
                        MidRValue::Memory(MidMemoryOp::Guard(_) | MidMemoryOp::Assume(_))
                    );

                    if operands_invariant(func, &dom, &lp, &inst.rvalue) {
                        if !managed && is_pure_non_trap {
                            candidate = Some((b_id, i_idx));
                            break;
                        }
                        if is_header && !prefix_seen_barrier && !managed && (is_trap_div_mod || is_guard) {
                            candidate = Some((b_id, i_idx));
                            break;
                        }
                        if let Some(region) = read_region_if_hoistable(
                            func,
                            &inst.rvalue,
                            layouts,
                            loop_has_release_or_gc,
                        ) {
                            let concrete_field = concrete_non_weak_obj_field(&region, layouts);
                            let managed_field_ok = !managed
                                || (matches!(
                                    &inst.rvalue,
                                    MidRValue::RuntimeCall { func: name, .. }
                                        if name == "talqor_intrinsic_mem_load_i64"
                                ) && concrete_field.is_some()
                                    && is_unique_live_source_local_def(
                                        func,
                                        inst.source_local,
                                        inst.result,
                                    ));
                            let safe_speculation = if (is_header || is_must_exec)
                                && !prefix_seen_barrier
                            {
                                true
                            } else if matches!(
                                region,
                                MidMemoryRegion::ListLen | MidMemoryRegion::VecLen
                            ) {
                                // `list_len` / `vec_len` return `0` on null and never trap.
                                true
                            } else if let Some((cls, off)) = concrete_field {
                                let in_obj_bounds = layouts
                                    .get(cls)
                                    .is_some_and(|l| (off as usize) + 8 <= l.byte_size);
                                let base_nonnull = match &inst.rvalue {
                                    MidRValue::RuntimeCall {
                                        func: name, args, ..
                                    } if matches!(
                                        name.as_str(),
                                        "talqor_intrinsic_mem_load_i64"
                                            | "talqor_intrinsic_mem_load_f64"
                                    ) =>
                                    {
                                        let load_checked =
                                            args.get(2).and_then(operand_const_int) != Some(0);
                                        matches!(
                                            args.first().map(|a| &a.kind),
                                            Some(MidOperandKind::Value(vid))
                                                if {
                                                    let root = strip_copy_aliases(func, *vid);
                                                    strict_nonnull.contains(&root)
                                                        || (load_checked
                                                            && checked_nonnull.contains(&root))
                                                }
                                        )
                                    }
                                    _ => false,
                                };
                                in_obj_bounds && base_nonnull
                            } else {
                                false
                            };
                            if managed_field_ok
                                && safe_speculation
                                && !loop_clobbers_region(func, &lp, &region, layouts, summaries)
                            {
                                candidate = Some((b_id, i_idx));
                                break;
                            }
                        }
                    }

                    if (is_header || is_must_exec)
                        && (matches!(
                            eff,
                            MidEffectKind::Write | MidEffectKind::Control | MidEffectKind::Allocate
                        ) || is_trapping_or_may_raise(&inst.rvalue))
                    {
                        prefix_seen_barrier = true;
                    }
                }
                if candidate.is_some() {
                    break;
                }
            }

            let Some((src_block, src_idx)) = candidate else {
                break;
            };
            let preheader = ensure_loop_preheader(func, &lp);
            // Canonicalize any in-loop `Copy` operands of the hoisted instruction to their
            // loop-invariant roots BEFORE removing the instruction (and AFTER `ensure_loop_preheader`,
            // which may rebuild value IDs).
            let mut op_roots = Vec::<(MidValueId, MidValueId)>::new();
            {
                let rv = &func.blocks[src_block as usize].instructions[src_idx].rvalue;
                for_each_rvalue_operand(rv, |op| {
                    if let MidOperandKind::Value(id) = op.kind {
                        let root = same_ty_strip_copy_aliases(func, id);
                        if root != id {
                            op_roots.push((id, root));
                        }
                    }
                });
                if let MidRValue::Memory(
                    MidMemoryOp::Load { alias, .. } | MidMemoryOp::Store { alias, .. },
                ) = rv
                {
                    if let crate::mir::mid::MidAliasClass::ContainerData(id)
                    | crate::mir::mid::MidAliasClass::TaskFrame(id) = *alias
                    {
                        let root = same_ty_strip_copy_aliases(func, id);
                        if root != id {
                            op_roots.push((id, root));
                        }
                    }
                }
            }
            let mut hoisted = func.blocks[src_block as usize].instructions.remove(src_idx);
            if !op_roots.is_empty() {
                for_each_rvalue_operand_mut(&mut hoisted.rvalue, |op| {
                    if let MidOperandKind::Value(id) = &mut op.kind {
                        if let Some(&(_, root)) = op_roots.iter().find(|&&(old, _)| old == *id) {
                            *id = root;
                        }
                    }
                });
                if let MidRValue::Memory(
                    MidMemoryOp::Load { alias, .. } | MidMemoryOp::Store { alias, .. },
                ) = &mut hoisted.rvalue
                {
                    match alias {
                        crate::mir::mid::MidAliasClass::ContainerData(id)
                        | crate::mir::mid::MidAliasClass::TaskFrame(id) => {
                            if let Some(&(_, root)) =
                                op_roots.iter().find(|&&(old, _)| old == *id)
                            {
                                *id = root;
                            }
                        }
                        crate::mir::mid::MidAliasClass::Unknown
                        | crate::mir::mid::MidAliasClass::Stack(_) => {}
                    }
                }
            }
            append_hoisted_instruction(func, preheader, hoisted);
            rebuild_tables_and_effects(func);
            total_changed = true;
        }
    }

    total_changed
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::hir::TyKind;
    use crate::mir::{
        MirBlock, MirFuncSig, MirFunction, MirLocal, MirOperand, MirRValue, MirStmt, MirTerminator,
    };

    use super::*;

    #[test]
    fn licm_hoists_list_len_and_pure_expr_out_of_header_but_not_data_ptr_across_reserve() {
        let mir = MirFunction {
            name: "licm_loop".into(),
            sig: MirFuncSig {
                params: vec![TyKind::list_of(TyKind::Int64), TyKind::Int64],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal { id: 0, name: "xs".into(), ty: TyKind::list_of(TyKind::Int64) },
                MirLocal { id: 1, name: "k".into(), ty: TyKind::Int64 },
                MirLocal { id: 2, name: "i".into(), ty: TyKind::Int64 },
                MirLocal { id: 3, name: "n".into(), ty: TyKind::Int64 },
                MirLocal { id: 4, name: "cond".into(), ty: TyKind::Bool },
                MirLocal { id: 5, name: "inv".into(), ty: TyKind::Int64 },
                MirLocal { id: 6, name: "a".into(), ty: TyKind::Int64 },
            ],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![MirStmt::Assign(2, MirRValue::Use(MirOperand::ConstInt(0)))],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![
                        MirStmt::Assign(3, MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_list_len_known".into(),
                            args: vec![MirOperand::Local(0)],
                            arg_types: vec![TyKind::list_of(TyKind::Int64)],
                            ret_ty: TyKind::Int64,
                        }),
                        MirStmt::Assign(4, MirRValue::BinaryOp(
                            BinaryOp::Lt,
                            MirOperand::Local(2),
                            MirOperand::Local(3),
                            TyKind::Bool,
                        )),
                    ],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(4),
                        then_block: 2,
                        else_block: 3,
                    }),
                },
                MirBlock {
                    id: 2,
                    stmts: vec![
                        MirStmt::Assign(5, MirRValue::BinaryOp(
                            BinaryOp::Mul,
                            MirOperand::Local(1),
                            MirOperand::ConstInt(7),
                            TyKind::Int64,
                        )),
                        MirStmt::Assign(6, MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_typed_list_store_i64".into(),
                            args: vec![MirOperand::Local(0), MirOperand::Local(2), MirOperand::Local(5), MirOperand::ConstInt(0)],
                            arg_types: vec![TyKind::Int64; 4],
                            ret_ty: TyKind::Void,
                        }),
                        MirStmt::Assign(2, MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(2),
                            MirOperand::ConstInt(1),
                            TyKind::Int64,
                        )),
                    ],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 3,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(5))),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };
        let mut mid = MidFunction::from_mir(&mir).unwrap();
        assert!(run_mid_licm(&mut mid, &BTreeMap::new(), &BTreeMap::new()));
        mid.verify().unwrap();
        // Both `list_len_known` and `k * 7` moved into preheader `b0`.
        assert!(mid.blocks[0].instructions.len() >= 3);
        assert_eq!(mid.blocks[1].instructions.len(), 1);
    }

    #[test]
    fn licm_hoists_unmodified_managed_class_field_across_recursive_loop_call() {
        let mut layouts = BTreeMap::new();
        layouts.insert(
            "State".into(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "State".into(),
                type_id: 31,
                is_structure: false,
                header_bytes: 24,
                num_slots: 2,
                byte_size: 40,
                flags: 0,
                slot_tags: vec![crate::runtime::TAG_LIST, crate::runtime::TAG_INT],
                fields: vec![
                    crate::mir::MirFieldLayout {
                        name: "v".into(),
                        ty: TyKind::list_of(TyKind::Int64),
                        field_idx: 0,
                        slot_offset: 0,
                        num_slots: 1,
                        byte_offset: 24,
                        storage: MirFieldStorageKind::ArcPtr {
                            tag: crate::runtime::TAG_LIST,
                        },
                    },
                    crate::mir::MirFieldLayout {
                        name: "count".into(),
                        ty: TyKind::Int64,
                        field_idx: 1,
                        slot_offset: 1,
                        num_slots: 1,
                        byte_offset: 32,
                        storage: MirFieldStorageKind::ScalarI64,
                    },
                ],
            },
        );
        let st_ty = TyKind::Class("State".into());
        let list_ty = TyKind::list_of(TyKind::Int64);
        let helper = MirFunction {
            name: "touch_count".into(),
            sig: MirFuncSig {
                params: vec![st_ty.clone()],
                return_ty: TyKind::Void,
            },
            locals: vec![
                MirLocal { id: 0, name: "self".into(), ty: st_ty.clone() },
                MirLocal { id: 1, name: "t".into(), ty: TyKind::Int64 },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![MirStmt::Assign(1, MirRValue::RuntimeCall {
                    func: "talqor_intrinsic_mem_store_i64".into(),
                    args: vec![MirOperand::Local(0), MirOperand::ConstInt(32), MirOperand::ConstInt(1), MirOperand::ConstInt(1)],
                    arg_types: vec![TyKind::Int64; 4],
                    ret_ty: TyKind::Void,
                })],
                terminator: Some(MirTerminator::ReturnVoid),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };
        let loop_fn = MirFunction {
            name: "loop_reads_field".into(),
            sig: MirFuncSig {
                params: vec![st_ty.clone()],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal { id: 0, name: "self".into(), ty: st_ty },
                MirLocal { id: 1, name: "i".into(), ty: TyKind::Int64 },
                MirLocal { id: 2, name: "v".into(), ty: list_ty },
                MirLocal { id: 3, name: "cond".into(), ty: TyKind::Bool },
                MirLocal { id: 4, name: "a".into(), ty: TyKind::Int64 },
            ],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(0)))],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![
                        MirStmt::Assign(2, MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_mem_load_i64".into(),
                            args: vec![MirOperand::Local(0), MirOperand::ConstInt(24), MirOperand::ConstInt(1)],
                            arg_types: vec![TyKind::Int64; 3],
                            ret_ty: TyKind::Int64,
                        }),
                        MirStmt::Assign(3, MirRValue::BinaryOp(
                            BinaryOp::Lt,
                            MirOperand::Local(1),
                            MirOperand::ConstInt(4),
                            TyKind::Bool,
                        )),
                    ],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(3),
                        then_block: 2,
                        else_block: 3,
                    }),
                },
                MirBlock {
                    id: 2,
                    stmts: vec![
                        MirStmt::Assign(4, MirRValue::Call {
                            func: "touch_count".into(),
                            args: vec![MirOperand::Local(0)],
                            ret_ty: TyKind::Void,
                        }),
                        MirStmt::Assign(1, MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(1),
                            MirOperand::ConstInt(1),
                            TyKind::Int64,
                        )),
                    ],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 3,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(1))),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::from([2]),
        };
        let module = crate::mir::MirModule {
            functions: vec![helper, loop_fn.clone()],
            externs: vec![],
            type_layouts: layouts.clone(),
        };
        let summaries = super::super::call_summary::analyze_module_summaries(&module);
        let mut mid = MidFunction::from_mir(&loop_fn).unwrap();
        assert!(run_mid_licm(&mut mid, &layouts, &summaries));
        mid.verify().unwrap();
        // `self.v` (`MemLoadI64` at `+24`) hoisted out of loop header `b1` into preheader `b0`.
        assert_eq!(mid.blocks[1].instructions.len(), 1);
    }

    #[test]
    fn licm_hoists_body_field_when_nonnull_or_must_execute_but_blocks_nullable_0trip() {
        let mut layouts = BTreeMap::new();
        layouts.insert(
            "Holder".to_string(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Holder".into(),
                type_id: 31,
                is_structure: false,
                header_bytes: 24,
                num_slots: 2,
                byte_size: 40,
                flags: 0,
                slot_tags: vec![crate::runtime::TAG_LIST, crate::runtime::TAG_INT],
                fields: vec![
                    crate::mir::MirFieldLayout {
                        name: "v".into(),
                        ty: TyKind::list_of(TyKind::Int64),
                        field_idx: 0,
                        slot_offset: 0,
                        num_slots: 1,
                        byte_offset: 24,
                        storage: MirFieldStorageKind::ArcPtr {
                            tag: crate::runtime::TAG_LIST,
                        },
                    },
                    crate::mir::MirFieldLayout {
                        name: "count".into(),
                        ty: TyKind::Int64,
                        field_idx: 1,
                        slot_offset: 1,
                        num_slots: 1,
                        byte_offset: 32,
                        storage: MirFieldStorageKind::ScalarI64,
                    },
                ],
            },
        );
        let h_ty = TyKind::Class("Holder".into());
        let list_ty = TyKind::list_of(TyKind::Int64);

        // Case 1: `b0` dereferences `self.count` -> `self` proven non-null -> body `self.v` hoists even on 0..n loop.
        let make_case = |deref_in_b0: bool, const_upper: Option<i64>| {
            let mut b0_stmts = vec![MirStmt::Assign(2, MirRValue::Use(MirOperand::ConstInt(0)))];
            if deref_in_b0 {
                b0_stmts.push(MirStmt::Assign(
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_store_i64".into(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(32),
                            MirOperand::ConstInt(1),
                            MirOperand::ConstInt(1),
                        ],
                        arg_types: vec![TyKind::Int64; 4],
                        ret_ty: TyKind::Void,
                    },
                ));
            }
            let bound = const_upper.map_or(MirOperand::Local(1), MirOperand::ConstInt);
            MirFunction {
                name: "body_hoist".into(),
                sig: MirFuncSig {
                    params: vec![h_ty.clone(), TyKind::Int64],
                    return_ty: TyKind::Int64,
                },
                locals: vec![
                    MirLocal { id: 0, name: "self".into(), ty: h_ty.clone() },
                    MirLocal { id: 1, name: "n".into(), ty: TyKind::Int64 },
                    MirLocal { id: 2, name: "i".into(), ty: TyKind::Int64 },
                    MirLocal { id: 3, name: "cond".into(), ty: TyKind::Bool },
                    MirLocal { id: 4, name: "v".into(), ty: list_ty.clone() },
                    MirLocal { id: 5, name: "tmp".into(), ty: TyKind::Int64 },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: b0_stmts,
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![MirStmt::Assign(
                            3,
                            MirRValue::BinaryOp(
                                BinaryOp::Lt,
                                MirOperand::Local(2),
                                bound,
                                TyKind::Bool,
                            ),
                        )],
                        terminator: Some(MirTerminator::Branch {
                            cond: MirOperand::Local(3),
                            then_block: 2,
                            else_block: 3,
                        }),
                    },
                    MirBlock {
                        id: 2,
                        stmts: vec![
                            MirStmt::Assign(
                                4,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_mem_load_i64".into(),
                                    args: vec![
                                        MirOperand::Local(0),
                                        MirOperand::ConstInt(24),
                                        MirOperand::ConstInt(1),
                                    ],
                                    arg_types: vec![TyKind::Int64; 3],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                            MirStmt::Assign(
                                5,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_typed_list_load_i64".into(),
                                    args: vec![
                                        MirOperand::Local(4),
                                        MirOperand::Local(2),
                                        MirOperand::ConstInt(2),
                                    ],
                                    arg_types: vec![TyKind::Int64; 3],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                            MirStmt::Assign(
                                2,
                                MirRValue::BinaryOp(
                                    BinaryOp::Add,
                                    MirOperand::Local(2),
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
                        terminator: Some(MirTerminator::Return(MirOperand::Local(2))),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::from([4]),
            }
        };

        let mut mid_deref = MidFunction::from_mir(&make_case(true, None)).unwrap();
        assert!(run_mid_licm(&mut mid_deref, &layouts, &BTreeMap::new()));
        mid_deref.verify().unwrap();
        assert_eq!(mid_deref.blocks[2].instructions.len(), 2);

        // Case 2: No deref in `b0`, but `0 < 8` guarantees >= 1 trip -> must-execute body hoists `self.v`.
        let mut mid_must = MidFunction::from_mir(&make_case(false, Some(8))).unwrap();
        assert!(run_mid_licm(&mut mid_must, &layouts, &BTreeMap::new()));
        mid_must.verify().unwrap();
        assert_eq!(mid_must.blocks[2].instructions.len(), 2);

        // Case 3: No deref in `b0` AND unknown `n` (could be 0-trip) -> MUST NOT speculatively hoist `self.v`.
        let mut mid_0trip = MidFunction::from_mir(&make_case(false, None)).unwrap();
        assert!(!run_mid_licm(&mut mid_0trip, &layouts, &BTreeMap::new()));
        assert_eq!(mid_0trip.blocks[2].instructions.len(), 3);

        // Case 4: `b0` has `check_null == 1` deref, but body load is unchecked `check_null == 0` ->
        // MUST NOT hoist (checked deref does not abort on null; unchecked hoist would SIGSEGV).
        let mut unchecked_body = make_case(true, None);
        if let MirStmt::Assign(_, MirRValue::RuntimeCall { args, .. }) =
            &mut unchecked_body.blocks[2].stmts[0]
        {
            args[2] = MirOperand::ConstInt(0);
        }
        let mut mid_unchecked = MidFunction::from_mir(&unchecked_body).unwrap();
        assert!(!run_mid_licm(&mut mid_unchecked, &layouts, &BTreeMap::new()));
        assert_eq!(mid_unchecked.blocks[2].instructions.len(), 3);

        // Case 5: `b0` has `check_null == 1` deref followed by `talqor_clear_exception` before
        // 0-trip loop -> MUST NOT hoist `check_null == 1` body load (would re-raise cleared error).
        let mut cleared_exc = make_case(true, None);
        cleared_exc.blocks[0].stmts.push(MirStmt::Assign(
            5,
            MirRValue::RuntimeCall {
                func: "talqor_clear_exception".into(),
                args: vec![],
                arg_types: vec![],
                ret_ty: TyKind::Void,
            },
        ));
        let mut mid_cleared = MidFunction::from_mir(&cleared_exc).unwrap();
        assert!(!run_mid_licm(&mut mid_cleared, &layouts, &BTreeMap::new()));
        assert_eq!(mid_cleared.blocks[2].instructions.len(), 3);

        // Case 6: Inlined loop-body copy `self_copy = Use(self)` followed by `self_copy.v`
        // (same-type copy alias) must strip copy alias, hoist `self.v` to preheader, and verify.
        let mut copy_case = make_case(true, None);
        copy_case.locals.push(MirLocal {
            id: 6,
            name: "self_copy".into(),
            ty: h_ty,
        });
        copy_case.moved_locals.insert(6);
        copy_case.blocks[2].stmts.insert(
            0,
            MirStmt::Assign(6, MirRValue::Use(MirOperand::Local(0))),
        );
        if let MirStmt::Assign(_, MirRValue::RuntimeCall { args, .. }) =
            &mut copy_case.blocks[2].stmts[1]
        {
            args[0] = MirOperand::Local(6);
        }
        let mut mid_copy = MidFunction::from_mir(&copy_case).unwrap();
        assert!(
            run_mid_licm(&mut mid_copy, &layouts, &BTreeMap::new()),
            "in-loop copy alias of invariant self must not block body field hoisting"
        );
        mid_copy.verify().unwrap();
        assert!(mid_copy.blocks[0].instructions.iter().any(|inst| matches!(
            &inst.rvalue,
            MidRValue::RuntimeCall { func, .. } if func == "talqor_intrinsic_mem_load_i64"
        )));
    }
}
