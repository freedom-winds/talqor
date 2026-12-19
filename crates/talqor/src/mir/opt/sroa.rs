use std::collections::BTreeMap;

use crate::ast::BinaryOp;
use crate::hir::TyKind;
use crate::mir::{
    BlockId, LocalId, MirFieldStorageKind, MirFunction, MirLocal, MirModule, MirOperand, MirRValue,
    MirStmt, MirTypeLayout,
};
use crate::runtime::{ARC_STORE_FLAG_RETAIN_NEW, ARC_STORE_FLAG_SKIP_RELEASE_OLD};

use super::analysis::{analyze_control_flow, analyze_loops, DominatorTree};
use super::call_summary::{analyze_module_summaries, CallSummary};
use super::escape_v2::{analyze_escape_v2, analyze_escape_v2_with_context};
use super::liveness::analyze_function_liveness;
use super::pass::{MirPass, OptLevel, PassContext, PassResult};

#[derive(Debug, Default)]
pub struct ScalarReplacementPass;

impl MirPass for ScalarReplacementPass {
    fn name(&self) -> &'static str {
        "sroa"
    }

    fn run(&self, module: &mut MirModule, ctx: &mut PassContext) -> PassResult {
        if ctx.opt_level != OptLevel::O2 || !ctx.enable_sroa {
            return PassResult::unchanged();
        }

        let mut changed = false;
        let summaries = if ctx.enable_ownership_opt {
            Some(analyze_module_summaries(module))
        } else {
            None
        };
        let type_layouts = &module.type_layouts;
        for func in &mut module.functions {
            changed |= scalar_replace_function(func, type_layouts);
            if let Some(ref summaries) = summaries {
                changed |= scalar_replace_function_cross_block(func, type_layouts, summaries);
            }
        }

        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

#[derive(Debug, Clone)]
struct FieldValue {
    data: MirOperand,
    ty: TyKind,
    tag: Option<i64>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AggregateKind {
    Object,
    FixedLayout,
    Tuple,
    Closure,
}

#[derive(Debug, Clone)]
struct AggregateCandidate {
    root: LocalId,
    kind: AggregateKind,
    size: Option<i64>,
    function: Option<MirOperand>,
    is_obj_alloc_fixed: bool,
}

fn scalar_replace_function(
    func: &mut MirFunction,
    type_layouts: &BTreeMap<String, crate::mir::MirTypeLayout>,
) -> bool {
    let escape = analyze_escape_v2(func);
    if escape.pointer_locals.is_empty() {
        return false;
    }

    let mut changed = false;
    for block_idx in 0..func.blocks.len() {
        let candidates = block_candidates(func, block_idx as u32, &escape, type_layouts);
        if candidates.is_empty() {
            continue;
        }
        changed |= scalar_replace_block(func, block_idx, &candidates);
    }

    changed
}

fn block_candidates(
    func: &MirFunction,
    block_id: u32,
    escape: &super::escape_v2::EscapeAnalysis,
    type_layouts: &BTreeMap<String, crate::mir::MirTypeLayout>,
) -> BTreeMap<LocalId, AggregateCandidate> {
    let mut candidates = BTreeMap::new();
    let block = &func.blocks[block_id as usize];

    for (alloc_stmt_idx, stmt) in block.stmts.iter().enumerate() {
        let MirStmt::Assign(dst, rvalue) = stmt;
        let Some((kind, size, function, is_obj_alloc_fixed)) = aggregate_allocation(rvalue) else {
            continue;
        };
        if (*dst as usize) < func.sig.params.len() || assignment_count(func, *dst) != 1 {
            continue;
        }
        if kind == AggregateKind::FixedLayout && layout_blocks_fixed_sroa(func, *dst, type_layouts)
        {
            continue;
        }
        if kind == AggregateKind::Closure
            && function
                .as_ref()
                .is_some_and(|op| !operand_ty(func, op).is_some_and(|ty| !ty.is_pointer()))
        {
            continue;
        }
        if !escape.is_non_escaping(*dst) {
            continue;
        }
        let candidate = AggregateCandidate {
            root: *dst,
            kind,
            size,
            function,
            is_obj_alloc_fixed,
        };
        if all_uses_are_block_local_and_supported(func, block_id, alloc_stmt_idx, *dst, kind)
            && candidate_has_replayable_fields(func, block_id, alloc_stmt_idx, &candidate)
        {
            candidates.insert(*dst, candidate);
        }
    }

    candidates
}

fn assignment_count(func: &MirFunction, needle: LocalId) -> usize {
    func.blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|MirStmt::Assign(dst, _)| *dst == needle)
        .count()
}

fn layout_blocks_fixed_sroa(
    func: &MirFunction,
    dst: LocalId,
    type_layouts: &BTreeMap<String, crate::mir::MirTypeLayout>,
) -> bool {
    let Some(local) = func.locals.get(dst as usize) else {
        return true;
    };
    match &local.ty {
        TyKind::Class(name) | TyKind::Enum(name) => type_layouts
            .get(name)
            .is_some_and(|layout| layout.has_arc_or_dynamic_slots()),
        TyKind::Object => false,
        _ => true,
    }
}

fn aggregate_allocation(
    rvalue: &MirRValue,
) -> Option<(AggregateKind, Option<i64>, Option<MirOperand>, bool)> {
    let MirRValue::RuntimeCall { func, args, .. } = rvalue else {
        return None;
    };
    match func.as_str() {
        "talqor_obj_new" | "talqor_struct_new" => {
            let size = args.get(1).and_then(const_int_operand);
            Some((AggregateKind::Object, size, None, false))
        }
        "talqor_intrinsic_obj_alloc_fixed" if args.len() == 2 => {
            let size = args.get(1).and_then(const_int_operand);
            Some((AggregateKind::FixedLayout, size, None, true))
        }
        "talqor_intrinsic_struct_stack_alloc" if args.len() == 3 => {
            let size = args.get(2).and_then(const_int_operand);
            Some((AggregateKind::FixedLayout, size, None, false))
        }
        "talqor_tuple_new" => {
            let size = args.first().and_then(const_int_operand);
            Some((AggregateKind::Tuple, size, None, false))
        }
        "talqor_closure_new" => Some((
            AggregateKind::Closure,
            args.get(1).and_then(const_int_operand),
            args.first().cloned(),
            false,
        )),
        _ => None,
    }
}

fn all_uses_are_block_local_and_supported(
    func: &MirFunction,
    block_id: u32,
    alloc_stmt_idx: usize,
    candidate: LocalId,
    kind: AggregateKind,
) -> bool {
    for block in &func.blocks {
        for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
            let MirStmt::Assign(dst, rvalue) = stmt;
            if block.id == block_id && stmt_idx == alloc_stmt_idx {
                if rvalue_uses_local(rvalue, candidate) {
                    return false;
                }
                continue;
            }
            if !rvalue_uses_local(rvalue, candidate) {
                continue;
            }
            if block.id != block_id || stmt_idx < alloc_stmt_idx {
                return false;
            }
            if is_dead_pointer_alias(func, *dst, rvalue, candidate) {
                continue;
            }
            if !supported_aggregate_use(rvalue, candidate, kind) {
                return false;
            }
        }
        if let Some(term) = &block.terminator {
            if super::liveness::locals_used_in_terminator(term).contains(&candidate) {
                return false;
            }
        }
    }
    true
}

fn supported_aggregate_use(rvalue: &MirRValue, candidate: LocalId, kind: AggregateKind) -> bool {
    let MirRValue::RuntimeCall { func, args, .. } = rvalue else {
        return false;
    };
    let Some(MirOperand::Local(root)) = args.first() else {
        return false;
    };
    if *root != candidate
        || args[1..]
            .iter()
            .any(|arg| matches!(arg, MirOperand::Local(local) if *local == candidate))
    {
        return false;
    }
    match kind {
        AggregateKind::Object => matches!(
            func.as_str(),
            "talqor_obj_set"
                | "talqor_obj_set_f64"
                | "talqor_obj_set_tag"
                | "talqor_obj_get"
                | "talqor_obj_get_f64"
        ),
        AggregateKind::FixedLayout => matches!(
            func.as_str(),
            "talqor_intrinsic_mem_store_i64"
                | "talqor_intrinsic_mem_store_f64"
                | "talqor_intrinsic_mem_load_i64"
                | "talqor_intrinsic_mem_load_f64"
        ),
        AggregateKind::Tuple => matches!(
            func.as_str(),
            "talqor_tuple_set"
                | "talqor_tuple_set_f64"
                | "talqor_tuple_get_tag"
                | "talqor_tuple_get_data"
                | "talqor_tuple_get_data_f64"
                | "talqor_tuple_len"
        ),
        AggregateKind::Closure => matches!(
            func.as_str(),
            "talqor_closure_set_env"
                | "talqor_closure_set_env_tag"
                | "talqor_closure_get_env"
                | "talqor_closure_get_func"
        ),
    }
}

fn candidate_has_replayable_fields(
    func: &MirFunction,
    block_id: u32,
    alloc_stmt_idx: usize,
    candidate: &AggregateCandidate,
) -> bool {
    let mut fields = BTreeMap::<i64, FieldValue>::new();
    for (stmt_idx, stmt) in func.blocks[block_id as usize].stmts.iter().enumerate() {
        if stmt_idx == alloc_stmt_idx {
            continue;
        }
        let MirStmt::Assign(dst, rvalue) = stmt;
        if !rvalue_uses_local(rvalue, candidate.root) {
            continue;
        }
        if is_dead_pointer_alias(func, *dst, rvalue, candidate.root) {
            continue;
        }
        let Some(dst_ty) = func.locals.get(*dst as usize).map(|local| &local.ty) else {
            return false;
        };
        if !replay_aggregate_call(func, dst_ty, rvalue, candidate, &mut fields).unwrap_or(false) {
            return false;
        }
    }
    true
}

fn scalar_replace_block(
    func: &mut MirFunction,
    block_idx: usize,
    candidates: &BTreeMap<LocalId, AggregateCandidate>,
) -> bool {
    let mut changed = false;
    let mut active_candidates = candidates.clone();
    let mut fields = BTreeMap::<(LocalId, i64), FieldValue>::new();
    let mut def_counts = BTreeMap::<LocalId, usize>::new();
    for block in &func.blocks {
        for MirStmt::Assign(dst, _) in &block.stmts {
            *def_counts.entry(*dst).or_insert(0) += 1;
        }
    }
    let mut new_stmts = Vec::with_capacity(func.blocks[block_idx].stmts.len());
    let old_stmts = std::mem::take(&mut func.blocks[block_idx].stmts);

    for (stmt_idx, stmt) in old_stmts.iter().enumerate() {
        let MirStmt::Assign(dst, rvalue) = stmt;
        if let Some(candidate) = active_candidates.get(dst).cloned() {
            if aggregate_allocation(rvalue).is_some() {
                if candidate.kind == AggregateKind::Closure {
                    if let Some(MirOperand::Local(fn_local)) = candidate.function {
                        if local_assigned_after(&old_stmts, stmt_idx, fn_local) {
                            if let Some(snap_op) =
                                push_snapshot_local(&mut func.locals, &mut new_stmts, fn_local)
                            {
                                if let Some(entry) = active_candidates.get_mut(dst) {
                                    entry.function = Some(snap_op);
                                }
                            }
                        }
                    }
                }
                if candidate.is_obj_alloc_fixed {
                    func.moved_locals.insert(candidate.root);
                }
                changed = true;
                continue;
            }
        }
        if let Some(alias_candidate) =
            matched_candidate_pointer_alias(func, &old_stmts, *dst, rvalue, &active_candidates)
        {
            if alias_candidate.is_obj_alloc_fixed
                && (*dst as usize) >= func.sig.params.len()
                && def_counts.get(dst).copied().unwrap_or(0) == 1
            {
                func.moved_locals.insert(*dst);
            }
            changed = true;
            continue;
        }

        let maybe_snap_data = store_data_local_needing_snapshot(
            rvalue,
            &active_candidates,
            &old_stmts,
            stmt_idx,
        )
        .and_then(|src| push_snapshot_local(&mut func.locals, &mut new_stmts, src));

        if let Some((_, replacement)) = func
            .locals
            .get(*dst as usize)
            .map(|local| local.ty.clone())
            .and_then(|dst_ty| {
                rewrite_or_record_aggregate_call(
                    func,
                    &dst_ty,
                    rvalue,
                    &active_candidates,
                    &mut fields,
                    maybe_snap_data,
                )
            })
        {
            changed = true;
            if let Some(replacement) = replacement {
                new_stmts.push(MirStmt::Assign(*dst, replacement));
            }
        } else {
            new_stmts.push(stmt.clone());
        }
    }

    func.blocks[block_idx].stmts = new_stmts;
    changed
}

fn local_assigned_after(stmts: &[MirStmt], stmt_idx: usize, needle: LocalId) -> bool {
    stmts
        .get(stmt_idx + 1..)
        .is_some_and(|tail| tail.iter().any(|MirStmt::Assign(dst, _)| *dst == needle))
}

fn push_snapshot_local(
    locals: &mut Vec<MirLocal>,
    new_stmts: &mut Vec<MirStmt>,
    src: LocalId,
) -> Option<MirOperand> {
    let ty = locals.get(src as usize)?.ty.clone();
    if ty.is_pointer() {
        return None;
    }
    let id = locals.len() as LocalId;
    locals.push(MirLocal {
        id,
        name: format!("_sroa_snap_{id}"),
        ty,
    });
    new_stmts.push(MirStmt::Assign(id, MirRValue::Use(MirOperand::Local(src))));
    Some(MirOperand::Local(id))
}

fn store_data_local_needing_snapshot(
    rvalue: &MirRValue,
    candidates: &BTreeMap<LocalId, AggregateCandidate>,
    stmts: &[MirStmt],
    stmt_idx: usize,
) -> Option<LocalId> {
    let MirRValue::RuntimeCall {
        func: callee, args, ..
    } = rvalue
    else {
        return None;
    };
    let MirOperand::Local(root) = args.first()? else {
        return None;
    };
    let candidate = candidates.get(root)?;
    let data_arg = match (candidate.kind, callee.as_str()) {
        (AggregateKind::Object, "talqor_obj_set" | "talqor_obj_set_f64") => args.get(2)?,
        (
            AggregateKind::FixedLayout,
            "talqor_intrinsic_mem_store_i64" | "talqor_intrinsic_mem_store_f64",
        ) => args.get(2)?,
        (AggregateKind::Tuple, "talqor_tuple_set") => args.get(3)?,
        (AggregateKind::Tuple, "talqor_tuple_set_f64") => args.get(2)?,
        (AggregateKind::Closure, "talqor_closure_set_env") => args.get(2)?,
        _ => return None,
    };
    let MirOperand::Local(src) = data_arg else {
        return None;
    };
    local_assigned_after(stmts, stmt_idx, *src).then_some(*src)
}

fn rewrite_or_record_aggregate_call(
    func: &MirFunction,
    dst_ty: &TyKind,
    rvalue: &MirRValue,
    candidates: &BTreeMap<LocalId, AggregateCandidate>,
    fields: &mut BTreeMap<(LocalId, i64), FieldValue>,
    snapshotted_data: Option<MirOperand>,
) -> Option<(LocalId, Option<MirRValue>)> {
    let MirRValue::RuntimeCall {
        func: callee, args, ..
    } = rvalue
    else {
        return None;
    };
    let MirOperand::Local(root) = args.first()? else {
        return None;
    };
    let candidate = candidates.get(root)?;
    let idx = args.get(1).and_then(const_int_operand);

    match (candidate.kind, callee.as_str()) {
        (AggregateKind::Object, "talqor_obj_set") => {
            let idx = idx?;
            let raw_data = args.get(2)?;
            let field_ty = operand_ty(func, raw_data)?;
            if !matches!(field_ty, TyKind::Int64 | TyKind::Bool) {
                return None;
            }
            let data = snapshotted_data.unwrap_or_else(|| raw_data.clone());
            fields.insert(
                (candidate.root, idx),
                FieldValue {
                    data,
                    ty: field_ty,
                    tag: None,
                },
            );
            Some((candidate.root, None))
        }
        (AggregateKind::Object, "talqor_obj_set_f64") => {
            let idx = idx?;
            let raw_data = args.get(2)?;
            if !operand_has_ty(func, raw_data, &TyKind::Float64) {
                return None;
            }
            let data = snapshotted_data.unwrap_or_else(|| raw_data.clone());
            fields.insert(
                (candidate.root, idx),
                FieldValue {
                    data,
                    ty: TyKind::Float64,
                    tag: Some(crate::runtime::TAG_FLOAT),
                },
            );
            Some((candidate.root, None))
        }
        (AggregateKind::Object, "talqor_obj_set_tag") => {
            let idx = idx?;
            let tag = args.get(2).and_then(const_int_operand)?;
            if let Some(field) = fields.get_mut(&(candidate.root, idx)) {
                field.tag = Some(tag);
                Some((candidate.root, None))
            } else {
                None
            }
        }
        (AggregateKind::Object, "talqor_obj_get") => {
            let idx = idx?;
            let field = fields.get(&(candidate.root, idx))?;
            if field.ty == TyKind::Float64 {
                return None;
            }
            Some((
                candidate.root,
                Some(coerce_sroa_read_rvalue(func, &field.data, dst_ty)?),
            ))
        }
        (AggregateKind::Object, "talqor_obj_get_f64") => {
            let idx = idx?;
            let field = fields.get(&(candidate.root, idx))?;
            if field.ty != TyKind::Float64 {
                return None;
            }
            Some((
                candidate.root,
                Some(coerce_sroa_read_rvalue(func, &field.data, dst_ty)?),
            ))
        }
        (AggregateKind::FixedLayout, "talqor_intrinsic_mem_store_i64") => {
            if args.len() != 4 || args.get(3).and_then(const_int_operand).is_none() {
                return None;
            }
            let off = idx.filter(|off| *off >= 0)?;
            if has_overlapping_fixed_offset(fields, candidate.root, off) {
                return None;
            }
            let raw_data = args.get(2)?;
            let field_ty = operand_ty(func, raw_data)?;
            if !matches!(field_ty, TyKind::Int64 | TyKind::Bool) {
                return None;
            }
            let data = snapshotted_data.unwrap_or_else(|| raw_data.clone());
            fields.insert(
                (candidate.root, off),
                FieldValue {
                    data,
                    ty: field_ty,
                    tag: None,
                },
            );
            Some((candidate.root, None))
        }
        (AggregateKind::FixedLayout, "talqor_intrinsic_mem_store_f64") => {
            if args.len() != 4 || args.get(3).and_then(const_int_operand).is_none() {
                return None;
            }
            let off = idx.filter(|off| *off >= 0)?;
            if has_overlapping_fixed_offset(fields, candidate.root, off) {
                return None;
            }
            let raw_data = args.get(2)?;
            if !operand_has_ty(func, raw_data, &TyKind::Float64) {
                return None;
            }
            let data = snapshotted_data.unwrap_or_else(|| raw_data.clone());
            fields.insert(
                (candidate.root, off),
                FieldValue {
                    data,
                    ty: TyKind::Float64,
                    tag: Some(crate::runtime::TAG_FLOAT),
                },
            );
            Some((candidate.root, None))
        }
        (AggregateKind::FixedLayout, "talqor_intrinsic_mem_load_i64") => {
            if args.len() != 3 || args.get(2).and_then(const_int_operand).is_none() {
                return None;
            }
            let off = idx.filter(|off| *off >= 0)?;
            let field = fields.get(&(candidate.root, off))?;
            if field.ty == TyKind::Float64 {
                return None;
            }
            Some((
                candidate.root,
                Some(coerce_sroa_read_rvalue(func, &field.data, dst_ty)?),
            ))
        }
        (AggregateKind::FixedLayout, "talqor_intrinsic_mem_load_f64") => {
            if args.len() != 3 || args.get(2).and_then(const_int_operand).is_none() {
                return None;
            }
            let off = idx.filter(|off| *off >= 0)?;
            let field = fields.get(&(candidate.root, off))?;
            if field.ty != TyKind::Float64 {
                return None;
            }
            Some((
                candidate.root,
                Some(coerce_sroa_read_rvalue(func, &field.data, dst_ty)?),
            ))
        }
        (AggregateKind::Tuple, "talqor_tuple_set") => {
            let idx = idx?;
            let tag = args.get(2).and_then(const_int_operand)?;
            let raw_data = args.get(3)?;
            let field_ty = operand_ty(func, raw_data)?;
            if !matches!(field_ty, TyKind::Int64 | TyKind::Bool) {
                return None;
            }
            let data = snapshotted_data.unwrap_or_else(|| raw_data.clone());
            fields.insert(
                (candidate.root, idx),
                FieldValue {
                    data,
                    ty: field_ty,
                    tag: Some(tag),
                },
            );
            Some((candidate.root, None))
        }
        (AggregateKind::Tuple, "talqor_tuple_set_f64") => {
            let idx = idx?;
            let raw_data = args.get(2)?;
            if !operand_has_ty(func, raw_data, &TyKind::Float64) {
                return None;
            }
            let data = snapshotted_data.unwrap_or_else(|| raw_data.clone());
            fields.insert(
                (candidate.root, idx),
                FieldValue {
                    data,
                    ty: TyKind::Float64,
                    tag: Some(crate::runtime::TAG_FLOAT),
                },
            );
            Some((candidate.root, None))
        }
        (AggregateKind::Tuple, "talqor_tuple_get_tag") => {
            let idx = idx?;
            let field = fields.get(&(candidate.root, idx))?;
            let tag_op = MirOperand::ConstInt(field.tag?);
            Some((
                candidate.root,
                Some(coerce_sroa_read_rvalue(func, &tag_op, dst_ty)?),
            ))
        }
        (AggregateKind::Tuple, "talqor_tuple_get_data") => {
            let idx = idx?;
            let field = fields.get(&(candidate.root, idx))?;
            if field.ty == TyKind::Float64 {
                return None;
            }
            Some((
                candidate.root,
                Some(coerce_sroa_read_rvalue(func, &field.data, dst_ty)?),
            ))
        }
        (AggregateKind::Tuple, "talqor_tuple_get_data_f64") => {
            let idx = idx?;
            let field = fields.get(&(candidate.root, idx))?;
            if field.ty != TyKind::Float64 {
                return None;
            }
            Some((
                candidate.root,
                Some(coerce_sroa_read_rvalue(func, &field.data, dst_ty)?),
            ))
        }
        (AggregateKind::Tuple, "talqor_tuple_len") => {
            let len_op = MirOperand::ConstInt(candidate.size?);
            Some((
                candidate.root,
                Some(coerce_sroa_read_rvalue(func, &len_op, dst_ty)?),
            ))
        }
        (AggregateKind::Closure, "talqor_closure_set_env") => {
            let idx = idx?;
            let raw_data = args.get(2)?;
            let field_ty = operand_ty(func, raw_data)?;
            if !matches!(field_ty, TyKind::Int64 | TyKind::Bool) {
                return None;
            }
            let data = snapshotted_data.unwrap_or_else(|| raw_data.clone());
            fields.insert(
                (candidate.root, idx),
                FieldValue {
                    data,
                    ty: field_ty,
                    tag: None,
                },
            );
            Some((candidate.root, None))
        }
        (AggregateKind::Closure, "talqor_closure_set_env_tag") => {
            let idx = idx?;
            let tag = args.get(2).and_then(const_int_operand)?;
            let field = fields.get_mut(&(candidate.root, idx))?;
            field.tag = Some(tag);
            Some((candidate.root, None))
        }
        (AggregateKind::Closure, "talqor_closure_get_env") => {
            let idx = idx?;
            let field = fields.get(&(candidate.root, idx))?;
            if field.ty == TyKind::Float64 {
                return None;
            }
            Some((
                candidate.root,
                Some(coerce_sroa_read_rvalue(func, &field.data, dst_ty)?),
            ))
        }
        (AggregateKind::Closure, "talqor_closure_get_func") => {
            let fn_op = candidate.function.as_ref()?;
            Some((
                candidate.root,
                Some(coerce_sroa_read_rvalue(func, fn_op, dst_ty)?),
            ))
        }
        _ => None,
    }
}

fn has_overlapping_fixed_offset(
    fields: &BTreeMap<(LocalId, i64), FieldValue>,
    root: LocalId,
    off: i64,
) -> bool {
    fields
        .keys()
        .any(|&(r, prev_off)| r == root && prev_off != off && prev_off.abs_diff(off) < 8)
}

fn coerce_sroa_read_rvalue(
    func: &MirFunction,
    operand: &MirOperand,
    dst_ty: &TyKind,
) -> Option<MirRValue> {
    let src_ty = operand_ty(func, operand)?;
    if &src_ty == dst_ty {
        return Some(MirRValue::Use(operand.clone()));
    }
    match (&src_ty, dst_ty) {
        (TyKind::Int64, TyKind::Bool) => Some(MirRValue::BinaryOp(
            crate::ast::BinaryOp::Ne,
            operand.clone(),
            MirOperand::ConstInt(0),
            TyKind::Bool,
        )),
        (TyKind::Bool, TyKind::Int64) => match operand {
            MirOperand::ConstBool(value) => {
                Some(MirRValue::Use(MirOperand::ConstInt(i64::from(*value))))
            }
            _ => None,
        },
        _ => None,
    }
}

fn replay_aggregate_call(
    func: &MirFunction,
    dst_ty: &TyKind,
    rvalue: &MirRValue,
    candidate: &AggregateCandidate,
    fields: &mut BTreeMap<i64, FieldValue>,
) -> Option<bool> {
    let mut keyed = fields
        .iter()
        .map(|(idx, value)| ((candidate.root, *idx), value.clone()))
        .collect::<BTreeMap<_, _>>();
    let map = BTreeMap::from([(candidate.root, candidate.clone())]);
    let result = rewrite_or_record_aggregate_call(func, dst_ty, rvalue, &map, &mut keyed, None)?;
    *fields = keyed
        .into_iter()
        .filter_map(|((root, idx), value)| (root == candidate.root).then_some((idx, value)))
        .collect();
    Some(result.0 == candidate.root)
}

fn rvalue_uses_local(rvalue: &MirRValue, needle: LocalId) -> bool {
    super::liveness::locals_used_in_rvalue(rvalue).contains(&needle)
}

fn is_dead_pointer_alias(
    func: &MirFunction,
    dst: LocalId,
    rvalue: &MirRValue,
    candidate: LocalId,
) -> bool {
    is_alias_of_candidate(func, dst, rvalue, candidate) && !local_used(func, dst)
}

fn matched_candidate_pointer_alias<'a>(
    func: &MirFunction,
    block_stmts: &[MirStmt],
    dst: LocalId,
    rvalue: &MirRValue,
    candidates: &'a BTreeMap<LocalId, AggregateCandidate>,
) -> Option<&'a AggregateCandidate> {
    let used_in_current_block = block_stmts
        .iter()
        .any(|MirStmt::Assign(_, rv)| rvalue_uses_local(rv, dst));
    if used_in_current_block || local_used(func, dst) {
        return None;
    }
    candidates
        .values()
        .find(|candidate| is_alias_of_candidate(func, dst, rvalue, candidate.root))
}

fn is_alias_of_candidate(
    func: &MirFunction,
    dst: LocalId,
    rvalue: &MirRValue,
    candidate: LocalId,
) -> bool {
    matches!(
        rvalue,
        MirRValue::Use(MirOperand::Local(src)) if *src == candidate
    ) && func
        .locals
        .get(dst as usize)
        .is_some_and(|local| local.ty.is_pointer())
}

fn local_used(func: &MirFunction, needle: LocalId) -> bool {
    func.blocks.iter().any(|block| {
        block.stmts.iter().any(|stmt| {
            let MirStmt::Assign(_, rvalue) = stmt;
            super::liveness::locals_used_in_rvalue(rvalue).contains(&needle)
        }) || block
            .terminator
            .as_ref()
            .is_some_and(|term| super::liveness::locals_used_in_terminator(term).contains(&needle))
    })
}

fn const_int_operand(operand: &MirOperand) -> Option<i64> {
    match operand {
        MirOperand::ConstInt(value) => Some(*value),
        MirOperand::Local(_) | MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => None,
    }
}

fn operand_has_ty(func: &MirFunction, operand: &MirOperand, expected: &TyKind) -> bool {
    operand_ty(func, operand).as_ref() == Some(expected)
}

fn operand_ty(func: &MirFunction, operand: &MirOperand) -> Option<TyKind> {
    match operand {
        MirOperand::ConstInt(_) => Some(TyKind::Int64),
        MirOperand::ConstFloat(_) => Some(TyKind::Float64),
        MirOperand::ConstBool(_) => Some(TyKind::Bool),
        MirOperand::Local(local) => func.locals.get(*local as usize).map(|info| info.ty.clone()),
    }
}

// ---------------------------------------------------------------------------
// T4: Cross-block SROA for fixed-layout heap classes (incl. static ARC slots)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum PromotedSlotKind {
    ScalarI64,
    ScalarF64,
    ArcPtr { tag: i64, ty: TyKind },
}

fn scalar_replace_function_cross_block(
    func: &mut MirFunction,
    type_layouts: &BTreeMap<String, MirTypeLayout>,
    summaries: &BTreeMap<String, CallSummary>,
) -> bool {
    if func.blocks.is_empty() || func.is_async_resume || type_layouts.is_empty() {
        return false;
    }

    let mut any_changed = false;
    loop {
        let escape = analyze_escape_v2_with_context(func, Some(type_layouts), Some(summaries));
        if escape.pointer_locals.is_empty() {
            break;
        }
        let cfg = analyze_control_flow(func);
        let dom = DominatorTree::compute(func, &cfg);
        let loops = analyze_loops(func, &cfg, &dom);
        let liveness = analyze_function_liveness(func);

        let mut promoted = false;
        'scan: for ab in 0..func.blocks.len() {
            for ai in 0..func.blocks[ab].stmts.len() {
                let MirStmt::Assign(root, rvalue) = &func.blocks[ab].stmts[ai];
                let root = *root;
                let is_fixed_alloc = matches!(
                    rvalue,
                    MirRValue::RuntimeCall { func: name, args, .. }
                        if name == "talqor_intrinsic_obj_alloc_fixed" && args.len() == 2
                );
                if !is_fixed_alloc {
                    continue;
                }
                if (root as usize) < func.sig.params.len() || assignment_count(func, root) != 1 {
                    continue;
                }
                if !escape.is_non_escaping(root) || escape.has_aliases(root) {
                    continue;
                }
                if rvalue_uses_local(rvalue, root) {
                    continue;
                }
                let Some(TyKind::Class(class_name)) = func.locals.get(root as usize).map(|l| &l.ty)
                else {
                    continue;
                };
                let Some(layout) = type_layouts.get(class_name) else {
                    continue;
                };
                if layout.is_structure {
                    continue;
                }

                // Require exclusively scalar (`i64`/`f64`/`bool`) and static `ArcPtr` fields.
                let mut slot_specs: BTreeMap<i64, PromotedSlotKind> = BTreeMap::new();
                let mut layout_ok = true;
                for field in &layout.fields {
                    match &field.storage {
                        MirFieldStorageKind::ScalarI64 | MirFieldStorageKind::ScalarBool => {
                            slot_specs.insert(field.byte_offset, PromotedSlotKind::ScalarI64);
                        }
                        MirFieldStorageKind::ScalarF64 => {
                            slot_specs.insert(field.byte_offset, PromotedSlotKind::ScalarF64);
                        }
                        MirFieldStorageKind::ArcPtr { tag } => {
                            if crate::codegen::arc_cleanup_tag(&field.ty) != Some(*tag) {
                                layout_ok = false;
                                break;
                            }
                            slot_specs.insert(
                                field.byte_offset,
                                PromotedSlotKind::ArcPtr {
                                    tag: *tag,
                                    ty: field.ty.clone(),
                                },
                            );
                        }
                        MirFieldStorageKind::WeakPtr
                        | MirFieldStorageKind::ScalarNullable
                        | MirFieldStorageKind::DynamicAny
                        | MirFieldStorageKind::EnumPayload { .. }
                        | MirFieldStorageKind::InlineStruct { .. } => {
                            layout_ok = false;
                            break;
                        }
                    }
                }
                if !layout_ok || slot_specs.is_empty() {
                    continue;
                }

                // Reject candidates live across any enclosing loop latch back-edge
                // (except when the only loop-header use is a pre-overwrite `talqor_arc_release`).
                let enclosing_loops: Vec<usize> = loops
                    .iter()
                    .enumerate()
                    .filter_map(|(li, info)| info.body.contains(&(ab as BlockId)).then_some(li))
                    .collect();
                let live_across_loop = enclosing_loops.iter().any(|&li| {
                    let hdr = loops[li].header as usize;
                    liveness.live_in[hdr].contains(&root)
                        && !is_only_released_before_redef(func, hdr, root)
                });
                if live_across_loop {
                    continue;
                }

                // Validate every use across all blocks (strictly dominated, same enclosing loops).
                let mut uses_ok = true;
                'uses: for (ub, blk) in func.blocks.iter().enumerate() {
                    for (ui, stmt) in blk.stmts.iter().enumerate() {
                        if ub == ab && ui == ai {
                            continue;
                        }
                        let MirStmt::Assign(dst, rv) = stmt;
                        if !rvalue_uses_local(rv, root) {
                            continue;
                        }
                        // Allow pre-overwrite `talqor_arc_release(_, root)` inside enclosing loop.
                        let is_release = matches!(
                            rv,
                            MirRValue::RuntimeCall { func: name, args, .. }
                                if name == "talqor_arc_release"
                                    && matches!(
                                        args.as_slice(),
                                        [tag_op, MirOperand::Local(l)]
                                            if *l == root && *tag_op != MirOperand::Local(root)
                                    )
                        );
                        if is_release {
                            if !enclosing_loops.iter().all(|&li| loops[li].body.contains(&(ub as BlockId))) {
                                uses_ok = false;
                                break 'uses;
                            }
                            continue;
                        }
                        let dominated = if ub == ab {
                            ui > ai
                        } else {
                            dom.dominates(ab as BlockId, ub as BlockId)
                        };
                        if !dominated
                            || !enclosing_loops
                                .iter()
                                .all(|&li| loops[li].body.contains(&(ub as BlockId)))
                        {
                            uses_ok = false;
                            break 'uses;
                        }
                        let dst_ty = match func.locals.get(*dst as usize) {
                            Some(l) => &l.ty,
                            None => {
                                uses_ok = false;
                                break 'uses;
                            }
                        };
                        if !is_supported_cross_block_use(func, root, rv, dst_ty, &slot_specs) {
                            uses_ok = false;
                            break 'uses;
                        }
                    }
                    if blk
                        .terminator
                        .as_ref()
                        .is_some_and(|t| super::liveness::locals_used_in_terminator(t).contains(&root))
                    {
                        uses_ok = false;
                        break 'uses;
                    }
                }
                if !uses_ok {
                    continue;
                }

                // Allocate one fresh `MirLocal` per field offset.
                let in_loop = !enclosing_loops.is_empty();
                let mut slot_locals: BTreeMap<i64, LocalId> = BTreeMap::new();
                for (&off, spec) in &slot_specs {
                    let ty = match spec {
                        PromotedSlotKind::ScalarI64 => TyKind::Int64,
                        PromotedSlotKind::ScalarF64 => TyKind::Float64,
                        PromotedSlotKind::ArcPtr { ty, .. } => ty.clone(),
                    };
                    let id = func.locals.len() as LocalId;
                    func.locals.push(MirLocal {
                        id,
                        name: format!("__sroa_{root}_o{off}_{id}"),
                        ty,
                    });
                    slot_locals.insert(off, id);
                }

                // Rewrite all blocks.
                for b_idx in 0..func.blocks.len() {
                    let old_stmts = std::mem::take(&mut func.blocks[b_idx].stmts);
                    let mut new_stmts = Vec::with_capacity(old_stmts.len());
                    for (s_idx, stmt) in old_stmts.into_iter().enumerate() {
                        if b_idx == ab && s_idx == ai {
                            // Re-zero every promoted slot at the replaced allocation site;
                            // release prior iteration's ARC slots when inside a loop (`#43` §1).
                            for (&off, spec) in &slot_specs {
                                let sl = slot_locals[&off];
                                match spec {
                                    PromotedSlotKind::ScalarI64 => {
                                        new_stmts.push(MirStmt::Assign(
                                            sl,
                                            MirRValue::Use(MirOperand::ConstInt(0)),
                                        ));
                                    }
                                    PromotedSlotKind::ScalarF64 => {
                                        new_stmts.push(MirStmt::Assign(
                                            sl,
                                            MirRValue::Use(MirOperand::ConstFloat(0.0)),
                                        ));
                                    }
                                    PromotedSlotKind::ArcPtr { tag, .. } => {
                                        if in_loop {
                                            let dummy = alloc_void_local(func, "sroa_rel");
                                            new_stmts.push(MirStmt::Assign(
                                                dummy,
                                                MirRValue::RuntimeCall {
                                                    func: "talqor_arc_release".to_string(),
                                                    args: vec![
                                                        MirOperand::ConstInt(*tag),
                                                        MirOperand::Local(sl),
                                                    ],
                                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                                    ret_ty: TyKind::Void,
                                                },
                                            ));
                                        }
                                        new_stmts.push(MirStmt::Assign(
                                            sl,
                                            MirRValue::Use(MirOperand::ConstInt(0)),
                                        ));
                                    }
                                }
                            }
                            continue;
                        }
                        let MirStmt::Assign(dst, rv) = stmt;
                        if !rvalue_uses_local(&rv, root) {
                            new_stmts.push(MirStmt::Assign(dst, rv));
                            continue;
                        }
                        rewrite_cross_block_use(
                            func,
                            root,
                            dst,
                            rv,
                            &slot_specs,
                            &slot_locals,
                            &mut new_stmts,
                        );
                    }
                    func.blocks[b_idx].stmts = new_stmts;
                }

                func.moved_locals.insert(root);
                promoted = true;
                any_changed = true;
                break 'scan;
            }
        }
        if !promoted {
            break;
        }
    }
    any_changed
}

fn alloc_void_local(func: &mut MirFunction, prefix: &str) -> LocalId {
    let id = func.locals.len() as LocalId;
    func.locals.push(MirLocal {
        id,
        name: format!("__{prefix}_{id}"),
        ty: TyKind::Void,
    });
    id
}

fn is_only_released_before_redef(func: &MirFunction, hdr_idx: usize, root: LocalId) -> bool {
    let blk = &func.blocks[hdr_idx];
    for stmt in &blk.stmts {
        let MirStmt::Assign(dst, rv) = stmt;
        if rvalue_uses_local(rv, root) {
            let is_rel = matches!(
                rv,
                MirRValue::RuntimeCall { func: name, args, .. }
                    if name == "talqor_arc_release"
                        && matches!(args.as_slice(), [_, MirOperand::Local(l)] if *l == root)
            );
            if !is_rel {
                return false;
            }
        }
        if *dst == root {
            return true;
        }
    }
    false
}

fn is_supported_cross_block_use(
    func: &MirFunction,
    root: LocalId,
    rvalue: &MirRValue,
    dst_ty: &TyKind,
    slot_specs: &BTreeMap<i64, PromotedSlotKind>,
) -> bool {
    match rvalue {
        MirRValue::BinaryOp(BinaryOp::Eq | BinaryOp::Ne, l, r, TyKind::Bool) => {
            *dst_ty == TyKind::Bool
                && ((*l == MirOperand::Local(root) && *r == MirOperand::ConstInt(0))
                    || (*r == MirOperand::Local(root) && *l == MirOperand::ConstInt(0)))
        }
        MirRValue::RuntimeCall { func: name, args, .. } => {
            if args.first() != Some(&MirOperand::Local(root))
                || args[1..].iter().any(|a| *a == MirOperand::Local(root))
            {
                return false;
            }
            match (name.as_str(), args.as_slice()) {
                ("talqor_intrinsic_mem_store_i64", [_, MirOperand::ConstInt(off), val, _]) => {
                    matches!(slot_specs.get(off), Some(PromotedSlotKind::ScalarI64))
                        && (operand_has_ty(func, val, &TyKind::Int64)
                            || matches!(val, MirOperand::ConstBool(_)))
                }
                ("talqor_intrinsic_mem_store_f64", [_, MirOperand::ConstInt(off), val, _]) => {
                    matches!(slot_specs.get(off), Some(PromotedSlotKind::ScalarF64))
                        && operand_has_ty(func, val, &TyKind::Float64)
                }
                ("talqor_intrinsic_mem_load_i64", [_, MirOperand::ConstInt(off), _]) => {
                    match slot_specs.get(off) {
                        Some(PromotedSlotKind::ScalarI64) => {
                            matches!(dst_ty, TyKind::Int64 | TyKind::Bool)
                        }
                        Some(PromotedSlotKind::ArcPtr { ty, .. }) => dst_ty == ty,
                        _ => false,
                    }
                }
                ("talqor_intrinsic_mem_load_f64", [_, MirOperand::ConstInt(off), _]) => {
                    matches!(slot_specs.get(off), Some(PromotedSlotKind::ScalarF64))
                        && *dst_ty == TyKind::Float64
                }
                (
                    "talqor_intrinsic_obj_store_ptr",
                    [_, MirOperand::ConstInt(off), MirOperand::ConstInt(tag), val, MirOperand::ConstInt(_), _],
                ) => match slot_specs.get(off) {
                    Some(PromotedSlotKind::ArcPtr { tag: expected, ty }) if expected == tag => {
                        *val == MirOperand::ConstInt(0) || operand_ty(func, val).as_ref() == Some(ty)
                    }
                    _ => false,
                },
                (
                    "talqor_intrinsic_obj_load_ptr",
                    [_, MirOperand::ConstInt(off), MirOperand::ConstInt(tag), _],
                ) => match slot_specs.get(off) {
                    Some(PromotedSlotKind::ArcPtr { tag: expected, ty }) if expected == tag => {
                        dst_ty == ty
                    }
                    _ => false,
                },
                _ => false,
            }
        }
        _ => false,
    }
}

fn rewrite_cross_block_use(
    func: &mut MirFunction,
    root: LocalId,
    dst: LocalId,
    rvalue: MirRValue,
    slot_specs: &BTreeMap<i64, PromotedSlotKind>,
    slot_locals: &BTreeMap<i64, LocalId>,
    out: &mut Vec<MirStmt>,
) {
    match rvalue {
        MirRValue::BinaryOp(op @ (BinaryOp::Eq | BinaryOp::Ne), _, _, TyKind::Bool) => {
            let is_eq = op == BinaryOp::Eq;
            // A promoted allocation is guaranteed non-null.
            out.push(MirStmt::Assign(dst, MirRValue::Use(MirOperand::ConstBool(!is_eq))));
        }
        MirRValue::RuntimeCall { func: name, args, .. } => match name.as_str() {
            "talqor_arc_release" => {
                // Release and zero every promoted ARC slot immediately so drops (and
                // cycle-collector / `weak` observability after inlined helpers) are not
                // deferred until outer function return.
                for (&off, spec) in slot_specs {
                    if let PromotedSlotKind::ArcPtr { tag, .. } = spec {
                        let sl = slot_locals[&off];
                        let dummy = alloc_void_local(func, "sroa_rel");
                        out.push(MirStmt::Assign(
                            dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_release".to_string(),
                                args: vec![MirOperand::ConstInt(*tag), MirOperand::Local(sl)],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                        out.push(MirStmt::Assign(
                            sl,
                            MirRValue::Use(MirOperand::ConstInt(0)),
                        ));
                    }
                }
            }
            "talqor_intrinsic_mem_store_i64" | "talqor_intrinsic_mem_store_f64" => {
                let MirOperand::ConstInt(off) = args[1] else {
                    return;
                };
                let sl = slot_locals[&off];
                let val = args[2].clone();
                let rv = if matches!(val, MirOperand::ConstBool(b) if b) {
                    MirRValue::Use(MirOperand::ConstInt(1))
                } else if matches!(val, MirOperand::ConstBool(false)) {
                    MirRValue::Use(MirOperand::ConstInt(0))
                } else {
                    MirRValue::Use(val)
                };
                out.push(MirStmt::Assign(sl, rv));
            }
            "talqor_intrinsic_mem_load_i64" | "talqor_intrinsic_mem_load_f64" => {
                let MirOperand::ConstInt(off) = args[1] else {
                    return;
                };
                let sl = slot_locals[&off];
                let dst_ty = func.locals[dst as usize].ty.clone();
                let rv = coerce_sroa_read_rvalue(func, &MirOperand::Local(sl), &dst_ty)
                    .unwrap_or_else(|| MirRValue::Use(MirOperand::Local(sl)));
                out.push(MirStmt::Assign(dst, rv));
            }
            "talqor_intrinsic_obj_store_ptr" => {
                let (
                    MirOperand::ConstInt(off),
                    MirOperand::ConstInt(tag),
                    MirOperand::ConstInt(flags),
                ) = (args[1].clone(), args[2].clone(), args[4].clone())
                else {
                    return;
                };
                let val = args[3].clone();
                let sl = slot_locals[&off];
                let should_retain =
                    (flags & ARC_STORE_FLAG_RETAIN_NEW) != 0 && val != MirOperand::ConstInt(0);
                let should_release_old = (flags & ARC_STORE_FLAG_SKIP_RELEASE_OLD) == 0;
                if should_retain {
                    let dummy = alloc_void_local(func, "sroa_ret");
                    out.push(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_arc_retain".to_string(),
                            args: vec![MirOperand::ConstInt(tag), val.clone()],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
                if should_release_old {
                    let dummy = alloc_void_local(func, "sroa_rel");
                    out.push(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_arc_release".to_string(),
                            args: vec![MirOperand::ConstInt(tag), MirOperand::Local(sl)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
                out.push(MirStmt::Assign(sl, MirRValue::Use(val)));
            }
            "talqor_intrinsic_obj_load_ptr" => {
                let (MirOperand::ConstInt(off), MirOperand::ConstInt(tag)) =
                    (args[1].clone(), args[2].clone())
                else {
                    return;
                };
                let sl = slot_locals[&off];
                out.push(MirStmt::Assign(dst, MirRValue::Use(MirOperand::Local(sl))));
                let dummy = alloc_void_local(func, "sroa_ret");
                out.push(MirStmt::Assign(
                    dummy,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_retain".to_string(),
                        args: vec![MirOperand::ConstInt(tag), MirOperand::Local(dst)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
            }
            _ => unreachable!("validated by is_supported_cross_block_use for %{root}"),
        },
        _ => unreachable!("validated by is_supported_cross_block_use for %{root}"),
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::mir::{MirBlock, MirFuncSig, MirLocal, MirTerminator};

    use super::*;

    fn module(stmts: Vec<MirStmt>, locals: Vec<MirLocal>) -> MirModule {
        MirModule {
            functions: vec![MirFunction {
                name: "sroa".to_string(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Int64,
                },
                locals,
                blocks: vec![MirBlock {
                    id: 0,
                    stmts,
                    terminator: Some(MirTerminator::Return(MirOperand::Local(3))),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
            externs: vec![],
            type_layouts: Default::default(),
        }
    }

    #[test]
    fn scalar_replaces_block_local_tuple() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "tuple".to_string(),
                ty: TyKind::Tuple,
            },
            MirLocal {
                id: 1,
                name: "dummy".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 2,
                name: "source".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 3,
                name: "out".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = module(
            vec![
                MirStmt::Assign(
                    0,
                    MirRValue::RuntimeCall {
                        func: "talqor_tuple_new".to_string(),
                        args: vec![MirOperand::ConstInt(1)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Tuple,
                    },
                ),
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_tuple_set".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(crate::runtime::TAG_INT),
                            MirOperand::Local(2),
                        ],
                        arg_types: vec![TyKind::Tuple, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_tuple_get_data".to_string(),
                        args: vec![MirOperand::Local(0), MirOperand::ConstInt(0)],
                        arg_types: vec![TyKind::Tuple, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
            ],
            locals,
        );

        let pass = ScalarReplacementPass;
        assert!(
            pass.run(&mut module, &mut PassContext::new(OptLevel::O2))
                .changed
        );
        let stmts = &module.functions[0].blocks[0].stmts;
        assert_eq!(
            stmts,
            &[MirStmt::Assign(3, MirRValue::Use(MirOperand::Local(2)))]
        );
    }

    #[test]
    fn keeps_escaping_aggregate_on_generic_path() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "tuple".to_string(),
                ty: TyKind::Tuple,
            },
            MirLocal {
                id: 1,
                name: "out".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = module(
            vec![MirStmt::Assign(
                0,
                MirRValue::RuntimeCall {
                    func: "talqor_tuple_new".to_string(),
                    args: vec![MirOperand::ConstInt(1)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Tuple,
                },
            )],
            locals,
        );
        module.functions[0].blocks[0].terminator =
            Some(MirTerminator::Return(MirOperand::Local(0)));

        let pass = ScalarReplacementPass;
        assert!(
            !pass
                .run(&mut module, &mut PassContext::new(OptLevel::O2))
                .changed
        );
    }

    #[test]
    fn scalar_replaces_non_escaping_closed_closure_capture() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "closure".to_string(),
                ty: TyKind::Closure,
            },
            MirLocal {
                id: 1,
                name: "func".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 2,
                name: "source".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 3,
                name: "out".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 4,
                name: "dummy".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = module(
            vec![
                MirStmt::Assign(
                    0,
                    MirRValue::RuntimeCall {
                        func: "talqor_closure_new".to_string(),
                        args: vec![MirOperand::Local(1), MirOperand::ConstInt(1)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Closure,
                    },
                ),
                MirStmt::Assign(
                    4,
                    MirRValue::RuntimeCall {
                        func: "talqor_closure_set_env".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            MirOperand::Local(2),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    4,
                    MirRValue::RuntimeCall {
                        func: "talqor_closure_set_env_tag".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(crate::runtime::TAG_INT),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_closure_get_env".to_string(),
                        args: vec![MirOperand::Local(0), MirOperand::ConstInt(0)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
            ],
            locals,
        );

        let pass = ScalarReplacementPass;
        assert!(
            pass.run(&mut module, &mut PassContext::new(OptLevel::O2))
                .changed
        );
        assert_eq!(
            module.functions[0].blocks[0].stmts,
            vec![MirStmt::Assign(3, MirRValue::Use(MirOperand::Local(2)))]
        );
    }

    #[test]
    fn snapshots_overwritten_source_local_at_tuple_set_and_closure_capture() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "tuple".to_string(),
                ty: TyKind::Tuple,
            },
            MirLocal {
                id: 1,
                name: "dummy".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 2,
                name: "x".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 3,
                name: "out".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = module(
            vec![
                MirStmt::Assign(2, MirRValue::Use(MirOperand::ConstInt(10))),
                MirStmt::Assign(
                    0,
                    MirRValue::RuntimeCall {
                        func: "talqor_tuple_new".to_string(),
                        args: vec![MirOperand::ConstInt(1)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Tuple,
                    },
                ),
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_tuple_set".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(crate::runtime::TAG_INT),
                            MirOperand::Local(2),
                        ],
                        arg_types: vec![TyKind::Tuple, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    2,
                    MirRValue::BinaryOp(
                        crate::ast::BinaryOp::Add,
                        MirOperand::Local(2),
                        MirOperand::ConstInt(1),
                        TyKind::Int64,
                    ),
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_tuple_get_data".to_string(),
                        args: vec![MirOperand::Local(0), MirOperand::ConstInt(0)],
                        arg_types: vec![TyKind::Tuple, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
            ],
            locals,
        );

        let pass = ScalarReplacementPass;
        assert!(
            pass.run(&mut module, &mut PassContext::new(OptLevel::O2))
                .changed
        );
        crate::mir::opt::verify_module(&module).expect("SROA snapshot MIR must verify");
        let stmts = &module.functions[0].blocks[0].stmts;
        assert_eq!(
            stmts,
            &[
                MirStmt::Assign(2, MirRValue::Use(MirOperand::ConstInt(10))),
                MirStmt::Assign(4, MirRValue::Use(MirOperand::Local(2))),
                MirStmt::Assign(
                    2,
                    MirRValue::BinaryOp(
                        crate::ast::BinaryOp::Add,
                        MirOperand::Local(2),
                        MirOperand::ConstInt(1),
                        TyKind::Int64,
                    ),
                ),
                MirStmt::Assign(3, MirRValue::Use(MirOperand::Local(4))),
            ]
        );
    }

    #[test]
    fn rejects_parameter_or_multi_assigned_aggregate_candidate() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "param_tuple".to_string(),
                ty: TyKind::Tuple,
            },
            MirLocal {
                id: 1,
                name: "dummy".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 2,
                name: "source".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 3,
                name: "out".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut param_mod = module(
            vec![
                MirStmt::Assign(
                    0,
                    MirRValue::RuntimeCall {
                        func: "talqor_tuple_new".to_string(),
                        args: vec![MirOperand::ConstInt(1)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Tuple,
                    },
                ),
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_tuple_set".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(crate::runtime::TAG_INT),
                            MirOperand::Local(2),
                        ],
                        arg_types: vec![TyKind::Tuple, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_tuple_get_data".to_string(),
                        args: vec![MirOperand::Local(0), MirOperand::ConstInt(0)],
                        arg_types: vec![TyKind::Tuple, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
            ],
            locals.clone(),
        );
        param_mod.functions[0].sig.params = vec![TyKind::Tuple];
        assert!(
            !ScalarReplacementPass
                .run(&mut param_mod, &mut PassContext::new(OptLevel::O2))
                .changed
        );

        let mut multi_mod = module(
            vec![
                MirStmt::Assign(
                    0,
                    MirRValue::RuntimeCall {
                        func: "talqor_tuple_new".to_string(),
                        args: vec![MirOperand::ConstInt(1)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Tuple,
                    },
                ),
                MirStmt::Assign(
                    0,
                    MirRValue::RuntimeCall {
                        func: "talqor_tuple_new".to_string(),
                        args: vec![MirOperand::ConstInt(1)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Tuple,
                    },
                ),
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_tuple_set".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(crate::runtime::TAG_INT),
                            MirOperand::Local(2),
                        ],
                        arg_types: vec![TyKind::Tuple, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_tuple_get_data".to_string(),
                        args: vec![MirOperand::Local(0), MirOperand::ConstInt(0)],
                        arg_types: vec![TyKind::Tuple, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
            ],
            locals,
        );
        assert!(
            !ScalarReplacementPass
                .run(&mut multi_mod, &mut PassContext::new(OptLevel::O2))
                .changed
        );
    }

    #[test]
    fn tuple_bool_read_and_object_bool_coercion_verify_persistent_ir_at_o2() {
        let src = r#"
def func tuple_bool_read(flag: Const.bool, cond: Const.bool) -> Number.int32 {
    let t = (flag, 1);
    let x = t[0];
    if (cond) {
        return x;
    }
    return 0;
}

print(tuple_bool_read(true, true));
"#;
        let (program, diag) = crate::parser::parse(src);
        assert!(
            !diag.has_errors(),
            "parse errors: {}",
            diag.format(src, "<test>")
        );
        let hir = crate::hir::HirLowering::new_with_module_resolution_context(
            crate::hir::ModuleResolutionContext::new(None),
        )
        .lower(&program)
        .unwrap_or_else(|d| panic!("HIR errors: {}", d.format(src, "<test>")));
        let mut mir = crate::mir::MirBuilder::lower_module(&hir);

        crate::mir::opt::optimize_module(
            &mut mir,
            crate::mir::opt::OptimizeOptions::new(OptLevel::O2),
        )
        .expect("tuple_bool_read must compile and pass O2 MidMIR/LowMIR verification");

        // Also test Int64 -> Bool coercion (`BinaryOp::Ne(..., ConstInt(0))`) on `talqor_obj_get`
        // when `dst` is typed `TyKind::Bool`, and verify MidMIR + LowMIR directly.
        let mut obj_mod = MirModule {
            functions: vec![MirFunction {
                name: "obj_int_to_bool".to_string(),
                sig: MirFuncSig {
                    params: vec![TyKind::Int64],
                    return_ty: TyKind::Bool,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "raw".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 1,
                        name: "obj".to_string(),
                        ty: TyKind::Object,
                    },
                    MirLocal {
                        id: 2,
                        name: "dummy".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 3,
                        name: "flag_out".to_string(),
                        ty: TyKind::Bool,
                    },
                ],
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign(
                            1,
                            MirRValue::RuntimeCall {
                                func: "talqor_obj_new".to_string(),
                                args: vec![MirOperand::ConstInt(1), MirOperand::ConstInt(1)],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Object,
                            },
                        ),
                        MirStmt::Assign(
                            2,
                            MirRValue::RuntimeCall {
                                func: "talqor_obj_set".to_string(),
                                args: vec![
                                    MirOperand::Local(1),
                                    MirOperand::ConstInt(0),
                                    MirOperand::Local(0),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            3,
                            MirRValue::RuntimeCall {
                                func: "talqor_obj_get".to_string(),
                                args: vec![MirOperand::Local(1), MirOperand::ConstInt(0)],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Bool,
                            },
                        ),
                    ],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(3))),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
            externs: vec![],
            type_layouts: Default::default(),
        };

        assert!(
            ScalarReplacementPass
                .run(&mut obj_mod, &mut PassContext::new(OptLevel::O2))
                .changed
        );
        let mid = crate::mir::mid::MidFunction::from_mir(&obj_mod.functions[0])
            .expect("MidMIR lowering must succeed");
        mid.verify().expect("MidMIR verification must succeed");
        let low =
            crate::mir::low::LowFunction::from_mid(&mid).expect("LowMIR lowering must succeed");
        low.verify().expect("LowMIR verification must succeed");
    }

    #[test]
    fn scalar_replaces_block_local_nominal_class() {
        let class_ty = TyKind::Class("Point".to_string());
        let locals = vec![
            MirLocal {
                id: 0,
                name: "pt".to_string(),
                ty: class_ty.clone(),
            },
            MirLocal {
                id: 1,
                name: "dummy".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 2,
                name: "source".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 3,
                name: "out".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = module(
            vec![
                MirStmt::Assign(
                    0,
                    MirRValue::RuntimeCall {
                        func: "talqor_struct_new".to_string(),
                        args: vec![MirOperand::ConstInt(1), MirOperand::ConstInt(1)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: class_ty.clone(),
                    },
                ),
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_obj_set".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            MirOperand::Local(2),
                        ],
                        arg_types: vec![class_ty.clone(), TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_obj_get".to_string(),
                        args: vec![MirOperand::Local(0), MirOperand::ConstInt(0)],
                        arg_types: vec![class_ty, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
            ],
            locals,
        );

        let pass = ScalarReplacementPass;
        assert!(
            pass.run(&mut module, &mut PassContext::new(OptLevel::O2))
                .changed
        );
        assert_eq!(
            module.functions[0].blocks[0].stmts,
            vec![MirStmt::Assign(3, MirRValue::Use(MirOperand::Local(2)))]
        );
    }

    #[test]
    fn scalar_replaces_fixed_layout_object_and_stack_struct_allocations() {
        let class_ty = TyKind::Class("Vec2".to_string());
        for (alloc_callee, alloc_args, alloc_arg_types, base_off) in [
            (
                "talqor_intrinsic_obj_alloc_fixed",
                vec![MirOperand::ConstInt(1), MirOperand::ConstInt(16)],
                vec![TyKind::Int64, TyKind::Int64],
                16i64,
            ),
            (
                "talqor_intrinsic_struct_stack_alloc",
                vec![
                    MirOperand::ConstInt(1),
                    MirOperand::ConstInt(7),
                    MirOperand::ConstInt(16),
                ],
                vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                0i64,
            ),
        ] {
            let locals = vec![
                MirLocal {
                    id: 0,
                    name: "agg".to_string(),
                    ty: class_ty.clone(),
                },
                MirLocal {
                    id: 1,
                    name: "dummy".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 2,
                    name: "src_i64".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 3,
                    name: "out_i64".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 4,
                    name: "src_f64".to_string(),
                    ty: TyKind::Float64,
                },
                MirLocal {
                    id: 5,
                    name: "out_f64".to_string(),
                    ty: TyKind::Float64,
                },
            ];
            let mut mod_under_test = module(
                vec![
                    MirStmt::Assign(
                        0,
                        MirRValue::RuntimeCall {
                            func: alloc_callee.to_string(),
                            args: alloc_args,
                            arg_types: alloc_arg_types,
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        1,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_mem_store_i64".to_string(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt(base_off),
                                MirOperand::Local(2),
                                MirOperand::ConstInt(0),
                            ],
                            arg_types: vec![
                                TyKind::Int64,
                                TyKind::Int64,
                                TyKind::Int64,
                                TyKind::Int64,
                            ],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        1,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_mem_store_f64".to_string(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt(base_off + 8),
                                MirOperand::Local(4),
                                MirOperand::ConstInt(0),
                            ],
                            arg_types: vec![
                                TyKind::Int64,
                                TyKind::Int64,
                                TyKind::Float64,
                                TyKind::Int64,
                            ],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        3,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_mem_load_i64".to_string(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt(base_off),
                                MirOperand::ConstInt(0),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        5,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_mem_load_f64".to_string(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt(base_off + 8),
                                MirOperand::ConstInt(0),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Float64,
                        },
                    ),
                ],
                locals,
            );

            assert!(
                ScalarReplacementPass
                    .run(&mut mod_under_test, &mut PassContext::new(OptLevel::O2))
                    .changed
            );
            crate::mir::opt::verify_module(&mod_under_test).expect("fixed-layout SROA must verify");
            assert_eq!(
                mod_under_test.functions[0].blocks[0].stmts,
                vec![
                    MirStmt::Assign(3, MirRValue::Use(MirOperand::Local(2))),
                    MirStmt::Assign(5, MirRValue::Use(MirOperand::Local(4))),
                ]
            );
            if alloc_callee == "talqor_intrinsic_obj_alloc_fixed" {
                assert!(
                    mod_under_test.functions[0].moved_locals.contains(&0),
                    "eliminated ObjAllocFixed root local must be marked moved"
                );
            }
        }

        let stack_alloc_rv = MirRValue::RuntimeCall {
            func: "talqor_intrinsic_struct_stack_alloc".to_string(),
            args: vec![
                MirOperand::ConstInt(0),
                MirOperand::ConstInt(42),
                MirOperand::ConstInt(24),
            ],
            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
            ret_ty: TyKind::Int64,
        };
        assert_eq!(
            aggregate_allocation(&stack_alloc_rv).and_then(|(_, size, _, _)| size),
            Some(24),
            "struct_stack_alloc size must read args[2] (byte_size), not args[1] (type_id)"
        );

        let mut alias_mod = module(
            vec![
                MirStmt::Assign(
                    0,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_obj_alloc_fixed".to_string(),
                        args: vec![MirOperand::ConstInt(1), MirOperand::ConstInt(2)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(1, MirRValue::Use(MirOperand::Local(0))),
                MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_store_i64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(24),
                            MirOperand::ConstInt(99),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_load_i64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(24),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
            ],
            vec![
                MirLocal {
                    id: 0,
                    name: "_t0".to_string(),
                    ty: class_ty.clone(),
                },
                MirLocal {
                    id: 1,
                    name: "alias_obj".to_string(),
                    ty: class_ty,
                },
                MirLocal {
                    id: 2,
                    name: "dummy".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 3,
                    name: "out".to_string(),
                    ty: TyKind::Int64,
                },
            ],
        );
        assert!(
            ScalarReplacementPass
                .run(&mut alias_mod, &mut PassContext::new(OptLevel::O2))
                .changed
        );
        assert!(alias_mod.functions[0].moved_locals.contains(&0));
        assert!(alias_mod.functions[0].moved_locals.contains(&1));
    }

    #[test]
    fn value_struct_copy_prop_dce_and_sroa_fold_pure_scalar_struct_at_o2() {
        let src = r#"
struct Pair {
    x: int
    y: int
}

fn sum_pair() -> int {
    let dead_pair = Pair(99, 100)
    let p = Pair(10, 32)
    return p.x + p.y
}

print(sum_pair())
"#;
        let (program, diag) = crate::parser::parse(src);
        assert!(
            !diag.has_errors(),
            "parse errors: {}",
            diag.format(src, "<test>")
        );
        let hir = crate::hir::HirLowering::new_with_module_resolution_context(
            crate::hir::ModuleResolutionContext::new(None),
        )
        .lower(&program)
        .unwrap_or_else(|d| panic!("HIR errors: {}", d.format(src, "<test>")));
        let mut mir = crate::mir::MirBuilder::lower_module(&hir);

        crate::mir::opt::optimize_module(
            &mut mir,
            crate::mir::opt::OptimizeOptions::new(OptLevel::O2),
        )
        .expect("O2 optimization of pure-scalar struct must succeed");

        let sum_fn = mir
            .functions
            .iter()
            .find(|f| f.name == "sum_pair")
            .expect("missing sum_pair");
        assert!(
            sum_fn.blocks[0].stmts.is_empty(),
            "expected all pure-scalar struct allocations/loads/stores in sum_pair to be eliminated, got {:?}",
            sum_fn.blocks[0].stmts
        );
        assert_eq!(
            sum_fn.blocks[0].terminator,
            Some(MirTerminator::Return(MirOperand::ConstInt(42)))
        );
    }

    #[test]
    fn cross_block_sroa_promotes_arc_slot_and_folds_null_check() {
        let mut layouts = BTreeMap::new();
        let holder_ty = TyKind::Class("Holder".to_string());
        layouts.insert(
            "Holder".to_string(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Holder".to_string(),
                type_id: 1,
                is_structure: false,
                header_bytes: 24,
                num_slots: 2,
                byte_size: 40,
                flags: 0,
                slot_tags: vec![crate::runtime::TAG_INT, crate::runtime::TAG_STRING],
                fields: vec![
                    crate::mir::MirFieldLayout {
                        name: "x".to_string(),
                        ty: TyKind::Int64,
                        field_idx: 0,
                        slot_offset: 0,
                        num_slots: 1,
                        byte_offset: 24,
                        storage: MirFieldStorageKind::ScalarI64,
                    },
                    crate::mir::MirFieldLayout {
                        name: "s".to_string(),
                        ty: TyKind::String,
                        field_idx: 1,
                        slot_offset: 1,
                        num_slots: 1,
                        byte_offset: 32,
                        storage: MirFieldStorageKind::ArcPtr {
                            tag: crate::runtime::TAG_STRING,
                        },
                    },
                ],
            },
        );
        let make_mod = || MirModule {
            functions: vec![MirFunction {
                name: "cross".to_string(),
                sig: MirFuncSig {
                    params: vec![TyKind::Bool, TyKind::String],
                    return_ty: TyKind::Int64,
                },
                locals: vec![
                    MirLocal { id: 0, name: "cond".into(), ty: TyKind::Bool },
                    MirLocal { id: 1, name: "s".into(), ty: TyKind::String },
                    MirLocal { id: 2, name: "h".into(), ty: holder_ty.clone() },
                    MirLocal { id: 3, name: "nonnull".into(), ty: TyKind::Bool },
                    MirLocal { id: 4, name: "out".into(), ty: TyKind::Int64 },
                    MirLocal { id: 5, name: "tmp".into(), ty: TyKind::Void },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![
                            MirStmt::Assign(
                                2,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_obj_alloc_fixed".into(),
                                    args: vec![MirOperand::ConstInt(1), MirOperand::ConstInt(40)],
                                    arg_types: vec![TyKind::Int64; 2],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                            MirStmt::Assign(
                                3,
                                MirRValue::BinaryOp(
                                    BinaryOp::Ne,
                                    MirOperand::Local(2),
                                    MirOperand::ConstInt(0),
                                    TyKind::Bool,
                                ),
                            ),
                            MirStmt::Assign(
                                5,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_obj_store_ptr".into(),
                                    args: vec![
                                        MirOperand::Local(2),
                                        MirOperand::ConstInt(32),
                                        MirOperand::ConstInt(crate::runtime::TAG_STRING),
                                        MirOperand::Local(1),
                                        MirOperand::ConstInt(1),
                                        MirOperand::ConstInt(0),
                                    ],
                                    arg_types: vec![TyKind::Int64; 6],
                                    ret_ty: TyKind::Void,
                                },
                            ),
                        ],
                        terminator: Some(MirTerminator::Branch {
                            cond: MirOperand::Local(0),
                            then_block: 1,
                            else_block: 2,
                        }),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![MirStmt::Assign(
                            5,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_mem_store_i64".into(),
                                args: vec![
                                    MirOperand::Local(2),
                                    MirOperand::ConstInt(24),
                                    MirOperand::ConstInt(7),
                                    MirOperand::ConstInt(0),
                                ],
                                arg_types: vec![TyKind::Int64; 4],
                                ret_ty: TyKind::Void,
                            },
                        )],
                        terminator: Some(MirTerminator::Goto(2)),
                    },
                    MirBlock {
                        id: 2,
                        stmts: vec![
                            MirStmt::Assign(
                                4,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_mem_load_i64".into(),
                                    args: vec![
                                        MirOperand::Local(2),
                                        MirOperand::ConstInt(24),
                                        MirOperand::ConstInt(0),
                                    ],
                                    arg_types: vec![TyKind::Int64; 3],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                            MirStmt::Assign(
                                5,
                                MirRValue::RuntimeCall {
                                    func: "talqor_arc_release".into(),
                                    args: vec![
                                        MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                        MirOperand::Local(2),
                                    ],
                                    arg_types: vec![TyKind::Int64; 2],
                                    ret_ty: TyKind::Void,
                                },
                            ),
                        ],
                        terminator: Some(MirTerminator::Return(MirOperand::Local(4))),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
            externs: vec![],
            type_layouts: layouts.clone(),
        };

        // Disabled under `--no-ownership-opt`.
        let mut off = make_mod();
        let mut off_ctx = PassContext::new(OptLevel::O2).with_ownership_opt(false);
        assert!(!ScalarReplacementPass.run(&mut off, &mut off_ctx).changed);

        // Enabled under default O2.
        let mut on = make_mod();
        let mut on_ctx = PassContext::new(OptLevel::O2);
        assert!(ScalarReplacementPass.run(&mut on, &mut on_ctx).changed);
        crate::mir::opt::verify_module(&on).expect("valid MIR");
        let f = &on.functions[0];
        assert!(f.moved_locals.contains(&2));
        assert!(f.blocks[0].stmts.contains(&MirStmt::Assign(
            3,
            MirRValue::Use(MirOperand::ConstBool(true))
        )));
        let arc_slot = f
            .locals
            .iter()
            .find(|l| l.name.starts_with("__sroa_2_o32_"))
            .expect("promoted ARC slot local");
        assert!(!f.moved_locals.contains(&arc_slot.id));
        let b2 = &f.blocks[2].stmts;
        let rel_pos = b2
            .iter()
            .position(|s| {
                matches!(
                    s,
                    MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. })
                        if func == "talqor_arc_release"
                            && matches!(
                                args.as_slice(),
                                [MirOperand::ConstInt(tag), MirOperand::Local(id)]
                                    if *tag == crate::runtime::TAG_STRING && *id == arc_slot.id
                            )
                )
            })
            .expect("explicit root release must release promoted ARC slot immediately");
        assert_eq!(
            b2.get(rel_pos + 1),
            Some(&MirStmt::Assign(
                arc_slot.id,
                MirRValue::Use(MirOperand::ConstInt(0))
            ))
        );
    }
}
