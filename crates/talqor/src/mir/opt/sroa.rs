use std::collections::BTreeMap;

use crate::hir::TyKind;
use crate::mir::{LocalId, MirFunction, MirLocal, MirModule, MirOperand, MirRValue, MirStmt};

use super::escape_v2::analyze_escape_v2;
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
        for func in &mut module.functions {
            changed |= scalar_replace_function(func);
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
    Tuple,
    Closure,
}

#[derive(Debug, Clone)]
struct AggregateCandidate {
    root: LocalId,
    kind: AggregateKind,
    size: Option<i64>,
    function: Option<MirOperand>,
}

fn scalar_replace_function(func: &mut MirFunction) -> bool {
    let escape = analyze_escape_v2(func);
    if escape.pointer_locals.is_empty() {
        return false;
    }

    let mut changed = false;
    for block_idx in 0..func.blocks.len() {
        let candidates = block_candidates(func, block_idx as u32, &escape);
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
) -> BTreeMap<LocalId, AggregateCandidate> {
    let mut candidates = BTreeMap::new();
    let block = &func.blocks[block_id as usize];

    for (alloc_stmt_idx, stmt) in block.stmts.iter().enumerate() {
        let MirStmt::Assign(dst, rvalue) = stmt;
        let Some((kind, size, function)) = aggregate_allocation(rvalue) else {
            continue;
        };
        if (*dst as usize) < func.sig.params.len() || assignment_count(func, *dst) != 1 {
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

fn aggregate_allocation(
    rvalue: &MirRValue,
) -> Option<(AggregateKind, Option<i64>, Option<MirOperand>)> {
    let MirRValue::RuntimeCall { func, args, .. } = rvalue else {
        return None;
    };
    match func.as_str() {
        "talqor_obj_new" | "talqor_struct_new" => {
            let size = args.get(1).and_then(const_int_operand);
            Some((AggregateKind::Object, size, None))
        }
        "talqor_tuple_new" => {
            let size = args.first().and_then(const_int_operand);
            Some((AggregateKind::Tuple, size, None))
        }
        "talqor_closure_new" => Some((
            AggregateKind::Closure,
            args.get(1).and_then(const_int_operand),
            args.first().cloned(),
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
                changed = true;
                continue;
            }
        }
        if is_candidate_pointer_alias(func, *dst, rvalue, &active_candidates) {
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

fn is_candidate_pointer_alias(
    func: &MirFunction,
    dst: LocalId,
    rvalue: &MirRValue,
    candidates: &BTreeMap<LocalId, AggregateCandidate>,
) -> bool {
    candidates.keys().any(|candidate| {
        is_alias_of_candidate(func, dst, rvalue, *candidate) && !local_used(func, dst)
    })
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
}
