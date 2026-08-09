use std::collections::BTreeMap;

use crate::hir::TyKind;
use crate::mir::{LocalId, MirFunction, MirModule, MirOperand, MirRValue, MirStmt};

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

    for stmt in &block.stmts {
        let MirStmt::Assign(dst, rvalue) = stmt;
        let Some((kind, size, function)) = aggregate_allocation(rvalue) else {
            continue;
        };
        if !escape.is_non_escaping(*dst) {
            continue;
        }
        let candidate = AggregateCandidate {
            root: *dst,
            kind,
            size,
            function,
        };
        if all_uses_are_block_local_and_supported(func, block_id, *dst, kind)
            && candidate_has_replayable_fields(func, block_id, &candidate)
        {
            candidates.insert(*dst, candidate);
        }
    }

    candidates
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
    candidate: LocalId,
    kind: AggregateKind,
) -> bool {
    for block in &func.blocks {
        for stmt in &block.stmts {
            let MirStmt::Assign(dst, rvalue) = stmt;
            if *dst == candidate && aggregate_allocation(rvalue).is_some() {
                continue;
            }
            if is_dead_pointer_alias(func, *dst, rvalue, candidate) {
                continue;
            }
            if !rvalue_uses_local(rvalue, candidate) {
                continue;
            }
            if block.id != block_id || !supported_aggregate_use(rvalue, candidate, kind) {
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
    if *root != candidate {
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
    candidate: &AggregateCandidate,
) -> bool {
    let mut fields = BTreeMap::<i64, FieldValue>::new();
    for stmt in &func.blocks[block_id as usize].stmts {
        let MirStmt::Assign(dst, rvalue) = stmt;
        if *dst == candidate.root && aggregate_allocation(rvalue).is_some() {
            continue;
        }
        if !rvalue_uses_local(rvalue, candidate.root) {
            continue;
        }
        if !replay_aggregate_call(func, rvalue, candidate, &mut fields).unwrap_or(false) {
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
    let mut fields = BTreeMap::<(LocalId, i64), FieldValue>::new();
    let mut new_stmts = Vec::with_capacity(func.blocks[block_idx].stmts.len());
    let old_stmts = std::mem::take(&mut func.blocks[block_idx].stmts);

    for stmt in old_stmts {
        let MirStmt::Assign(dst, rvalue) = stmt;
        if candidates.contains_key(&dst) && aggregate_allocation(&rvalue).is_some() {
            changed = true;
            continue;
        }
        if is_candidate_pointer_alias(func, dst, &rvalue, candidates) {
            changed = true;
            continue;
        }

        if let Some((root, replacement)) =
            rewrite_or_record_aggregate_call(func, &rvalue, candidates, &mut fields)
        {
            changed = true;
            if let Some(replacement) = replacement {
                new_stmts.push(MirStmt::Assign(dst, replacement));
            }
            if root != dst {
                continue;
            }
        } else {
            new_stmts.push(MirStmt::Assign(dst, rvalue));
        }
    }

    func.blocks[block_idx].stmts = new_stmts;
    changed
}

fn rewrite_or_record_aggregate_call(
    func: &MirFunction,
    rvalue: &MirRValue,
    candidates: &BTreeMap<LocalId, AggregateCandidate>,
    fields: &mut BTreeMap<(LocalId, i64), FieldValue>,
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
            let data = args.get(2)?.clone();
            if !operand_is_scalar(func, &data) {
                return None;
            }
            fields.insert(
                (candidate.root, idx),
                FieldValue {
                    data,
                    ty: TyKind::Int64,
                    tag: None,
                },
            );
            Some((candidate.root, None))
        }
        (AggregateKind::Object, "talqor_obj_set_f64") => {
            let idx = idx?;
            let data = args.get(2)?.clone();
            if !operand_has_ty(func, &data, TyKind::Float64) {
                return None;
            }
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
            Some((candidate.root, Some(MirRValue::Use(field.data.clone()))))
        }
        (AggregateKind::Object, "talqor_obj_get_f64") => {
            let idx = idx?;
            let field = fields.get(&(candidate.root, idx))?;
            if field.ty != TyKind::Float64 {
                return None;
            }
            Some((candidate.root, Some(MirRValue::Use(field.data.clone()))))
        }
        (AggregateKind::Tuple, "talqor_tuple_set") => {
            let idx = idx?;
            let tag = args.get(2).and_then(const_int_operand)?;
            let data = args.get(3)?.clone();
            if !operand_is_scalar(func, &data) {
                return None;
            }
            fields.insert(
                (candidate.root, idx),
                FieldValue {
                    data,
                    ty: TyKind::Int64,
                    tag: Some(tag),
                },
            );
            Some((candidate.root, None))
        }
        (AggregateKind::Tuple, "talqor_tuple_set_f64") => {
            let idx = idx?;
            let data = args.get(2)?.clone();
            if !operand_has_ty(func, &data, TyKind::Float64) {
                return None;
            }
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
            Some((
                candidate.root,
                Some(MirRValue::Use(MirOperand::ConstInt(field.tag?))),
            ))
        }
        (AggregateKind::Tuple, "talqor_tuple_get_data") => {
            let idx = idx?;
            let field = fields.get(&(candidate.root, idx))?;
            if field.ty == TyKind::Float64 {
                return None;
            }
            Some((candidate.root, Some(MirRValue::Use(field.data.clone()))))
        }
        (AggregateKind::Tuple, "talqor_tuple_get_data_f64") => {
            let idx = idx?;
            let field = fields.get(&(candidate.root, idx))?;
            if field.ty != TyKind::Float64 {
                return None;
            }
            Some((candidate.root, Some(MirRValue::Use(field.data.clone()))))
        }
        (AggregateKind::Tuple, "talqor_tuple_len") => Some((
            candidate.root,
            Some(MirRValue::Use(MirOperand::ConstInt(candidate.size?))),
        )),
        (AggregateKind::Closure, "talqor_closure_set_env") => {
            let idx = idx?;
            let data = args.get(2)?.clone();
            if !operand_is_scalar(func, &data) {
                return None;
            }
            fields.insert(
                (candidate.root, idx),
                FieldValue {
                    data,
                    ty: TyKind::Int64,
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
            Some((candidate.root, Some(MirRValue::Use(field.data.clone()))))
        }
        (AggregateKind::Closure, "talqor_closure_get_func") => Some((
            candidate.root,
            Some(MirRValue::Use(candidate.function.clone()?)),
        )),
        _ => None,
    }
}

fn replay_aggregate_call(
    func: &MirFunction,
    rvalue: &MirRValue,
    candidate: &AggregateCandidate,
    fields: &mut BTreeMap<i64, FieldValue>,
) -> Option<bool> {
    let mut keyed = fields
        .iter()
        .map(|(idx, value)| ((candidate.root, *idx), value.clone()))
        .collect::<BTreeMap<_, _>>();
    let map = BTreeMap::from([(candidate.root, candidate.clone())]);
    let result = rewrite_or_record_aggregate_call(func, rvalue, &map, &mut keyed)?;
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
    ) && matches!(
        func.locals.get(dst as usize).map(|local| local.ty),
        Some(ty) if ty.is_pointer()
    )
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

fn operand_is_scalar(func: &MirFunction, operand: &MirOperand) -> bool {
    matches!(
        operand_ty(func, operand),
        Some(TyKind::Int64 | TyKind::Bool)
    )
}

fn operand_has_ty(func: &MirFunction, operand: &MirOperand, expected: TyKind) -> bool {
    operand_ty(func, operand) == Some(expected)
}

fn operand_ty(func: &MirFunction, operand: &MirOperand) -> Option<TyKind> {
    match operand {
        MirOperand::ConstInt(_) => Some(TyKind::Int64),
        MirOperand::ConstFloat(_) => Some(TyKind::Float64),
        MirOperand::ConstBool(_) => Some(TyKind::Bool),
        MirOperand::Local(local) => func.locals.get(*local as usize).map(|info| info.ty),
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
}
