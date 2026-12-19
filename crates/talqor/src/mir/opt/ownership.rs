use std::collections::HashSet;

use crate::hir::TyKind;
use crate::mir::{LocalId, MirFunction, MirOperand, MirRValue, MirStmt, MirTerminator};

use super::effect::{classify_runtime_call, RuntimeEffect};

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct OwnershipSummary {
    pub non_escaping: usize,
    pub consumed: usize,
    pub borrowed: usize,
    pub maybe_escaping: usize,
    pub handoff_candidates: usize,
}

pub fn analyze_ownership(func: &MirFunction) -> OwnershipSummary {
    let pointer_locals: HashSet<LocalId> = func
        .locals
        .iter()
        .filter_map(|local| local.ty.is_pointer().then_some(local.id))
        .collect();
    if pointer_locals.is_empty() {
        return OwnershipSummary::default();
    }

    let mut consumed = HashSet::new();
    let mut borrowed = HashSet::new();
    let mut maybe_escaping = HashSet::new();
    let mut handoff_candidates = 0usize;

    for block in &func.blocks {
        for stmt in &block.stmts {
            match stmt {
                MirStmt::Assign(dst, rvalue) => {
                    if pointer_locals.contains(dst) && is_borrowed_runtime_result(rvalue) {
                        borrowed.insert(*dst);
                    }

                    if let Some(local) = ownership_transfer_source(rvalue, func) {
                        consumed.insert(local);
                        handoff_candidates += 1;
                    }

                    note_maybe_escaping_rvalue(rvalue, func, &mut maybe_escaping);
                }
            }
        }

        if let Some(term) = &block.terminator {
            note_maybe_escaping_terminator(term, func, &mut maybe_escaping);
        }
    }

    let mut summary = OwnershipSummary {
        handoff_candidates,
        ..OwnershipSummary::default()
    };

    for local in pointer_locals {
        if maybe_escaping.contains(&local) {
            summary.maybe_escaping += 1;
        } else if consumed.contains(&local) {
            summary.consumed += 1;
        } else if borrowed.contains(&local) {
            summary.borrowed += 1;
        } else {
            summary.non_escaping += 1;
        }
    }

    summary
}

fn ownership_transfer_source(rvalue: &MirRValue, func: &MirFunction) -> Option<LocalId> {
    match rvalue {
        MirRValue::RuntimeCall {
            func: name, args, ..
        } if name == "talqor_iter_from_list" => match args.as_slice() {
            [MirOperand::Local(local)] if local_ty(func, *local).is_some_and(TyKind::is_list) => {
                Some(*local)
            }
            _ => None,
        },
        MirRValue::RuntimeCall {
            func: name, args, ..
        } if name == "talqor_task_set_awaiting" => match args.as_slice() {
            [_, MirOperand::Local(local)] if local_ty(func, *local) == Some(&TyKind::Task) => {
                Some(*local)
            }
            _ => None,
        },
        _ => None,
    }
}

fn is_borrowed_runtime_result(rvalue: &MirRValue) -> bool {
    matches!(
        rvalue,
        MirRValue::RuntimeCall { func, .. } if func == "talqor_task_get_awaiting"
    )
}

fn note_maybe_escaping_rvalue(
    rvalue: &MirRValue,
    func: &MirFunction,
    maybe_escaping: &mut HashSet<LocalId>,
) {
    match rvalue {
        MirRValue::Call { args, .. } => {
            note_pointer_operands(args, func, maybe_escaping);
        }
        MirRValue::ClosureCall { closure, args, .. } => {
            note_pointer_operand(closure, func, maybe_escaping);
            note_pointer_operands(args, func, maybe_escaping);
        }
        MirRValue::VirtualCall { receiver, args, .. } => {
            note_pointer_operand(receiver, func, maybe_escaping);
            note_pointer_operands(args, func, maybe_escaping);
        }
        MirRValue::RuntimeCall {
            func: callee, args, ..
        } => {
            if runtime_call_may_escape_args(callee) {
                note_pointer_operands(args, func, maybe_escaping);
            }
        }
        _ => {}
    }
}

fn note_maybe_escaping_terminator(
    term: &MirTerminator,
    func: &MirFunction,
    maybe_escaping: &mut HashSet<LocalId>,
) {
    if let MirTerminator::Return(op) = term {
        note_pointer_operand(op, func, maybe_escaping);
    }
}

fn runtime_call_may_escape_args(callee: &str) -> bool {
    if matches!(
        callee,
        "talqor_iter_from_list" | "talqor_task_set_awaiting" | "talqor_task_get_awaiting"
    ) {
        return false;
    }

    matches!(
        classify_runtime_call(callee),
        RuntimeEffect::Impure | RuntimeEffect::MayRaise
    )
}

fn note_pointer_operands(
    operands: &[MirOperand],
    func: &MirFunction,
    maybe_escaping: &mut HashSet<LocalId>,
) {
    for operand in operands {
        note_pointer_operand(operand, func, maybe_escaping);
    }
}

fn note_pointer_operand(
    operand: &MirOperand,
    func: &MirFunction,
    maybe_escaping: &mut HashSet<LocalId>,
) {
    if let MirOperand::Local(local) = operand {
        if matches!(local_ty(func, *local), Some(ty) if ty.is_pointer()) {
            maybe_escaping.insert(*local);
        }
    }
}

fn local_ty(func: &MirFunction, local: LocalId) -> Option<&TyKind> {
    func.locals.get(local as usize).map(|info| &info.ty)
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::hir::TyKind;
    use crate::mir::{MirBlock, MirFuncSig, MirLocal};

    use super::*;

    fn function(stmts: Vec<MirStmt>, locals: Vec<MirLocal>) -> MirFunction {
        MirFunction {
            name: "ownership".to_string(),
            sig: MirFuncSig {
                params: vec![],
                return_ty: TyKind::Void,
            },
            locals,
            blocks: vec![MirBlock {
                id: 0,
                stmts,
                terminator: Some(MirTerminator::ReturnVoid),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        }
    }

    #[test]
    fn ownership_analysis_counts_handoffs_and_borrows() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "list".to_string(),
                ty: TyKind::untyped_list(),
            },
            MirLocal {
                id: 1,
                name: "iter".to_string(),
                ty: TyKind::Iterator,
            },
            MirLocal {
                id: 2,
                name: "task".to_string(),
                ty: TyKind::Task,
            },
            MirLocal {
                id: 3,
                name: "child".to_string(),
                ty: TyKind::Task,
            },
            MirLocal {
                id: 4,
                name: "borrowed".to_string(),
                ty: TyKind::Task,
            },
            MirLocal {
                id: 5,
                name: "dummy".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let func = function(
            vec![
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_iter_from_list".to_string(),
                        args: vec![MirOperand::Local(0)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Iterator,
                    },
                ),
                MirStmt::Assign(
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_set_awaiting".to_string(),
                        args: vec![MirOperand::Local(2), MirOperand::Local(3)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    4,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_get_awaiting".to_string(),
                        args: vec![MirOperand::Local(2)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Task,
                    },
                ),
            ],
            locals,
        );

        let summary = analyze_ownership(&func);
        assert_eq!(summary.handoff_candidates, 2);
        assert_eq!(summary.consumed, 2);
        assert_eq!(summary.borrowed, 1);
    }
}
