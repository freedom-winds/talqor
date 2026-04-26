use std::collections::{HashMap, HashSet};

use crate::hir::TyKind;
use crate::mir::{LocalId, MirFunction, MirModule, MirOperand, MirRValue, MirStmt};

use super::liveness::live_after_each_statement;
use super::pass::{MirPass, PassContext, PassResult};

#[derive(Debug, Default)]
pub struct ArcCleanupPass;

impl MirPass for ArcCleanupPass {
    fn name(&self) -> &'static str {
        "arc_cleanup"
    }

    fn run(&self, module: &mut MirModule, _ctx: &mut PassContext) -> PassResult {
        let changed = module
            .functions
            .iter_mut()
            .fold(false, |changed, func| cleanup_function(func) || changed);
        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

fn cleanup_function(func: &mut MirFunction) -> bool {
    let live_after = live_after_each_statement(func);
    let predecessors = predecessor_indices(func);
    let mut changed = false;
    let mut removed_by_block: Vec<HashSet<usize>> = vec![HashSet::new(); func.blocks.len()];

    for block_idx in 0..func.blocks.len() {
        let stmts = func.blocks[block_idx].stmts.clone();

        for (stmt_idx, stmt) in stmts.iter().enumerate() {
            if let Some(borrowed_local) = borrowed_runtime_result(stmt) {
                changed |= func.moved_locals.insert(borrowed_local);
            }

            let Some(consumed_local) = ownership_transfer_source(stmt, &func.locals) else {
                continue;
            };
            if live_after[block_idx][stmt_idx].contains(&consumed_local) {
                continue;
            }

            changed |= func.moved_locals.insert(consumed_local);

            if stmt_idx > 0 {
                if redundant_retain_before_transfer(
                    &stmts[stmt_idx - 1],
                    consumed_local,
                    func.locals[consumed_local as usize].ty,
                    &live_after[block_idx][stmt_idx - 1],
                ) {
                    removed_by_block[block_idx].insert(stmt_idx - 1);
                    changed = true;
                }
            } else if let Some((pred_idx, pred_stmt_idx)) = redundant_retain_predecessor(
                func,
                &predecessors,
                block_idx,
                consumed_local,
                &live_after,
            ) {
                removed_by_block[pred_idx].insert(pred_stmt_idx);
                changed = true;
            }
        }
    }

    for (block_idx, removed) in removed_by_block.iter().enumerate() {
        if !removed.is_empty() {
            let stmts = func.blocks[block_idx].stmts.clone();
            func.blocks[block_idx].stmts = stmts
                .into_iter()
                .enumerate()
                .filter_map(|(stmt_idx, stmt)| (!removed.contains(&stmt_idx)).then_some(stmt))
                .collect();
        }
    }

    changed
}

fn predecessor_indices(func: &MirFunction) -> HashMap<u32, Vec<usize>> {
    let mut predecessors: HashMap<u32, Vec<usize>> = HashMap::new();
    for (idx, block) in func.blocks.iter().enumerate() {
        if let Some(crate::mir::MirTerminator::Goto(target)) = block.terminator.as_ref() {
            predecessors.entry(*target).or_default().push(idx);
        }
    }
    predecessors
}

fn redundant_retain_predecessor(
    func: &MirFunction,
    predecessors: &HashMap<u32, Vec<usize>>,
    block_idx: usize,
    consumed_local: LocalId,
    live_after: &[Vec<HashSet<LocalId>>],
) -> Option<(usize, usize)> {
    let block_id = func.blocks[block_idx].id;
    let preds = predecessors.get(&block_id)?;
    let [pred_idx] = preds.as_slice() else {
        return None;
    };
    let pred = &func.blocks[*pred_idx];
    let pred_stmt_idx = pred.stmts.len().checked_sub(1)?;
    let source_ty = func.locals[consumed_local as usize].ty;
    redundant_retain_before_transfer(
        &pred.stmts[pred_stmt_idx],
        consumed_local,
        source_ty,
        &live_after[*pred_idx][pred_stmt_idx],
    )
    .then_some((*pred_idx, pred_stmt_idx))
}

fn ownership_transfer_source(stmt: &MirStmt, locals: &[crate::mir::MirLocal]) -> Option<LocalId> {
    match stmt {
        MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. })
            if func == "talqor_iter_from_list" =>
        {
            match args.as_slice() {
                [MirOperand::Local(local)] if locals[*local as usize].ty == TyKind::List => {
                    Some(*local)
                }
                _ => None,
            }
        }
        MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. })
            if func == "talqor_task_set_awaiting" =>
        {
            match args.as_slice() {
                [_, MirOperand::Local(local)] if locals[*local as usize].ty == TyKind::Task => {
                    Some(*local)
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn borrowed_runtime_result(stmt: &MirStmt) -> Option<LocalId> {
    match stmt {
        MirStmt::Assign(dst, MirRValue::RuntimeCall { func, .. })
            if func == "talqor_task_get_awaiting" =>
        {
            Some(*dst)
        }
        _ => None,
    }
}

fn redundant_retain_before_transfer(
    stmt: &MirStmt,
    source: LocalId,
    source_ty: TyKind,
    live_after: &HashSet<LocalId>,
) -> bool {
    match stmt {
        MirStmt::Assign(dst, MirRValue::RuntimeCall { func, args, .. })
            if func == "talqor_arc_retain" && !live_after.contains(dst) =>
        {
            matches!(
                args.as_slice(),
                [MirOperand::ConstInt(tag), MirOperand::Local(local)]
                    if *tag == source_ty.tag() && *local == source
            )
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::hir::TyKind;
    use crate::mir::{MirBlock, MirFuncSig, MirLocal, MirModule, MirTerminator};
    use crate::runtime;

    use super::*;
    use crate::mir::opt::{verify_module, OptLevel};

    fn single_block_module(stmts: Vec<MirStmt>, locals: Vec<MirLocal>) -> MirModule {
        MirModule {
            functions: vec![MirFunction {
                name: "handoff".to_string(),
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
            }],
            externs: vec![],
        }
    }

    #[test]
    fn arc_cleanup_marks_iterator_handoff_as_moved_and_drops_retain() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "list".to_string(),
                ty: TyKind::List,
            },
            MirLocal {
                id: 1,
                name: "iter".to_string(),
                ty: TyKind::Iterator,
            },
            MirLocal {
                id: 2,
                name: "dummy".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = single_block_module(
            vec![
                MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_retain".to_string(),
                        args: vec![
                            MirOperand::ConstInt(runtime::TAG_LIST),
                            MirOperand::Local(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_iter_from_list".to_string(),
                        args: vec![MirOperand::Local(0)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Iterator,
                    },
                ),
            ],
            locals,
        );

        let mut ctx = PassContext::new(OptLevel::O2);
        let result = ArcCleanupPass.run(&mut module, &mut ctx);
        assert!(result.changed);

        let func = &module.functions[0];
        assert_eq!(func.blocks[0].stmts.len(), 1);
        assert!(func.moved_locals.contains(&0));
        verify_module(&module).expect("arc cleanup produced invalid MIR");
    }

    #[test]
    fn arc_cleanup_drops_retain_across_trivial_goto_boundary() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "list".to_string(),
                ty: TyKind::List,
            },
            MirLocal {
                id: 1,
                name: "iter".to_string(),
                ty: TyKind::Iterator,
            },
            MirLocal {
                id: 2,
                name: "dummy".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = MirModule {
            functions: vec![MirFunction {
                name: "handoff".to_string(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Void,
                },
                locals,
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![MirStmt::Assign(
                            2,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_retain".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(runtime::TAG_LIST),
                                    MirOperand::Local(0),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        )],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![MirStmt::Assign(
                            1,
                            MirRValue::RuntimeCall {
                                func: "talqor_iter_from_list".to_string(),
                                args: vec![MirOperand::Local(0)],
                                arg_types: vec![TyKind::Int64],
                                ret_ty: TyKind::Iterator,
                            },
                        )],
                        terminator: Some(MirTerminator::ReturnVoid),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
            externs: vec![],
        };

        let mut ctx = PassContext::new(OptLevel::O2);
        let result = ArcCleanupPass.run(&mut module, &mut ctx);
        assert!(result.changed);
        assert!(module.functions[0].blocks[0].stmts.is_empty());
        assert_eq!(module.functions[0].blocks[1].stmts.len(), 1);
        verify_module(&module).expect("arc cleanup produced invalid MIR");
    }

    #[test]
    fn arc_cleanup_does_not_cross_branch_join_boundary() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "list".to_string(),
                ty: TyKind::List,
            },
            MirLocal {
                id: 1,
                name: "iter".to_string(),
                ty: TyKind::Iterator,
            },
            MirLocal {
                id: 2,
                name: "dummy".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 3,
                name: "cond".to_string(),
                ty: TyKind::Bool,
            },
        ];
        let mut module = MirModule {
            functions: vec![MirFunction {
                name: "handoff".to_string(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Void,
                },
                locals,
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![MirStmt::Assign(
                            2,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_retain".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(runtime::TAG_LIST),
                                    MirOperand::Local(0),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        )],
                        terminator: Some(MirTerminator::Branch {
                            cond: MirOperand::Local(3),
                            then_block: 1,
                            else_block: 2,
                        }),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![MirStmt::Assign(
                            1,
                            MirRValue::RuntimeCall {
                                func: "talqor_iter_from_list".to_string(),
                                args: vec![MirOperand::Local(0)],
                                arg_types: vec![TyKind::Int64],
                                ret_ty: TyKind::Iterator,
                            },
                        )],
                        terminator: Some(MirTerminator::ReturnVoid),
                    },
                    MirBlock {
                        id: 2,
                        stmts: vec![],
                        terminator: Some(MirTerminator::ReturnVoid),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
            externs: vec![],
        };

        let mut ctx = PassContext::new(OptLevel::O2);
        let result = ArcCleanupPass.run(&mut module, &mut ctx);
        assert!(result.changed);
        assert_eq!(module.functions[0].blocks[0].stmts.len(), 1);
    }

    #[test]
    fn arc_cleanup_marks_task_handoff_and_borrowed_child() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "self".to_string(),
                ty: TyKind::Task,
            },
            MirLocal {
                id: 1,
                name: "child".to_string(),
                ty: TyKind::Task,
            },
            MirLocal {
                id: 2,
                name: "borrow".to_string(),
                ty: TyKind::Task,
            },
            MirLocal {
                id: 3,
                name: "dummy".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = single_block_module(
            vec![
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_set_awaiting".to_string(),
                        args: vec![MirOperand::Local(0), MirOperand::Local(1)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_get_awaiting".to_string(),
                        args: vec![MirOperand::Local(0)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Task,
                    },
                ),
            ],
            locals,
        );

        let mut ctx = PassContext::new(OptLevel::O2);
        let result = ArcCleanupPass.run(&mut module, &mut ctx);
        assert!(result.changed);

        let moved = &module.functions[0].moved_locals;
        assert!(moved.contains(&1));
        assert!(moved.contains(&2));
    }

    #[test]
    fn arc_cleanup_leaves_closure_capture_handoffs_untouched() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "closure".to_string(),
                ty: TyKind::Closure,
            },
            MirLocal {
                id: 1,
                name: "captured".to_string(),
                ty: TyKind::List,
            },
            MirLocal {
                id: 2,
                name: "dummy".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = single_block_module(
            vec![MirStmt::Assign(
                2,
                MirRValue::RuntimeCall {
                    func: "talqor_closure_set_env".to_string(),
                    args: vec![
                        MirOperand::Local(0),
                        MirOperand::ConstInt(0),
                        MirOperand::Local(1),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            )],
            locals,
        );

        let mut ctx = PassContext::new(OptLevel::O2);
        let result = ArcCleanupPass.run(&mut module, &mut ctx);
        assert!(!result.changed);
        assert!(module.functions[0].moved_locals.is_empty());
    }
}
