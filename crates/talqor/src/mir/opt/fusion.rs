use crate::ast::BinaryOp;
use crate::hir::TyKind;
use crate::mir::{LocalId, MirFunction, MirModule, MirOperand, MirRValue, MirStmt, MirTerminator};

use super::analysis::{analyze_control_flow, analyze_loops, DominatorTree};
use super::intrinsic::MirRuntimeIntrinsic;
use super::pass::{MirPass, OptLevel, PassContext, PassResult};

#[derive(Debug, Default)]
pub struct ListDirectIterationPass;

impl MirPass for ListDirectIterationPass {
    fn name(&self) -> &'static str {
        "list-direct-iteration"
    }

    fn run(&self, module: &mut MirModule, ctx: &mut PassContext) -> PassResult {
        if ctx.opt_level != OptLevel::O2 || !ctx.enable_container_fusion {
            return PassResult::unchanged();
        }

        let mut changed = false;
        for func in &mut module.functions {
            changed |= rewrite_list_iteration(func);
        }

        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

#[derive(Debug, Clone, Copy)]
struct ListIterPattern {
    preheader: u32,
    header: u32,
    body: u32,
    exit: u32,
    iter_local: LocalId,
    list_local: LocalId,
    has_next_local: LocalId,
    tag_local: LocalId,
    data_local: LocalId,
}

fn rewrite_list_iteration(func: &mut MirFunction) -> bool {
    let cfg = analyze_control_flow(func);
    let dom = DominatorTree::compute(func, &cfg);
    let loops = analyze_loops(func, &cfg, &dom);
    let mut changed = false;

    for loop_info in loops {
        let Some(pattern) = match_list_iter_pattern(func, &loop_info) else {
            continue;
        };
        if list_mutated_in_loop(func, &loop_info.body, pattern.list_local) {
            continue;
        }
        apply_list_iter_pattern(func, pattern);
        changed = true;
    }

    changed
}

fn match_list_iter_pattern(
    func: &MirFunction,
    loop_info: &super::analysis::LoopInfo,
) -> Option<ListIterPattern> {
    if loop_info.body.len() != 2 {
        return None;
    }
    let preheader = loop_info.preheader?;
    let header = loop_info.header;
    let header_block = &func.blocks[header as usize];
    let MirTerminator::Branch {
        cond,
        then_block,
        else_block,
    } = header_block.terminator.as_ref()?
    else {
        return None;
    };
    let body = if loop_info.body.contains(then_block) && !loop_info.body.contains(else_block) {
        *then_block
    } else if loop_info.body.contains(else_block) && !loop_info.body.contains(then_block) {
        *else_block
    } else {
        return None;
    };
    let exit = if body == *then_block {
        *else_block
    } else {
        *then_block
    };
    if !matches!(
        func.blocks[body as usize].terminator,
        Some(MirTerminator::Goto(target)) if target == header
    ) {
        return None;
    }

    let has_next_local = local_operand(cond)?;
    let iter_local = match_iter_has_next(header_block, has_next_local)?;
    let list_local = match_iter_from_list(&func.blocks[preheader as usize], iter_local)?;
    let (tag_local, data_local) = match_iter_next_pair(&func.blocks[body as usize], iter_local)?;

    Some(ListIterPattern {
        preheader,
        header,
        body,
        exit,
        iter_local,
        list_local,
        has_next_local,
        tag_local,
        data_local,
    })
}

fn match_iter_has_next(block: &crate::mir::MirBlock, cond_local: LocalId) -> Option<LocalId> {
    block.stmts.iter().find_map(|stmt| match stmt {
        MirStmt::Assign(
            dst,
            MirRValue::RuntimeCall {
                func, args, ret_ty, ..
            },
        ) if *dst == cond_local && func == "talqor_iter_has_next" && *ret_ty == TyKind::Int64 => {
            args.first().and_then(local_operand)
        }
        _ => None,
    })
}

fn match_iter_from_list(block: &crate::mir::MirBlock, iter_local: LocalId) -> Option<LocalId> {
    block.stmts.iter().find_map(|stmt| match stmt {
        MirStmt::Assign(
            dst,
            MirRValue::RuntimeCall {
                func, args, ret_ty, ..
            },
        ) if *dst == iter_local
            && func == "talqor_iter_from_list"
            && matches!(ret_ty, TyKind::Iterator | TyKind::Int64) =>
        {
            args.first().and_then(local_operand)
        }
        _ => None,
    })
}

fn match_iter_next_pair(
    block: &crate::mir::MirBlock,
    iter_local: LocalId,
) -> Option<(LocalId, LocalId)> {
    if block.stmts.len() < 2 {
        return None;
    }
    let MirStmt::Assign(
        tag_local,
        MirRValue::RuntimeCall {
            func: tag_func,
            args: tag_args,
            ..
        },
    ) = &block.stmts[0]
    else {
        return None;
    };
    let MirStmt::Assign(
        data_local,
        MirRValue::RuntimeCall {
            func: data_func,
            args: data_args,
            ..
        },
    ) = &block.stmts[1]
    else {
        return None;
    };
    if tag_func != "talqor_iter_next_tag"
        || !matches!(tag_args.first(), Some(MirOperand::Local(local)) if *local == iter_local)
    {
        return None;
    }
    if !matches!(
        data_func.as_str(),
        "talqor_iter_next_data" | "talqor_intrinsic_list_iter_next_fast"
    ) || !matches!(data_args.first(), Some(MirOperand::Local(local)) if *local == iter_local)
    {
        return None;
    }
    Some((*tag_local, *data_local))
}

fn apply_list_iter_pattern(func: &mut MirFunction, pattern: ListIterPattern) {
    let idx_local = add_local(func, "__list_iter_idx", TyKind::Int64);
    let len_local = add_local(func, "__list_iter_len", TyKind::Int64);
    if let Some(local) = func.locals.get_mut(pattern.has_next_local as usize) {
        local.ty = TyKind::Bool;
    }

    let preheader = &mut func.blocks[pattern.preheader as usize];
    let mut replacement = Vec::with_capacity(preheader.stmts.len() + 1);
    for stmt in std::mem::take(&mut preheader.stmts) {
        if matches!(
            &stmt,
            MirStmt::Assign(dst, MirRValue::RuntimeCall { func, .. })
                if *dst == pattern.iter_local && func == "talqor_iter_from_list"
        ) {
            replacement.push(MirStmt::Assign(
                idx_local,
                MirRValue::Use(MirOperand::ConstInt(0)),
            ));
            let intrinsic = MirRuntimeIntrinsic::ListLenKnown;
            replacement.push(MirStmt::Assign(
                len_local,
                MirRValue::RuntimeCall {
                    func: intrinsic.runtime_name().to_string(),
                    args: vec![MirOperand::Local(pattern.list_local)],
                    arg_types: intrinsic.arg_types().to_vec(),
                    ret_ty: intrinsic.ret_ty(),
                },
            ));
        } else {
            replacement.push(stmt);
        }
    }
    preheader.stmts = replacement;

    for stmt in &mut func.blocks[pattern.header as usize].stmts {
        if matches!(stmt, MirStmt::Assign(dst, _) if *dst == pattern.has_next_local) {
            *stmt = MirStmt::Assign(
                pattern.has_next_local,
                MirRValue::BinaryOp(
                    BinaryOp::Lt,
                    MirOperand::Local(idx_local),
                    MirOperand::Local(len_local),
                    TyKind::Bool,
                ),
            );
        }
    }

    let body = &mut func.blocks[pattern.body as usize];
    body.stmts[0] = MirStmt::Assign(
        pattern.tag_local,
        MirRValue::RuntimeCall {
            func: "talqor_list_get_tag".to_string(),
            args: vec![
                MirOperand::Local(pattern.list_local),
                MirOperand::Local(idx_local),
            ],
            arg_types: vec![TyKind::List, TyKind::Int64],
            ret_ty: TyKind::Int64,
        },
    );
    body.stmts[1] = MirStmt::Assign(
        pattern.data_local,
        MirRValue::RuntimeCall {
            func: "talqor_list_get_data".to_string(),
            args: vec![
                MirOperand::Local(pattern.list_local),
                MirOperand::Local(idx_local),
            ],
            arg_types: vec![TyKind::List, TyKind::Int64],
            ret_ty: TyKind::Int64,
        },
    );
    body.stmts.push(MirStmt::Assign(
        idx_local,
        MirRValue::BinaryOp(
            BinaryOp::Add,
            MirOperand::Local(idx_local),
            MirOperand::ConstInt(1),
            TyKind::Int64,
        ),
    ));
    let _ = pattern.exit;
}

fn add_local(func: &mut MirFunction, prefix: &str, ty: TyKind) -> LocalId {
    let id = func.locals.len() as LocalId;
    func.locals.push(crate::mir::MirLocal {
        id,
        name: format!("{}_{}", prefix, id),
        ty,
    });
    id
}

fn list_mutated_in_loop(
    func: &MirFunction,
    body: &std::collections::BTreeSet<u32>,
    list_local: LocalId,
) -> bool {
    body.iter().any(|block_id| {
        func.blocks[*block_id as usize].stmts.iter().any(|stmt| {
            let MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. }) = stmt else {
                return false;
            };
            matches!(
                func.as_str(),
                "talqor_list_push" | "talqor_intrinsic_list_push_reserved" | "talqor_list_set"
            ) && matches!(args.first(), Some(MirOperand::Local(local)) if *local == list_local)
        })
    })
}

fn local_operand(operand: &MirOperand) -> Option<LocalId> {
    match operand {
        MirOperand::Local(local) => Some(*local),
        MirOperand::ConstInt(_) | MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => None,
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::mir::{MirBlock, MirFuncSig, MirLocal};

    use super::*;

    #[test]
    fn rewrites_simple_list_iterator_loop() {
        let mut module = MirModule {
            externs: vec![],
            functions: vec![MirFunction {
                name: "list_iter".to_string(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Void,
                },
                locals: vec![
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
                        name: "has_next".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 3,
                        name: "tag".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 4,
                        name: "data".to_string(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![MirStmt::Assign(
                            1,
                            MirRValue::RuntimeCall {
                                func: "talqor_iter_from_list".to_string(),
                                args: vec![MirOperand::Local(0)],
                                arg_types: vec![TyKind::List],
                                ret_ty: TyKind::Iterator,
                            },
                        )],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![MirStmt::Assign(
                            2,
                            MirRValue::RuntimeCall {
                                func: "talqor_iter_has_next".to_string(),
                                args: vec![MirOperand::Local(1)],
                                arg_types: vec![TyKind::Iterator],
                                ret_ty: TyKind::Int64,
                            },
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
                                MirRValue::RuntimeCall {
                                    func: "talqor_iter_next_tag".to_string(),
                                    args: vec![MirOperand::Local(1)],
                                    arg_types: vec![TyKind::Iterator],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                            MirStmt::Assign(
                                4,
                                MirRValue::RuntimeCall {
                                    func: "talqor_iter_next_data".to_string(),
                                    args: vec![MirOperand::Local(1)],
                                    arg_types: vec![TyKind::Iterator],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                        ],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 3,
                        stmts: vec![],
                        terminator: Some(MirTerminator::ReturnVoid),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
        };

        let pass = ListDirectIterationPass;
        assert!(
            pass.run(&mut module, &mut PassContext::new(OptLevel::O2))
                .changed
        );
        let func = &module.functions[0];
        assert!(!func.blocks.iter().any(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                        if func.starts_with("talqor_iter_")
                )
            })
        }));
    }
}
