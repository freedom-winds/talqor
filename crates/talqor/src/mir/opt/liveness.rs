use std::collections::{HashMap, HashSet};

use crate::mir::{BlockId, LocalId, MirFunction, MirOperand, MirRValue, MirStmt, MirTerminator};

#[derive(Debug, Clone)]
pub struct LivenessInfo {
    pub live_in: Vec<HashSet<LocalId>>,
    pub live_out: Vec<HashSet<LocalId>>,
}

pub fn analyze_function_liveness(func: &MirFunction) -> LivenessInfo {
    analyze_function_liveness_with_extra_successors(func, &HashMap::new())
}

pub(crate) fn analyze_function_liveness_with_extra_successors(
    func: &MirFunction,
    extra_successors: &HashMap<BlockId, Vec<BlockId>>,
) -> LivenessInfo {
    let mut use_sets = vec![HashSet::new(); func.blocks.len()];
    let mut def_sets = vec![HashSet::new(); func.blocks.len()];

    for (block_idx, block) in func.blocks.iter().enumerate() {
        let mut use_set = HashSet::new();
        let mut def_set = HashSet::new();

        for stmt in &block.stmts {
            match stmt {
                MirStmt::Assign(dst, rvalue) => {
                    for used in locals_used_in_rvalue(rvalue) {
                        if !def_set.contains(&used) {
                            use_set.insert(used);
                        }
                    }
                    def_set.insert(*dst);
                }
            }
        }

        if let Some(term) = &block.terminator {
            for used in locals_used_in_terminator(term) {
                if !def_set.contains(&used) {
                    use_set.insert(used);
                }
            }
        }

        use_sets[block_idx] = use_set;
        def_sets[block_idx] = def_set;
    }

    let mut live_in = vec![HashSet::new(); func.blocks.len()];
    let mut live_out = vec![HashSet::new(); func.blocks.len()];

    loop {
        let mut changed = false;

        for block_idx in (0..func.blocks.len()).rev() {
            let mut new_live_out = HashSet::new();
            for succ in successor_blocks(
                func.blocks[block_idx].terminator.as_ref(),
                extra_successors.get(&(block_idx as BlockId)),
            ) {
                if let Some(succ_live_in) = live_in.get(succ as usize) {
                    new_live_out.extend(succ_live_in.iter().copied());
                }
            }

            let mut new_live_in = use_sets[block_idx].clone();
            for local in &new_live_out {
                if !def_sets[block_idx].contains(local) {
                    new_live_in.insert(*local);
                }
            }

            if new_live_out != live_out[block_idx] || new_live_in != live_in[block_idx] {
                live_out[block_idx] = new_live_out;
                live_in[block_idx] = new_live_in;
                changed = true;
            }
        }

        if !changed {
            break;
        }
    }

    LivenessInfo { live_in, live_out }
}

pub(crate) fn live_after_each_statement(func: &MirFunction) -> Vec<Vec<HashSet<LocalId>>> {
    live_after_each_statement_with_extra_successors(func, &HashMap::new())
}

pub(crate) fn live_after_each_statement_with_extra_successors(
    func: &MirFunction,
    extra_successors: &HashMap<BlockId, Vec<BlockId>>,
) -> Vec<Vec<HashSet<LocalId>>> {
    let info = analyze_function_liveness_with_extra_successors(func, extra_successors);
    let mut live_after = vec![Vec::new(); func.blocks.len()];

    for (block_idx, block) in func.blocks.iter().enumerate() {
        let mut live = info.live_out[block_idx].clone();
        if let Some(term) = block.terminator.as_ref() {
            live.extend(locals_used_in_terminator(term));
        }

        let mut block_live_after = vec![HashSet::new(); block.stmts.len()];
        for stmt_idx in (0..block.stmts.len()).rev() {
            block_live_after[stmt_idx] = live.clone();
            apply_statement_transfer(&block.stmts[stmt_idx], &mut live);
        }

        live_after[block_idx] = block_live_after;
    }

    live_after
}

pub(crate) fn locals_used_in_rvalue(rvalue: &MirRValue) -> HashSet<LocalId> {
    let mut locals = HashSet::new();
    match rvalue {
        MirRValue::Use(op)
        | MirRValue::PrintInt(op)
        | MirRValue::PrintFloat(op)
        | MirRValue::PrintBool(op)
        | MirRValue::PrintStr(op)
        | MirRValue::StrFromInt(op)
        | MirRValue::StrFromFloat(op) => {
            collect_operand_local(op, &mut locals);
        }
        MirRValue::BinaryOp(_, left, right, _)
        | MirRValue::StrConcat(left, right)
        | MirRValue::PowInt(left, right)
        | MirRValue::PowFloat(left, right) => {
            collect_operand_local(left, &mut locals);
            collect_operand_local(right, &mut locals);
        }
        MirRValue::UnaryOp(_, operand, _) => {
            collect_operand_local(operand, &mut locals);
        }
        MirRValue::StringBuilderAppendLiteral { builder, .. } => {
            collect_operand_local(builder, &mut locals);
        }
        MirRValue::Call { args, .. } | MirRValue::RuntimeCall { args, .. } => {
            for arg in args {
                collect_operand_local(arg, &mut locals);
            }
        }
        MirRValue::ClosureCall { closure, args, .. } => {
            collect_operand_local(closure, &mut locals);
            for arg in args {
                collect_operand_local(arg, &mut locals);
            }
        }
        MirRValue::VirtualCall { receiver, args, .. } => {
            collect_operand_local(receiver, &mut locals);
            for arg in args {
                collect_operand_local(arg, &mut locals);
            }
        }
        MirRValue::FuncAddr(_) | MirRValue::StringLit(_) | MirRValue::ImmortalStringLit(_) => {}
    }
    locals
}

pub(crate) fn locals_used_in_terminator(term: &MirTerminator) -> HashSet<LocalId> {
    let mut locals = HashSet::new();
    match term {
        MirTerminator::Return(op) => collect_operand_local(op, &mut locals),
        MirTerminator::Branch { cond, .. } => collect_operand_local(cond, &mut locals),
        MirTerminator::ReturnVoid | MirTerminator::Goto(_) => {}
    }
    locals
}

fn collect_operand_local(operand: &MirOperand, locals: &mut HashSet<LocalId>) {
    if let MirOperand::Local(local) = operand {
        locals.insert(*local);
    }
}

fn apply_statement_transfer(stmt: &MirStmt, live: &mut HashSet<LocalId>) {
    match stmt {
        MirStmt::Assign(dst, rvalue) => {
            live.remove(dst);
            live.extend(locals_used_in_rvalue(rvalue));
        }
    }
}

fn successor_blocks(
    term: Option<&MirTerminator>,
    extra_successors: Option<&Vec<BlockId>>,
) -> Vec<BlockId> {
    let mut blocks = match term {
        Some(MirTerminator::Goto(target)) => vec![*target],
        Some(MirTerminator::Branch {
            then_block,
            else_block,
            ..
        }) => vec![*then_block, *else_block],
        Some(MirTerminator::Return(_)) | Some(MirTerminator::ReturnVoid) | None => Vec::new(),
    };
    if let Some(extra) = extra_successors {
        blocks.extend(extra.iter().copied());
    }
    blocks
}

#[cfg(test)]
mod tests {
    use std::collections::{HashMap, HashSet};

    use crate::hir::TyKind;
    use crate::mir::{MirBlock, MirFuncSig, MirLocal};

    use super::*;

    fn simple_function() -> MirFunction {
        MirFunction {
            name: "live".to_string(),
            sig: MirFuncSig {
                params: vec![TyKind::Int64],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "x".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 1,
                    name: "a".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 2,
                    name: "b".to_string(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(1, MirRValue::Use(MirOperand::Local(0))),
                    MirStmt::Assign(2, MirRValue::Use(MirOperand::Local(1))),
                ],
                terminator: Some(MirTerminator::Return(MirOperand::Local(2))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        }
    }

    #[test]
    fn liveness_marks_transitive_param_use() {
        let func = simple_function();
        let info = analyze_function_liveness(&func);
        assert!(info.live_in[0].contains(&0));
        assert!(!info.live_in[0].contains(&1));
        assert!(!info.live_in[0].contains(&2));
        assert!(info.live_out[0].is_empty());
    }

    #[test]
    fn liveness_handles_branch_successors() {
        let func = MirFunction {
            name: "branchy".to_string(),
            sig: MirFuncSig {
                params: vec![],
                return_ty: TyKind::Int64,
            },
            locals: vec![MirLocal {
                id: 0,
                name: "cond".to_string(),
                ty: TyKind::Bool,
            }],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(0),
                        then_block: 1,
                        else_block: 2,
                    }),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::ConstInt(1))),
                },
                MirBlock {
                    id: 2,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::ConstInt(2))),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };

        let info = analyze_function_liveness(&func);
        assert!(info.live_in[0].contains(&0));
    }

    #[test]
    fn statement_live_after_tracks_downstream_uses() {
        let func = simple_function();
        let live_after = live_after_each_statement(&func);
        assert!(live_after[0][0].contains(&1));
        assert!(live_after[0][1].contains(&2));
        assert!(!live_after[0][1].contains(&1));
    }

    #[test]
    fn liveness_supports_extra_successor_edges() {
        let func = MirFunction {
            name: "asyncish".to_string(),
            sig: MirFuncSig {
                params: vec![],
                return_ty: TyKind::Int64,
            },
            locals: vec![MirLocal {
                id: 0,
                name: "x".to_string(),
                ty: TyKind::Int64,
            }],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::ConstInt(0))),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(0))),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };

        let without_extra = analyze_function_liveness(&func);
        assert!(!without_extra.live_out[0].contains(&0));

        let mut extra = HashMap::new();
        extra.insert(0, vec![1]);
        let with_extra = analyze_function_liveness_with_extra_successors(&func, &extra);
        assert!(with_extra.live_out[0].contains(&0));
    }
}
