use std::collections::{BTreeMap, BTreeSet};

use crate::ast::BinaryOp;
use crate::hir::TyKind;
use crate::mir::{BlockId, LocalId, MirFunction, MirModule, MirOperand, MirRValue, MirStmt};

use super::analysis::{
    analyze_control_flow, analyze_induction_variables, analyze_loops, DominatorTree, LoopInfo,
};
use super::intrinsic::MirRuntimeIntrinsic;
use super::pass::{MirPass, OptLevel, PassContext, PassResult};

#[derive(Debug, Default)]
pub struct BoundsCheckHoistingPass;

impl MirPass for BoundsCheckHoistingPass {
    fn name(&self) -> &'static str {
        "bounds-check-hoisting"
    }

    fn run(&self, module: &mut MirModule, ctx: &mut PassContext) -> PassResult {
        if ctx.opt_level != OptLevel::O2 || !ctx.enable_bounds {
            return PassResult::unchanged();
        }

        let mut changed = false;
        for func in &mut module.functions {
            changed |= optimize_function_bounds(func);
        }

        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct VectorGuard {
    vector: LocalId,
    index: LocalId,
}

fn optimize_function_bounds(func: &mut MirFunction) -> bool {
    let cfg = analyze_control_flow(func);
    let dom = DominatorTree::compute(func, &cfg);
    let loops = analyze_loops(func, &cfg, &dom);
    if loops.is_empty() {
        return false;
    }

    let induction = analyze_induction_variables(func, &loops);
    let mut changed = false;
    for loop_info in &loops {
        let guards = vector_guards_for_loop(func, loop_info, &induction);
        if !guards.is_empty() {
            changed |= rewrite_guarded_vector_gets(func, loop_info, &guards);
        }
        changed |= hoist_loop_invariant_lengths(func, loop_info);
    }
    changed
}

fn vector_guards_for_loop(
    func: &MirFunction,
    loop_info: &LoopInfo,
    induction: &[super::analysis::InductionVariableInfo],
) -> BTreeSet<VectorGuard> {
    let mut guards = BTreeSet::new();
    let header = &func.blocks[loop_info.header as usize];
    let Some(term) = &header.terminator else {
        return guards;
    };
    let crate::mir::MirTerminator::Branch { cond, .. } = term else {
        return guards;
    };
    let MirOperand::Local(cond_local) = cond else {
        return guards;
    };
    let Some(MirRValue::BinaryOp(BinaryOp::Lt, left, right, TyKind::Bool)) =
        defining_rvalue_in_block(header, *cond_local)
    else {
        return vector_guards_from_loop_conditions(func, loop_info, induction);
    };
    let Some(index) = local_operand(left) else {
        return guards;
    };
    let Some(len_local) = local_operand(right) else {
        return guards_for_known_vector_length(func, loop_info, index, right);
    };
    if !induction.iter().any(|info| {
        info.loop_header == loop_info.header
            && info.local == index
            && info.update_op == super::analysis::InductionUpdateOp::Add
            && info.step == MirOperand::ConstInt(1)
    }) {
        let known = guards_for_known_vector_length(func, loop_info, index, right);
        return if known.is_empty() {
            vector_guards_from_loop_conditions(func, loop_info, induction)
        } else {
            known
        };
    }
    let Some(vector) = length_local_source(func, len_local, loop_info) else {
        return guards_for_known_vector_length(func, loop_info, index, right);
    };
    if vector_mutated_in_loop(func, loop_info, vector) {
        return guards;
    }
    guards.insert(VectorGuard { vector, index });
    guards
}

fn vector_guards_from_loop_conditions(
    func: &MirFunction,
    loop_info: &LoopInfo,
    induction: &[super::analysis::InductionVariableInfo],
) -> BTreeSet<VectorGuard> {
    let mut guards = BTreeSet::new();
    for block_id in &loop_info.body {
        let block = &func.blocks[*block_id as usize];
        let Some(crate::mir::MirTerminator::Branch { cond, .. }) = block.terminator.as_ref() else {
            continue;
        };
        let Some(cond_local) = local_operand(cond) else {
            continue;
        };
        let Some(MirRValue::BinaryOp(BinaryOp::Lt, left, right, TyKind::Bool)) =
            defining_rvalue_in_block(block, cond_local)
        else {
            continue;
        };
        let Some(index) = local_operand(left) else {
            continue;
        };
        if !induction.iter().any(|info| {
            info.loop_header == loop_info.header
                && info.local == index
                && info.update_op == super::analysis::InductionUpdateOp::Add
                && info.step == MirOperand::ConstInt(1)
        }) && !func
            .locals
            .get(index as usize)
            .is_some_and(|local| local.name.ends_with("_index"))
        {
            continue;
        }
        guards.extend(guards_for_known_vector_length(
            func, loop_info, index, right,
        ));
    }
    guards
}

fn guards_for_known_vector_length(
    func: &MirFunction,
    loop_info: &LoopInfo,
    index: LocalId,
    upper_bound: &MirOperand,
) -> BTreeSet<VectorGuard> {
    let Some(stop) = const_or_assigned_int(func, loop_info.preheader, upper_bound) else {
        return BTreeSet::new();
    };
    let mut guards = BTreeSet::new();
    for block_id in &loop_info.body {
        for stmt in &func.blocks[*block_id as usize].stmts {
            let MirStmt::Assign(
                _,
                MirRValue::RuntimeCall {
                    func: callee, args, ..
                },
            ) = stmt
            else {
                continue;
            };
            if callee != "talqor_vec_get" {
                continue;
            }
            let Some(vector) = args.first().and_then(local_operand) else {
                continue;
            };
            if args.get(1).and_then(local_operand) != Some(index) {
                continue;
            }
            if vector_mutated_in_loop(func, loop_info, vector) {
                continue;
            }
            let Some(length) = known_vector_literal_length(func, loop_info, vector) else {
                continue;
            };
            if stop <= length {
                guards.insert(VectorGuard { vector, index });
            }
        }
    }
    guards
}

fn defining_rvalue_in_block<'a>(
    block: &'a crate::mir::MirBlock,
    local: LocalId,
) -> Option<&'a MirRValue> {
    block.stmts.iter().find_map(|stmt| match stmt {
        MirStmt::Assign(dst, rvalue) if *dst == local => Some(rvalue),
        _ => None,
    })
}

fn length_local_source(
    func: &MirFunction,
    len_local: LocalId,
    loop_info: &LoopInfo,
) -> Option<LocalId> {
    for block_id in std::iter::once(loop_info.preheader?)
        .chain(std::iter::once(loop_info.header))
        .chain(loop_info.body.iter().copied())
    {
        for stmt in &func.blocks[block_id as usize].stmts {
            let MirStmt::Assign(dst, rvalue) = stmt;
            if *dst != len_local {
                continue;
            }
            let MirRValue::RuntimeCall { func, args, .. } = rvalue else {
                continue;
            };
            if !matches!(
                func.as_str(),
                "talqor_vec_len" | "talqor_intrinsic_vector_len_known"
            ) {
                continue;
            }
            return args.first().and_then(local_operand);
        }
    }
    None
}

fn known_vector_literal_length(
    func: &MirFunction,
    loop_info: &LoopInfo,
    vector: LocalId,
) -> Option<i64> {
    let source = vector_source_local(func, vector)?;
    let push_count = func
        .blocks
        .iter()
        .filter(|block| !loop_info.body.contains(&block.id))
        .flat_map(|block| &block.stmts)
        .filter(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. })
                    if func == "talqor_vec_push"
                        && matches!(args.first(), Some(MirOperand::Local(local)) if *local == source)
            )
        })
        .count() as i64;
    (push_count > 0).then_some(push_count)
}

fn vector_source_local(func: &MirFunction, vector: LocalId) -> Option<LocalId> {
    let mut current = vector;
    let mut seen = BTreeSet::new();
    loop {
        if !seen.insert(current) {
            return None;
        }
        let mut next = None;
        for block in &func.blocks {
            for stmt in &block.stmts {
                let MirStmt::Assign(dst, rvalue) = stmt;
                if *dst != current {
                    continue;
                }
                match rvalue {
                    MirRValue::Use(MirOperand::Local(local)) => next = Some(*local),
                    MirRValue::RuntimeCall { func, .. } if func == "talqor_vec_with_capacity" => {
                        return Some(current);
                    }
                    _ => {}
                }
            }
        }
        current = next?;
    }
}

fn const_or_assigned_int(
    func: &MirFunction,
    preheader: Option<BlockId>,
    operand: &MirOperand,
) -> Option<i64> {
    match operand {
        MirOperand::ConstInt(value) => Some(*value),
        MirOperand::Local(local) => assigned_const_int(func, preheader, *local),
        MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => None,
    }
}

fn assigned_const_int(
    func: &MirFunction,
    preheader: Option<BlockId>,
    local: LocalId,
) -> Option<i64> {
    preheader
        .and_then(|block| {
            func.blocks[block as usize]
                .stmts
                .iter()
                .find_map(|stmt| match stmt {
                    MirStmt::Assign(dst, MirRValue::Use(MirOperand::ConstInt(value)))
                        if *dst == local =>
                    {
                        Some(*value)
                    }
                    _ => None,
                })
        })
        .or_else(|| {
            func.blocks.iter().find_map(|block| {
                block.stmts.iter().find_map(|stmt| match stmt {
                    MirStmt::Assign(dst, MirRValue::Use(MirOperand::ConstInt(value)))
                        if *dst == local =>
                    {
                        Some(*value)
                    }
                    _ => None,
                })
            })
        })
}

fn rewrite_guarded_vector_gets(
    func: &mut MirFunction,
    loop_info: &LoopInfo,
    guards: &BTreeSet<VectorGuard>,
) -> bool {
    let mut changed = false;
    for block_id in &loop_info.body {
        for stmt in &mut func.blocks[*block_id as usize].stmts {
            let MirStmt::Assign(
                _,
                MirRValue::RuntimeCall {
                    func: callee,
                    args,
                    arg_types,
                    ret_ty,
                },
            ) = stmt
            else {
                continue;
            };
            if callee != "talqor_vec_get" {
                continue;
            }
            let Some(vector) = args.first().and_then(local_operand) else {
                continue;
            };
            let Some(index) = args.get(1).and_then(local_operand) else {
                continue;
            };
            if !guards.contains(&VectorGuard { vector, index }) {
                continue;
            }
            let intrinsic = MirRuntimeIntrinsic::VectorGetUncheckedGuarded;
            *callee = intrinsic.runtime_name().to_string();
            *arg_types = intrinsic.arg_types().to_vec();
            *ret_ty = intrinsic.ret_ty();
            changed = true;
        }
    }
    changed
}

fn hoist_loop_invariant_lengths(func: &mut MirFunction, loop_info: &LoopInfo) -> bool {
    let Some(preheader) = loop_info.preheader else {
        return false;
    };
    let defs = loop_defs(func, loop_info);
    let mut selections = Vec::<(BlockId, usize, MirStmt)>::new();
    for block_id in &loop_info.body {
        if *block_id == preheader {
            continue;
        }
        let block = &func.blocks[*block_id as usize];
        for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
            let MirStmt::Assign(dst, rvalue) = stmt;
            if defs.get(dst).copied().unwrap_or(0) != 1 {
                continue;
            }
            let Some(container) = hoistable_length_call(rvalue) else {
                continue;
            };
            if defs.contains_key(&container)
                || container_mutated_in_loop(func, loop_info, container)
            {
                continue;
            }
            selections.push((*block_id, stmt_idx, stmt.clone()));
        }
    }

    if selections.is_empty() {
        return false;
    }

    selections.sort_by_key(|(block, idx, _)| (*block, *idx));
    for (block_id, stmt_idx, _) in selections.iter().rev() {
        func.blocks[*block_id as usize].stmts.remove(*stmt_idx);
    }
    func.blocks[preheader as usize]
        .stmts
        .extend(selections.into_iter().map(|(_, _, stmt)| stmt));
    true
}

fn hoistable_length_call(rvalue: &MirRValue) -> Option<LocalId> {
    let MirRValue::RuntimeCall { func, args, .. } = rvalue else {
        return None;
    };
    if matches!(
        func.as_str(),
        "talqor_vec_len"
            | "talqor_intrinsic_vector_len_known"
            | "talqor_list_len"
            | "talqor_intrinsic_list_len_known"
    ) {
        args.first().and_then(local_operand)
    } else {
        None
    }
}

fn loop_defs(func: &MirFunction, loop_info: &LoopInfo) -> BTreeMap<LocalId, usize> {
    let mut defs = BTreeMap::new();
    for block_id in &loop_info.body {
        for stmt in &func.blocks[*block_id as usize].stmts {
            let MirStmt::Assign(dst, _) = stmt;
            *defs.entry(*dst).or_insert(0) += 1;
        }
    }
    defs
}

fn vector_mutated_in_loop(func: &MirFunction, loop_info: &LoopInfo, vector: LocalId) -> bool {
    container_mutated_by(
        func,
        loop_info,
        vector,
        &["talqor_vec_push", "talqor_vec_set"],
    )
}

fn container_mutated_in_loop(func: &MirFunction, loop_info: &LoopInfo, container: LocalId) -> bool {
    container_mutated_by(
        func,
        loop_info,
        container,
        &[
            "talqor_vec_push",
            "talqor_vec_set",
            "talqor_list_push",
            "talqor_intrinsic_list_push_reserved",
            "talqor_list_set",
        ],
    )
}

fn container_mutated_by(
    func: &MirFunction,
    loop_info: &LoopInfo,
    container: LocalId,
    mutators: &[&str],
) -> bool {
    loop_info.body.iter().any(|block_id| {
        func.blocks[*block_id as usize].stmts.iter().any(|stmt| {
            let MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. }) = stmt else {
                return false;
            };
            mutators.contains(&func.as_str())
                && matches!(args.first(), Some(MirOperand::Local(local)) if *local == container)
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

    use crate::mir::{MirBlock, MirFuncSig, MirLocal, MirTerminator};

    use super::*;

    fn guarded_vector_loop() -> MirModule {
        MirModule {
            externs: vec![],
            functions: vec![MirFunction {
                name: "vector_loop".to_string(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Void,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "vec".to_string(),
                        ty: TyKind::Vector,
                    },
                    MirLocal {
                        id: 1,
                        name: "i".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 2,
                        name: "len".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 3,
                        name: "cond".to_string(),
                        ty: TyKind::Bool,
                    },
                    MirLocal {
                        id: 4,
                        name: "value".to_string(),
                        ty: TyKind::Float64,
                    },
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
                            MirStmt::Assign(
                                2,
                                MirRValue::RuntimeCall {
                                    func: "talqor_vec_len".to_string(),
                                    args: vec![MirOperand::Local(0)],
                                    arg_types: vec![TyKind::Vector],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                            MirStmt::Assign(
                                3,
                                MirRValue::BinaryOp(
                                    BinaryOp::Lt,
                                    MirOperand::Local(1),
                                    MirOperand::Local(2),
                                    TyKind::Bool,
                                ),
                            ),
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
                            MirStmt::Assign(
                                4,
                                MirRValue::RuntimeCall {
                                    func: "talqor_vec_get".to_string(),
                                    args: vec![MirOperand::Local(0), MirOperand::Local(1)],
                                    arg_types: vec![TyKind::Vector, TyKind::Int64],
                                    ret_ty: TyKind::Float64,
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
                        terminator: Some(MirTerminator::ReturnVoid),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
        }
    }

    #[test]
    fn rewrites_guarded_vector_get_and_hoists_len() {
        let mut module = guarded_vector_loop();
        let pass = BoundsCheckHoistingPass;
        assert!(
            pass.run(&mut module, &mut PassContext::new(OptLevel::O2))
                .changed
        );
        let func = &module.functions[0];
        assert!(func.blocks[0].stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(2, MirRValue::RuntimeCall { func, .. })
                    if func == "talqor_vec_len"
            )
        }));
        assert!(func.blocks[2].stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(4, MirRValue::RuntimeCall { func, .. })
                    if func == "talqor_intrinsic_vector_get_unchecked_guarded"
            )
        }));
    }

    #[test]
    fn leaves_mutated_vector_get_checked() {
        let mut module = guarded_vector_loop();
        module.functions[0].blocks[2].stmts.insert(
            0,
            MirStmt::Assign(
                4,
                MirRValue::RuntimeCall {
                    func: "talqor_vec_push".to_string(),
                    args: vec![MirOperand::Local(0), MirOperand::ConstFloat(1.0)],
                    arg_types: vec![TyKind::Vector, TyKind::Float64],
                    ret_ty: TyKind::Void,
                },
            ),
        );
        let pass = BoundsCheckHoistingPass;
        pass.run(&mut module, &mut PassContext::new(OptLevel::O2));
        assert!(module.functions[0].blocks[2].stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(4, MirRValue::RuntimeCall { func, .. })
                    if func == "talqor_vec_get"
            )
        }));
    }
}
