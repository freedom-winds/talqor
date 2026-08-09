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

#[derive(Debug, Clone, PartialEq)]
struct VectorProof {
    vector: LocalId,
    index: LocalId,
    upper_bound: MirOperand,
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
        let proofs = vector_proofs_for_loop(func, loop_info, &induction, &dom);
        if !proofs.is_empty() {
            changed |= rewrite_proven_vector_gets(func, loop_info, &proofs);
        }
        changed |= hoist_loop_invariant_lengths(func, loop_info);
    }
    changed
}

fn vector_proofs_for_loop(
    func: &MirFunction,
    loop_info: &LoopInfo,
    induction: &[super::analysis::InductionVariableInfo],
    dom: &DominatorTree,
) -> Vec<VectorProof> {
    let mut proofs = Vec::new();
    let header = &func.blocks[loop_info.header as usize];
    let Some(term) = &header.terminator else {
        return proofs;
    };
    let crate::mir::MirTerminator::Branch {
        cond,
        then_block,
        else_block,
    } = term
    else {
        return proofs;
    };
    // The upper-bound comparison must dominate every loop iteration. An
    // arbitrary branch inside the body is not a bounds proof for sibling
    // blocks, so only the canonical loop header is accepted.
    if !loop_info.body.contains(then_block) || loop_info.body.contains(else_block) {
        return proofs;
    }
    let MirOperand::Local(cond_local) = cond else {
        return proofs;
    };
    let Some(MirRValue::BinaryOp(BinaryOp::Lt, left, right, TyKind::Bool)) =
        defining_rvalue_in_block(header, *cond_local)
    else {
        return proofs;
    };
    let Some(index) = local_operand(left) else {
        return proofs;
    };
    let Some(induction) = induction.iter().find(|info| {
        info.loop_header == loop_info.header
            && info.local == index
            && info.update_op == super::analysis::InductionUpdateOp::Add
            && info.step == MirOperand::ConstInt(1)
    }) else {
        return proofs;
    };
    if !induction_starts_nonnegative(func, loop_info, induction.local) {
        return proofs;
    }

    let length_vector = stable_vector_length_source(func, loop_info, right);
    let constant_upper = constant_int_in_preheader(func, loop_info, right);
    for (vector, get_index) in vector_gets_in_loop(func, loop_info) {
        if get_index != index || !vector_stable_in_loop(func, loop_info, vector) {
            continue;
        }
        let upper_is_safe = length_vector
            .is_some_and(|len_vector| vector_aliases(func, len_vector).contains(&vector))
            || constant_upper.is_some_and(|upper| {
                known_vector_literal_length(func, loop_info, vector, dom)
                    .is_some_and(|length| upper <= length)
            });
        if upper_is_safe {
            let proof = VectorProof {
                vector,
                index,
                upper_bound: right.clone(),
            };
            if !proofs.contains(&proof) {
                proofs.push(proof);
            }
        }
    }
    proofs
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

fn stable_vector_length_source(
    func: &MirFunction,
    loop_info: &LoopInfo,
    upper_bound: &MirOperand,
) -> Option<LocalId> {
    let len_local = local_operand(upper_bound)?;
    let definitions = assignments_to(func, len_local);
    let [(block_id, rvalue)] = definitions.as_slice() else {
        return None;
    };
    if *block_id != loop_info.header && Some(*block_id) != loop_info.preheader {
        return None;
    }
    let MirRValue::RuntimeCall {
        func: callee, args, ..
    } = rvalue
    else {
        return None;
    };
    if !matches!(
        callee.as_str(),
        "talqor_vec_len" | "talqor_intrinsic_vector_len_known"
    ) {
        return None;
    }
    args.first().and_then(local_operand)
}

fn known_vector_literal_length(
    func: &MirFunction,
    loop_info: &LoopInfo,
    vector: LocalId,
    dom: &DominatorTree,
) -> Option<i64> {
    let aliases = vector_aliases(func, vector);
    let mut constructors = 0usize;
    let mut pushes = 0i64;

    for block in &func.blocks {
        for stmt in &block.stmts {
            let MirStmt::Assign(dst, rvalue) = stmt;
            if aliases.contains(dst) {
                match rvalue {
                    MirRValue::Use(MirOperand::Local(source)) if aliases.contains(source) => {}
                    MirRValue::RuntimeCall { func, .. }
                        if func == "talqor_vec_with_capacity"
                            && dom.dominates(block.id, loop_info.header) =>
                    {
                        constructors += 1;
                    }
                    _ => return None,
                }
            }

            match rvalue {
                MirRValue::RuntimeCall {
                    func: callee, args, ..
                } if operands_reference_any(args, &aliases) => match callee.as_str() {
                    "talqor_vec_push"
                        if !loop_info.body.contains(&block.id)
                            && dom.dominates(block.id, loop_info.header) =>
                    {
                        pushes += 1;
                    }
                    "talqor_vec_len"
                    | "talqor_vec_get"
                    | "talqor_intrinsic_vector_len_known"
                    | "talqor_intrinsic_vector_get_unchecked_guarded"
                    | "talqor_intrinsic_vector_load_unchecked" => {}
                    _ => return None,
                },
                MirRValue::Call { args, .. } if operands_reference_any(args, &aliases) => {
                    return None;
                }
                MirRValue::ClosureCall { closure, args, .. }
                    if operand_references_any(closure, &aliases)
                        || operands_reference_any(args, &aliases) =>
                {
                    return None;
                }
                _ => {}
            }
        }
    }

    (constructors == 1).then_some(pushes)
}

fn constant_int_in_preheader(
    func: &MirFunction,
    loop_info: &LoopInfo,
    operand: &MirOperand,
) -> Option<i64> {
    match operand {
        MirOperand::ConstInt(value) => Some(*value),
        MirOperand::Local(local) => {
            assigned_const_int_in_block(func, loop_info.preheader?, *local, &mut BTreeSet::new())
        }
        MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => None,
    }
}

fn assigned_const_int_in_block(
    func: &MirFunction,
    block: BlockId,
    local: LocalId,
    seen: &mut BTreeSet<LocalId>,
) -> Option<i64> {
    if !seen.insert(local) {
        return None;
    }
    let definitions = func.blocks[block as usize]
        .stmts
        .iter()
        .filter_map(|stmt| match stmt {
            MirStmt::Assign(dst, rvalue) if *dst == local => Some(rvalue),
            _ => None,
        })
        .collect::<Vec<_>>();
    let [definition] = definitions.as_slice() else {
        return None;
    };
    match definition {
        MirRValue::Use(MirOperand::ConstInt(value)) => Some(*value),
        MirRValue::Use(MirOperand::Local(source)) => {
            assigned_const_int_in_block(func, block, *source, seen)
        }
        _ => None,
    }
}

fn induction_starts_nonnegative(
    func: &MirFunction,
    loop_info: &LoopInfo,
    induction: LocalId,
) -> bool {
    let Some(preheader) = loop_info.preheader else {
        return false;
    };
    assigned_const_int_in_block(func, preheader, induction, &mut BTreeSet::new())
        .is_some_and(|start| start >= 0)
}

fn assignments_to(func: &MirFunction, local: LocalId) -> Vec<(BlockId, &MirRValue)> {
    func.blocks
        .iter()
        .flat_map(|block| {
            block.stmts.iter().filter_map(move |stmt| match stmt {
                MirStmt::Assign(dst, rvalue) if *dst == local => Some((block.id, rvalue)),
                _ => None,
            })
        })
        .collect()
}

fn vector_gets_in_loop(func: &MirFunction, loop_info: &LoopInfo) -> Vec<(LocalId, LocalId)> {
    loop_info
        .body
        .iter()
        .flat_map(|block_id| &func.blocks[*block_id as usize].stmts)
        .filter_map(|stmt| match stmt {
            MirStmt::Assign(
                _,
                MirRValue::RuntimeCall {
                    func: callee, args, ..
                },
            ) if callee == "talqor_vec_get" => {
                Some((local_operand(args.first()?)?, local_operand(args.get(1)?)?))
            }
            _ => None,
        })
        .collect()
}

fn vector_aliases(func: &MirFunction, vector: LocalId) -> BTreeSet<LocalId> {
    let mut aliases = BTreeSet::from([vector]);
    loop {
        let mut changed = false;
        for block in &func.blocks {
            for stmt in &block.stmts {
                let MirStmt::Assign(dst, MirRValue::Use(MirOperand::Local(source))) = stmt else {
                    continue;
                };
                if !matches!(
                    func.locals.get(*dst as usize).map(|local| local.ty),
                    Some(TyKind::Vector)
                ) || !matches!(
                    func.locals.get(*source as usize).map(|local| local.ty),
                    Some(TyKind::Vector)
                ) {
                    continue;
                }
                if aliases.contains(dst) || aliases.contains(source) {
                    changed |= aliases.insert(*dst);
                    changed |= aliases.insert(*source);
                }
            }
        }
        if !changed {
            return aliases;
        }
    }
}

fn vector_stable_in_loop(func: &MirFunction, loop_info: &LoopInfo, vector: LocalId) -> bool {
    let aliases = vector_aliases(func, vector);
    for block_id in &loop_info.body {
        for stmt in &func.blocks[*block_id as usize].stmts {
            let MirStmt::Assign(dst, rvalue) = stmt;
            if aliases.contains(dst) {
                return false;
            }
            match rvalue {
                MirRValue::RuntimeCall {
                    func: callee, args, ..
                } if operands_reference_any(args, &aliases) => {
                    if !matches!(
                        callee.as_str(),
                        "talqor_vec_len"
                            | "talqor_vec_get"
                            | "talqor_intrinsic_vector_len_known"
                            | "talqor_intrinsic_vector_get_unchecked_guarded"
                            | "talqor_intrinsic_vector_load_unchecked"
                    ) {
                        return false;
                    }
                }
                MirRValue::Call { args, .. } if operands_reference_any(args, &aliases) => {
                    return false;
                }
                MirRValue::ClosureCall { closure, args, .. }
                    if operand_references_any(closure, &aliases)
                        || operands_reference_any(args, &aliases) =>
                {
                    return false;
                }
                _ => {}
            }
        }
    }
    true
}

fn operand_references_any(operand: &MirOperand, locals: &BTreeSet<LocalId>) -> bool {
    matches!(operand, MirOperand::Local(local) if locals.contains(local))
}

fn operands_reference_any(operands: &[MirOperand], locals: &BTreeSet<LocalId>) -> bool {
    operands
        .iter()
        .any(|operand| operand_references_any(operand, locals))
}

fn rewrite_proven_vector_gets(
    func: &mut MirFunction,
    loop_info: &LoopInfo,
    proofs: &[VectorProof],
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
            if !proofs
                .iter()
                .any(|proof| proof.vector == vector && proof.index == index)
            {
                continue;
            }
            let intrinsic = MirRuntimeIntrinsic::VectorLoadUnchecked;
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
    fn rewrites_proven_vector_get_to_raw_load_and_hoists_len() {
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
                    if func == MirRuntimeIntrinsic::VectorLoadUnchecked.runtime_name()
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

    #[test]
    fn rejects_negative_induction_start() {
        let mut module = guarded_vector_loop();
        module.functions[0].blocks[0].stmts[0] =
            MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(-1)));

        BoundsCheckHoistingPass.run(&mut module, &mut PassContext::new(OptLevel::O2));

        assert!(module.functions[0].blocks[2].stmts.iter().any(|stmt| {
            matches!(stmt, MirStmt::Assign(4, MirRValue::RuntimeCall { func, .. }) if func == "talqor_vec_get")
        }));
    }

    #[test]
    fn rejects_non_unit_stride() {
        let mut module = guarded_vector_loop();
        module.functions[0].blocks[2].stmts[1] = MirStmt::Assign(
            1,
            MirRValue::BinaryOp(
                BinaryOp::Add,
                MirOperand::Local(1),
                MirOperand::ConstInt(2),
                TyKind::Int64,
            ),
        );

        BoundsCheckHoistingPass.run(&mut module, &mut PassContext::new(OptLevel::O2));

        assert!(module.functions[0].blocks[2].stmts.iter().any(|stmt| {
            matches!(stmt, MirStmt::Assign(4, MirRValue::RuntimeCall { func, .. }) if func == "talqor_vec_get")
        }));
    }

    #[test]
    fn rejects_unknown_alias_invalidating_call() {
        let mut module = guarded_vector_loop();
        module.functions[0].blocks[2].stmts.insert(
            0,
            MirStmt::Assign(
                4,
                MirRValue::RuntimeCall {
                    func: "foreign_may_reallocate_vector".to_string(),
                    args: vec![MirOperand::Local(0)],
                    arg_types: vec![TyKind::Vector],
                    ret_ty: TyKind::Void,
                },
            ),
        );

        BoundsCheckHoistingPass.run(&mut module, &mut PassContext::new(OptLevel::O2));

        assert!(module.functions[0].blocks[2].stmts.iter().any(|stmt| {
            matches!(stmt, MirStmt::Assign(4, MirRValue::RuntimeCall { func, .. }) if func == "talqor_vec_get")
        }));
    }

    #[test]
    fn proves_constant_upper_against_vector_literal_length() {
        let mut module = guarded_vector_loop();
        let func = &mut module.functions[0];
        func.blocks[0].stmts.splice(
            0..0,
            [
                MirStmt::Assign(
                    0,
                    MirRValue::RuntimeCall {
                        func: "talqor_vec_with_capacity".to_string(),
                        args: vec![MirOperand::ConstInt(2)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Vector,
                    },
                ),
                MirStmt::Assign(
                    4,
                    MirRValue::RuntimeCall {
                        func: "talqor_vec_push".to_string(),
                        args: vec![MirOperand::Local(0), MirOperand::ConstFloat(1.0)],
                        arg_types: vec![TyKind::Vector, TyKind::Float64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    4,
                    MirRValue::RuntimeCall {
                        func: "talqor_vec_push".to_string(),
                        args: vec![MirOperand::Local(0), MirOperand::ConstFloat(2.0)],
                        arg_types: vec![TyKind::Vector, TyKind::Float64],
                        ret_ty: TyKind::Void,
                    },
                ),
            ],
        );
        func.blocks[1].stmts.remove(0);
        func.blocks[1].stmts[0] = MirStmt::Assign(
            3,
            MirRValue::BinaryOp(
                BinaryOp::Lt,
                MirOperand::Local(1),
                MirOperand::ConstInt(2),
                TyKind::Bool,
            ),
        );

        assert!(
            BoundsCheckHoistingPass
                .run(&mut module, &mut PassContext::new(OptLevel::O2))
                .changed
        );
        assert!(module.functions[0].blocks[2].stmts.iter().any(|stmt| {
            matches!(stmt, MirStmt::Assign(4, MirRValue::RuntimeCall { func, .. }) if func == MirRuntimeIntrinsic::VectorLoadUnchecked.runtime_name())
        }));
    }
}
