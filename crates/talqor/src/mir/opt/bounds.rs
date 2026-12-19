use std::collections::{BTreeMap, BTreeSet};

use crate::ast::BinaryOp;
use crate::hir::TyKind;
use crate::mir::{BlockId, LocalId, MirFunction, MirModule, MirOperand, MirRValue, MirStmt};

use super::analysis::{
    analyze_induction_variables, ControlFlowInfo, DominatorTree, InductionUpdateOp, LoopInfo,
};
use super::analysis_manager::{AnalysisKind, PreservedAnalyses};
use super::effect::{classify_runtime_call, RuntimeEffect};
use super::escape_v2::analyze_escape_v2;
use super::intrinsic::MirRuntimeIntrinsic;
use super::pass::{MirPass, OptLevel, PassContext, PassResult};
use super::shape::{apply_shape_statement, initial_shape_analysis, operand_has_shape};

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
        for function_index in 0..module.functions.len() {
            let (cfg, dominators, loops) = {
                let analysis_manager = ctx.analysis_manager_mut();
                (
                    analysis_manager.cfg(module, function_index),
                    analysis_manager.dominators(module, function_index),
                    analysis_manager.loops(module, function_index),
                )
            };
            changed |= optimize_function_bounds(
                &mut module.functions[function_index],
                &cfg,
                &dominators,
                &loops,
            );
        }

        if changed {
            let preserved = PreservedAnalyses::all().without(AnalysisKind::Liveness);
            ctx.analysis_manager_mut().invalidate(module, preserved);
            PassResult::changed_with_preserved(preserved)
        } else {
            PassResult::unchanged()
        }
    }
}

fn optimize_function_bounds(
    func: &mut MirFunction,
    cfg: &ControlFlowInfo,
    dom: &DominatorTree,
    loops: &[LoopInfo],
) -> bool {
    if loops.is_empty() {
        return false;
    }

    let induction = analyze_induction_variables(func, loops);
    let mut changed = false;
    for loop_info in loops {
        let proven_sites = vector_proofs_for_loop(func, cfg, loop_info, &induction, dom);
        if !proven_sites.is_empty() {
            changed |= rewrite_proven_vector_gets(func, loop_info, &proven_sites);
        }
    }
    for loop_info in loops {
        changed |= hoist_loop_invariant_lengths(func, dom, loop_info);
    }
    changed
}

fn vector_proofs_for_loop(
    func: &MirFunction,
    cfg: &ControlFlowInfo,
    loop_info: &LoopInfo,
    induction: &[super::analysis::InductionVariableInfo],
    dom: &DominatorTree,
) -> BTreeSet<(BlockId, usize)> {
    let mut proven_sites = BTreeSet::new();
    let header = &func.blocks[loop_info.header as usize];
    let Some(term) = &header.terminator else {
        return proven_sites;
    };
    let crate::mir::MirTerminator::Branch {
        cond,
        then_block,
        else_block,
    } = term
    else {
        return proven_sites;
    };
    // The upper-bound comparison must dominate every loop iteration. An
    // arbitrary branch inside the body is not a bounds proof for sibling
    // blocks, so only the canonical loop header is accepted.
    if !loop_info.body.contains(then_block) || loop_info.body.contains(else_block) {
        return proven_sites;
    }
    let MirOperand::Local(cond_local) = cond else {
        return proven_sites;
    };
    let Some((cond_stmt_idx, MirRValue::BinaryOp(BinaryOp::Lt, left, right, TyKind::Bool))) =
        last_defining_rvalue_in_block(header, *cond_local)
    else {
        return proven_sites;
    };
    let Some(index) = local_operand(left) else {
        return proven_sites;
    };
    if local_ty(func, index) != Some(TyKind::Int64)
        || operand_ty(func, right) != Some(TyKind::Int64)
    {
        return proven_sites;
    }
    if header
        .stmts
        .iter()
        .any(|stmt| matches!(stmt, MirStmt::Assign(dst, _) if *dst == index))
    {
        return proven_sites;
    }
    if let Some(right_local) = local_operand(right) {
        if header.stmts[cond_stmt_idx..]
            .iter()
            .any(|stmt| matches!(stmt, MirStmt::Assign(dst, _) if *dst == right_local))
        {
            return proven_sites;
        }
    }

    let Some(induction) = induction.iter().find(|info| {
        info.loop_header == loop_info.header
            && info.local == index
            && info.update_op == InductionUpdateOp::Add
            && info.step == MirOperand::ConstInt(1)
    }) else {
        return proven_sites;
    };
    if induction.update_block == loop_info.header
        || !induction_starts_nonnegative(func, loop_info, induction.local)
    {
        return proven_sites;
    }

    let after_update_blocks =
        blocks_reachable_after_update(cfg, loop_info, induction.update_block);
    if after_update_blocks.contains(&induction.update_block) {
        return proven_sites;
    }

    let escape = analyze_escape_v2(func);
    let has_non_readonly_call = loop_contains_non_readonly_call(func, loop_info);
    let has_vector_length_mutator = loop_contains_potential_vector_length_mutator(func, loop_info);
    let length_source = stable_vector_length_source(func, loop_info, right, cond_stmt_idx);
    let constant_upper = constant_int_in_preheader(func, loop_info, right);

    for (get_block, get_stmt_idx, vector, get_index) in vector_gets_in_loop(func, loop_info) {
        if get_index != index || local_ty(func, vector) != Some(TyKind::Vector) {
            continue;
        }
        if get_block == loop_info.header || !dom.dominates(*then_block, get_block) {
            continue;
        }
        if get_block == induction.update_block {
            if get_stmt_idx >= induction.update_stmt_idx {
                continue;
            }
        } else if after_update_blocks.contains(&get_block) {
            continue;
        }
        if !vector_stable_in_loop(func, loop_info, vector) {
            continue;
        }

        let aliases = vector_aliases(func, vector);
        let all_non_escaping =
            escape.is_non_escaping(vector) && aliases.iter().all(|a| escape.is_non_escaping(*a));
        let proven_fresh_local = is_proven_fresh_local_container(func, &aliases);
        if !all_non_escaping && has_non_readonly_call {
            continue;
        }
        if !proven_fresh_local && has_vector_length_mutator {
            continue;
        }

        let upper_is_safe = length_source.is_some_and(|(len_vector, len_block, len_stmt_idx)| {
            vectors_must_alias(func, len_vector, vector, loop_info, dom)
                && (Some(len_block) != loop_info.preheader
                    || preheader_tail_preserves_vector_length(
                        func,
                        len_block,
                        len_stmt_idx,
                        len_vector,
                        &aliases,
                        all_non_escaping,
                        proven_fresh_local,
                    ))
        }) || constant_upper.is_some_and(|upper| {
            known_vector_literal_length(func, cfg, loop_info, vector, dom)
                .is_some_and(|length| upper <= length)
        });
        if upper_is_safe {
            proven_sites.insert((get_block, get_stmt_idx));
        }
    }
    proven_sites
}

fn last_defining_rvalue_in_block(
    block: &crate::mir::MirBlock,
    local: LocalId,
) -> Option<(usize, &MirRValue)> {
    block
        .stmts
        .iter()
        .enumerate()
        .rev()
        .find_map(|(stmt_idx, stmt)| match stmt {
            MirStmt::Assign(dst, rvalue) if *dst == local => Some((stmt_idx, rvalue)),
            _ => None,
        })
}

fn blocks_reachable_after_update(
    cfg: &ControlFlowInfo,
    loop_info: &LoopInfo,
    update_block: BlockId,
) -> BTreeSet<BlockId> {
    let mut visited = BTreeSet::new();
    let mut worklist = Vec::new();
    for &succ in cfg.successors(update_block) {
        if succ != loop_info.header && loop_info.body.contains(&succ) && visited.insert(succ) {
            worklist.push(succ);
        }
    }
    while let Some(block) = worklist.pop() {
        for &succ in cfg.successors(block) {
            if succ != loop_info.header && loop_info.body.contains(&succ) && visited.insert(succ) {
                worklist.push(succ);
            }
        }
    }
    visited
}

fn loop_contains_non_readonly_call(func: &MirFunction, loop_info: &LoopInfo) -> bool {
    loop_info.body.iter().any(|block_id| {
        func.blocks[*block_id as usize]
            .stmts
            .iter()
            .any(|stmt| match stmt {
                MirStmt::Assign(_, MirRValue::Call { .. } | MirRValue::ClosureCall { .. } | MirRValue::VirtualCall { .. }) => true,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func: callee, .. }) => !matches!(
                    classify_runtime_call(callee),
                    RuntimeEffect::Pure | RuntimeEffect::ReadOnly
                ),
                MirStmt::Assign(_, _) => false,
            })
    })
}

fn loop_contains_potential_vector_length_mutator(func: &MirFunction, loop_info: &LoopInfo) -> bool {
    loop_info.body.iter().any(|block_id| {
        func.blocks[*block_id as usize]
            .stmts
            .iter()
            .any(|stmt| match stmt {
                MirStmt::Assign(_, MirRValue::Call { .. } | MirRValue::ClosureCall { .. } | MirRValue::VirtualCall { .. }) => true,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func: callee, .. }) => {
                    !is_non_vector_reallocating_runtime_call(callee)
                }
                MirStmt::Assign(_, _) => false,
            })
    })
}

fn is_non_vector_reallocating_runtime_call(callee: &str) -> bool {
    matches!(
        classify_runtime_call(callee),
        RuntimeEffect::Pure | RuntimeEffect::ReadOnly | RuntimeEffect::AllocOnly
    ) || matches!(
        callee,
        "talqor_vec_set"
            | "talqor_append"
            | "talqor_list_push"
            | "talqor_list_push_f64"
            | "talqor_list_set"
            | "talqor_list_set_f64"
            | "talqor_typed_list_push_i64"
            | "talqor_typed_list_push_f64"
            | "talqor_typed_list_push_ptr"
            | "talqor_list_clone_to_typed"
            | "talqor_list_cast_from_tagged"
            | "talqor_intrinsic_typed_list_store_i64"
            | "talqor_intrinsic_typed_list_store_f64"
            | "talqor_intrinsic_typed_list_store_ptr"
            | "talqor_intrinsic_mem_store_i64"
            | "talqor_intrinsic_mem_store_f64"
            | "talqor_intrinsic_obj_store_ptr"
            | "talqor_intrinsic_list_push_reserved"
            | "talqor_intrinsic_buffer_i64_push_unchecked"
            | "talqor_intrinsic_buffer_f64_push_unchecked"
            | "talqor_intrinsic_buffer_bool_push_unchecked"
            | "talqor_intrinsic_buffer_i64_clear"
            | "talqor_arc_retain"
    )
}

fn stable_vector_length_source(
    func: &MirFunction,
    loop_info: &LoopInfo,
    upper_bound: &MirOperand,
    cond_stmt_idx: usize,
) -> Option<(LocalId, BlockId, usize)> {
    let len_local = local_operand(upper_bound)?;
    let definitions = assignments_to_with_idx(func, len_local);
    let [(block_id, def_stmt_idx, rvalue)] = definitions.as_slice() else {
        return None;
    };
    let valid_location = (*block_id == loop_info.header && *def_stmt_idx < cond_stmt_idx)
        || Some(*block_id) == loop_info.preheader;
    if !valid_location {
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
    let len_vector = args.first().and_then(local_operand)?;
    Some((len_vector, *block_id, *def_stmt_idx))
}

fn preheader_tail_preserves_vector_length(
    func: &MirFunction,
    preheader: BlockId,
    len_stmt_idx: usize,
    len_vector: LocalId,
    vector_aliases_set: &BTreeSet<LocalId>,
    all_non_escaping: bool,
    proven_fresh_local: bool,
) -> bool {
    let mut combined = vector_aliases(func, len_vector);
    combined.extend(vector_aliases_set.iter().copied());

    for stmt in &func.blocks[preheader as usize].stmts[len_stmt_idx + 1..] {
        let MirStmt::Assign(dst, rvalue) = stmt;
        if combined.contains(dst) {
            return false;
        }
        if rvalue_references_any(rvalue, &combined) {
            let MirRValue::RuntimeCall { func: callee, .. } = rvalue else {
                return false;
            };
            if !matches!(
                callee.as_str(),
                "talqor_vec_len"
                    | "talqor_vec_get"
                    | "talqor_intrinsic_vector_len_known"
                    | "talqor_intrinsic_vector_get_unchecked_guarded"
                    | "talqor_intrinsic_vector_load_unchecked"
                    | "talqor_vec_set"
                    | "talqor_vec_sum"
                    | "talqor_vec_mean"
                    | "talqor_vec_dot"
                    | "talqor_vec_std"
                    | "talqor_arc_retain"
            ) {
                return false;
            }
        } else {
            match rvalue {
                MirRValue::Call { .. } | MirRValue::ClosureCall { .. } | MirRValue::VirtualCall { .. }
                    if !all_non_escaping || !proven_fresh_local =>
                {
                    return false;
                }
                MirRValue::RuntimeCall { func: callee, .. } => {
                    if !all_non_escaping
                        && !matches!(
                            classify_runtime_call(callee),
                            RuntimeEffect::Pure | RuntimeEffect::ReadOnly
                        )
                    {
                        return false;
                    }
                    if !proven_fresh_local && !is_non_vector_reallocating_runtime_call(callee) {
                        return false;
                    }
                }
                _ => {}
            }
        }
    }
    true
}

fn known_vector_literal_length(
    func: &MirFunction,
    cfg: &ControlFlowInfo,
    loop_info: &LoopInfo,
    vector: LocalId,
    dom: &DominatorTree,
) -> Option<i64> {
    let aliases = vector_aliases(func, vector);
    if aliases
        .iter()
        .any(|alias| (*alias as usize) < func.sig.params.len())
    {
        return None;
    }

    let mut unique_defs = BTreeMap::<LocalId, (BlockId, usize, &MirRValue)>::new();
    for alias in &aliases {
        let defs = assignments_to_with_idx(func, *alias);
        let [(def_block, def_idx, rvalue)] = defs.as_slice() else {
            return None;
        };
        if loop_info.body.contains(def_block) || !dom.dominates(*def_block, loop_info.header) {
            return None;
        }
        unique_defs.insert(*alias, (*def_block, *def_idx, *rvalue));
    }

    let mut constructors = Vec::new();
    for (&alias, &(def_block, def_idx, rvalue)) in &unique_defs {
        match rvalue {
            MirRValue::RuntimeCall { func: callee, .. }
                if callee == "talqor_vec_with_capacity" =>
            {
                constructors.push((alias, def_block, def_idx));
            }
            MirRValue::Use(MirOperand::Local(source)) if aliases.contains(source) => {
                let &(src_block, src_idx, _) = unique_defs.get(source)?;
                if !stmt_strictly_dominates(dom, (src_block, src_idx), (def_block, def_idx)) {
                    return None;
                }
            }
            _ => return None,
        }
    }
    let [(_, ctor_block, ctor_idx)] = constructors.as_slice() else {
        return None;
    };

    let mut pushes = 0i64;
    for block in &func.blocks {
        for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
            let MirStmt::Assign(dst, rvalue) = stmt;
            if aliases.contains(dst) {
                continue;
            }
            if !rvalue_references_any(rvalue, &aliases) {
                continue;
            }
            let MirRValue::RuntimeCall {
                func: callee, args, ..
            } = rvalue
            else {
                return None;
            };
            match callee.as_str() {
                "talqor_vec_push" => {
                    if loop_info.body.contains(&block.id)
                        || !dom.dominates(block.id, loop_info.header)
                    {
                        return None;
                    }
                    let recv = args.first().and_then(local_operand)?;
                    if !aliases.contains(&recv)
                        || operands_reference_any(args.get(1..).unwrap_or(&[]), &aliases)
                    {
                        return None;
                    }
                    let &(recv_block, recv_idx, _) = unique_defs.get(&recv)?;
                    if !stmt_strictly_dominates(dom, (recv_block, recv_idx), (block.id, stmt_idx))
                        || !stmt_strictly_dominates(
                            dom,
                            (*ctor_block, *ctor_idx),
                            (block.id, stmt_idx),
                        )
                    {
                        return None;
                    }
                    if can_reach_block_before_header(cfg, block.id, *ctor_block, loop_info.header)
                    {
                        return None;
                    }
                    pushes = pushes.checked_add(1)?;
                }
                "talqor_vec_len"
                | "talqor_vec_get"
                | "talqor_intrinsic_vector_len_known"
                | "talqor_intrinsic_vector_get_unchecked_guarded"
                | "talqor_intrinsic_vector_load_unchecked" => {}
                _ => return None,
            }
        }
    }

    Some(pushes)
}

fn can_reach_block_before_header(
    cfg: &ControlFlowInfo,
    from: BlockId,
    target: BlockId,
    header: BlockId,
) -> bool {
    let mut visited = BTreeSet::new();
    let mut worklist = Vec::new();
    for &succ in cfg.successors(from) {
        if succ == header {
            continue;
        }
        if succ == target {
            return true;
        }
        if visited.insert(succ) {
            worklist.push(succ);
        }
    }
    while let Some(block) = worklist.pop() {
        for &succ in cfg.successors(block) {
            if succ == header {
                continue;
            }
            if succ == target {
                return true;
            }
            if visited.insert(succ) {
                worklist.push(succ);
            }
        }
    }
    false
}

fn stmt_strictly_dominates(
    dom: &DominatorTree,
    def_site: (BlockId, usize),
    use_site: (BlockId, usize),
) -> bool {
    if def_site.0 == use_site.0 {
        def_site.1 < use_site.1
    } else {
        dom.dominates(def_site.0, use_site.0)
    }
}

fn constant_int_in_preheader(
    func: &MirFunction,
    loop_info: &LoopInfo,
    operand: &MirOperand,
) -> Option<i64> {
    match operand {
        MirOperand::ConstInt(value) => Some(*value),
        MirOperand::Local(local) => {
            let preheader = loop_info.preheader?;
            let mut seen = BTreeSet::new();
            let value = assigned_const_int_in_block(func, preheader, *local, None, &mut seen)?;
            if seen
                .iter()
                .any(|candidate| local_assigned_in_blocks(func, *candidate, &loop_info.body))
            {
                return None;
            }
            Some(value)
        }
        MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => None,
    }
}

fn local_assigned_in_blocks(
    func: &MirFunction,
    local: LocalId,
    blocks: &BTreeSet<BlockId>,
) -> bool {
    blocks.iter().any(|block_id| {
        func.blocks[*block_id as usize]
            .stmts
            .iter()
            .any(|stmt| matches!(stmt, MirStmt::Assign(dst, _) if *dst == local))
    })
}

fn assigned_const_int_in_block(
    func: &MirFunction,
    block: BlockId,
    local: LocalId,
    before_stmt_idx: Option<usize>,
    seen: &mut BTreeSet<LocalId>,
) -> Option<i64> {
    if !seen.insert(local) {
        return None;
    }
    let definitions = func.blocks[block as usize]
        .stmts
        .iter()
        .enumerate()
        .filter_map(|(stmt_idx, stmt)| match stmt {
            MirStmt::Assign(dst, rvalue) if *dst == local => Some((stmt_idx, rvalue)),
            _ => None,
        })
        .collect::<Vec<_>>();
    let [(def_idx, definition)] = definitions.as_slice() else {
        return None;
    };
    if before_stmt_idx.is_some_and(|limit| *def_idx >= limit) {
        return None;
    }
    match definition {
        MirRValue::Use(MirOperand::ConstInt(value)) => Some(*value),
        MirRValue::Use(MirOperand::Local(source)) => {
            assigned_const_int_in_block(func, block, *source, Some(*def_idx), seen)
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
    assigned_const_int_in_block(func, preheader, induction, None, &mut BTreeSet::new())
        .is_some_and(|start| start >= 0)
}

fn assignments_to_with_idx(func: &MirFunction, local: LocalId) -> Vec<(BlockId, usize, &MirRValue)> {
    func.blocks
        .iter()
        .flat_map(|block| {
            block
                .stmts
                .iter()
                .enumerate()
                .filter_map(move |(stmt_idx, stmt)| match stmt {
                    MirStmt::Assign(dst, rvalue) if *dst == local => {
                        Some((block.id, stmt_idx, rvalue))
                    }
                    _ => None,
                })
        })
        .collect()
}

fn vector_gets_in_loop(
    func: &MirFunction,
    loop_info: &LoopInfo,
) -> Vec<(BlockId, usize, LocalId, LocalId)> {
    loop_info
        .body
        .iter()
        .flat_map(|block_id| {
            func.blocks[*block_id as usize]
                .stmts
                .iter()
                .enumerate()
                .filter_map(move |(stmt_idx, stmt)| match stmt {
                    MirStmt::Assign(
                        _,
                        MirRValue::RuntimeCall {
                            func: callee, args, ..
                        },
                    ) if callee == "talqor_vec_get" => Some((
                        *block_id,
                        stmt_idx,
                        local_operand(args.first()?)?,
                        local_operand(args.get(1)?)?,
                    )),
                    _ => None,
                })
        })
        .collect()
}

fn vectors_must_alias(
    func: &MirFunction,
    left: LocalId,
    right: LocalId,
    loop_info: &LoopInfo,
    dom: &DominatorTree,
) -> bool {
    if left == right {
        return true;
    }
    must_alias_root(func, left, loop_info, dom) == must_alias_root(func, right, loop_info, dom)
}

fn must_alias_root(
    func: &MirFunction,
    start: LocalId,
    loop_info: &LoopInfo,
    dom: &DominatorTree,
) -> LocalId {
    let mut current = start;
    let mut seen = BTreeSet::new();
    while seen.insert(current) {
        if (current as usize) < func.sig.params.len() {
            break;
        }
        let defs = assignments_to_with_idx(func, current);
        let [(copy_block, copy_idx, MirRValue::Use(MirOperand::Local(source)))] = defs.as_slice()
        else {
            break;
        };
        if loop_info.body.contains(copy_block) || !dom.dominates(*copy_block, loop_info.header) {
            break;
        }
        let source_defs = assignments_to_with_idx(func, *source);
        let source_is_stable = (source_defs.is_empty() && (*source as usize) < func.sig.params.len())
            || matches!(
                source_defs.as_slice(),
                [(src_block, src_idx, _)]
                    if (*source as usize) >= func.sig.params.len()
                        && !loop_info.body.contains(src_block)
                        && stmt_strictly_dominates(dom, (*src_block, *src_idx), (*copy_block, *copy_idx))
            );
        if !source_is_stable {
            break;
        }
        current = *source;
    }
    current
}

fn vector_aliases(func: &MirFunction, vector: LocalId) -> BTreeSet<LocalId> {
    container_aliases(func, vector)
}

fn container_aliases(func: &MirFunction, container: LocalId) -> BTreeSet<LocalId> {
    let mut aliases = BTreeSet::from([container]);
    loop {
        let mut changed = false;
        for block in &func.blocks {
            for stmt in &block.stmts {
                let MirStmt::Assign(dst, MirRValue::Use(MirOperand::Local(source))) = stmt else {
                    continue;
                };
                if !is_list_or_vector_or_untyped_local(func, *dst)
                    || !is_list_or_vector_or_untyped_local(func, *source)
                {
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

fn is_list_or_vector_or_untyped_local(func: &MirFunction, local: LocalId) -> bool {
    matches!(
        func.locals.get(local as usize).map(|info| &info.ty),
        Some(TyKind::List(_) | TyKind::Vector | TyKind::Int64 | TyKind::Any)
    )
}

fn is_proven_fresh_local_container(func: &MirFunction, aliases: &BTreeSet<LocalId>) -> bool {
    if aliases
        .iter()
        .any(|alias| (*alias as usize) < func.sig.params.len())
    {
        return false;
    }
    let mut saw_constructor = false;
    for alias in aliases {
        let defs = assignments_to_with_idx(func, *alias);
        if defs.is_empty() {
            return false;
        }
        for (_, _, rvalue) in defs {
            match rvalue {
                MirRValue::Use(MirOperand::Local(source)) if aliases.contains(source) => {}
                MirRValue::RuntimeCall { func: callee, .. }
                    if is_fresh_container_constructor(callee) =>
                {
                    saw_constructor = true;
                }
                _ => return false,
            }
        }
    }
    saw_constructor
}

fn is_fresh_container_constructor(callee: &str) -> bool {
    matches!(
        callee,
        "talqor_list_new"
            | "talqor_list_with_capacity"
            | "talqor_list_slice"
            | "talqor_typed_list_with_capacity"
            | "talqor_typed_list_fill_i64"
            | "talqor_typed_list_fill_f64"
            | "talqor_list_fill_dynamic"
            | "talqor_list_clone_to_dynamic"
            | "talqor_list_clone_to_typed"
            | "talqor_list_cast_from_tagged"
            | "talqor_vec_new"
            | "talqor_vec_with_capacity"
            | "talqor_vec_from_list"
            | "talqor_vec_add"
            | "talqor_vec_sub"
            | "talqor_vec_scale"
            | "talqor_intrinsic_buffer_i64_new"
            | "talqor_intrinsic_buffer_f64_new"
            | "talqor_intrinsic_buffer_bool_new"
    )
}

fn vector_stable_in_loop(func: &MirFunction, loop_info: &LoopInfo, vector: LocalId) -> bool {
    let aliases = vector_aliases(func, vector);
    for block_id in &loop_info.body {
        for stmt in &func.blocks[*block_id as usize].stmts {
            let MirStmt::Assign(dst, rvalue) = stmt;
            if aliases.contains(dst) {
                return false;
            }
            if !rvalue_references_any(rvalue, &aliases) {
                continue;
            }
            match rvalue {
                MirRValue::RuntimeCall { func: callee, .. }
                    if matches!(
                        callee.as_str(),
                        "talqor_vec_len"
                            | "talqor_vec_get"
                            | "talqor_intrinsic_vector_len_known"
                            | "talqor_intrinsic_vector_get_unchecked_guarded"
                            | "talqor_intrinsic_vector_load_unchecked"
                    ) => {}
                _ => return false,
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

fn rvalue_references_any(rvalue: &MirRValue, locals: &BTreeSet<LocalId>) -> bool {
    match rvalue {
        MirRValue::Use(op)
        | MirRValue::PrintInt(op)
        | MirRValue::PrintFloat(op)
        | MirRValue::PrintBool(op)
        | MirRValue::PrintStr(op)
        | MirRValue::StrFromInt(op)
        | MirRValue::StrFromFloat(op)
        | MirRValue::UnaryOp(_, op, _) => operand_references_any(op, locals),
        MirRValue::StringBuilderAppendLiteral { builder, .. } => {
            operand_references_any(builder, locals)
        }
        MirRValue::BinaryOp(_, left, right, _)
        | MirRValue::StrConcat(left, right)
        | MirRValue::PowInt(left, right)
        | MirRValue::PowFloat(left, right) => {
            operand_references_any(left, locals) || operand_references_any(right, locals)
        }
        MirRValue::Call { args, .. } | MirRValue::RuntimeCall { args, .. } => {
            operands_reference_any(args, locals)
        }
        MirRValue::ClosureCall { closure, args, .. } => {
            operand_references_any(closure, locals) || operands_reference_any(args, locals)
        }
        MirRValue::VirtualCall { receiver, args, .. } => {
            operand_references_any(receiver, locals) || operands_reference_any(args, locals)
        }
        MirRValue::FuncAddr(_) | MirRValue::StringLit(_) | MirRValue::ImmortalStringLit(_) => false,
    }
}

fn rewrite_proven_vector_gets(
    func: &mut MirFunction,
    loop_info: &LoopInfo,
    proven_sites: &BTreeSet<(BlockId, usize)>,
) -> bool {
    let mut changed = false;
    for block_id in &loop_info.body {
        let mut shapes = initial_shape_analysis(func);
        for (stmt_idx, stmt) in func.blocks[*block_id as usize].stmts.iter_mut().enumerate() {
            if proven_sites.contains(&(*block_id, stmt_idx)) {
                if let MirStmt::Assign(
                    _,
                    MirRValue::RuntimeCall {
                        func: callee,
                        args,
                        arg_types,
                        ret_ty,
                    },
                ) = stmt
                {
                    if callee == "talqor_vec_get"
                        && args.len() == 2
                        && operand_has_shape(&shapes, &args[0], TyKind::Vector)
                    {
                        let intrinsic = MirRuntimeIntrinsic::VectorLoadUnchecked;
                        *callee = intrinsic.runtime_name().to_string();
                        *arg_types = intrinsic.arg_types();
                        *ret_ty = intrinsic.ret_ty();
                        changed = true;
                    }
                }
            }
            apply_shape_statement(&mut shapes, stmt);
        }
    }
    changed
}

fn hoist_loop_invariant_lengths(
    func: &mut MirFunction,
    dom: &DominatorTree,
    loop_info: &LoopInfo,
) -> bool {
    let Some(preheader) = loop_info.preheader else {
        return false;
    };
    let defs = loop_defs(func, loop_info);
    let escape = analyze_escape_v2(func);
    let has_impure_or_mutating_call =
        loop_contains_impure_or_container_mutating_call(func, loop_info);
    let mut selections = Vec::<(BlockId, usize, MirStmt)>::new();

    for block_id in &loop_info.body {
        if *block_id == preheader {
            continue;
        }
        let block = &func.blocks[*block_id as usize];
        for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
            let MirStmt::Assign(dst, rvalue) = stmt;
            if (*dst as usize) < func.sig.params.len()
                || defs.get(dst).copied().unwrap_or(0) != 1
                || assignments_to_with_idx(func, *dst).len() != 1
                || !def_strictly_dominates_all_uses(func, dom, *dst, (*block_id, stmt_idx))
            {
                continue;
            }
            let Some(container) = hoistable_length_call(rvalue) else {
                continue;
            };
            let aliases = container_aliases(func, container);
            if aliases.iter().any(|alias| defs.contains_key(alias)) {
                continue;
            }
            if !aliases_used_only_in_length_preserving_ops(func, loop_info, &aliases) {
                continue;
            }
            let proven_fresh_local = is_proven_fresh_local_container(func, &aliases)
                && escape.is_non_escaping(container)
                && aliases.iter().all(|alias| escape.is_non_escaping(*alias));
            if !proven_fresh_local && has_impure_or_mutating_call {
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

    let mut preheader_shapes = initial_shape_analysis(func);
    for stmt in &func.blocks[preheader as usize].stmts {
        apply_shape_statement(&mut preheader_shapes, stmt);
    }
    for (_, _, mut stmt) in selections {
        downgrade_hoisted_length_if_unshaped(&mut stmt, &preheader_shapes);
        apply_shape_statement(&mut preheader_shapes, &stmt);
        func.blocks[preheader as usize].stmts.push(stmt);
    }
    true
}

fn downgrade_hoisted_length_if_unshaped(
    stmt: &mut MirStmt,
    preheader_shapes: &super::shape::ShapeAnalysis,
) {
    let MirStmt::Assign(
        _,
        MirRValue::RuntimeCall {
            func: callee, args, ..
        },
    ) = stmt
    else {
        return;
    };
    let Some(first_arg) = args.first() else {
        return;
    };
    if callee == MirRuntimeIntrinsic::ListLenKnown.runtime_name()
        && !operand_has_shape(preheader_shapes, first_arg, TyKind::untyped_list())
    {
        *callee = MirRuntimeIntrinsic::ListLenKnown
            .fallback_runtime_name()
            .to_string();
    } else if callee == MirRuntimeIntrinsic::VectorLenKnown.runtime_name()
        && !operand_has_shape(preheader_shapes, first_arg, TyKind::Vector)
    {
        *callee = MirRuntimeIntrinsic::VectorLenKnown
            .fallback_runtime_name()
            .to_string();
    }
}

fn aliases_used_only_in_length_preserving_ops(
    func: &MirFunction,
    loop_info: &LoopInfo,
    aliases: &BTreeSet<LocalId>,
) -> bool {
    for block_id in &loop_info.body {
        for stmt in &func.blocks[*block_id as usize].stmts {
            let MirStmt::Assign(_, rvalue) = stmt;
            if !rvalue_references_any(rvalue, aliases) {
                continue;
            }
            let MirRValue::RuntimeCall {
                func: callee, args, ..
            } = rvalue
            else {
                return false;
            };
            if !is_length_preserving_container_call(callee, args, aliases) {
                return false;
            }
        }
    }
    true
}

fn is_length_preserving_container_call(
    callee: &str,
    args: &[MirOperand],
    aliases: &BTreeSet<LocalId>,
) -> bool {
    match callee {
        "talqor_list_set"
        | "talqor_list_set_f64"
        | "talqor_intrinsic_typed_list_store_i64"
        | "talqor_intrinsic_typed_list_store_f64"
        | "talqor_intrinsic_typed_list_store_ptr" => {
            args.first()
                .is_some_and(|arg| operand_references_any(arg, aliases))
                && !operands_reference_any(args.get(1..).unwrap_or(&[]), aliases)
        }
        "talqor_vec_len"
        | "talqor_intrinsic_vector_len_known"
        | "talqor_vec_get"
        | "talqor_intrinsic_vector_get_unchecked_guarded"
        | "talqor_intrinsic_vector_load_unchecked"
        | "talqor_vec_set"
        | "talqor_vec_sum"
        | "talqor_vec_mean"
        | "talqor_vec_dot"
        | "talqor_vec_std"
        | "talqor_list_len"
        | "talqor_intrinsic_list_len_known"
        | "talqor_list_get_tag"
        | "talqor_list_get_data"
        | "talqor_list_get_data_f64"
        | "talqor_intrinsic_list_get_data_fused_i64"
        | "talqor_intrinsic_typed_list_load_i64"
        | "talqor_intrinsic_typed_list_load_f64"
        | "talqor_intrinsic_typed_list_load_ptr"
        | "talqor_list_slice"
        | "talqor_list_clone_to_dynamic"
        | "talqor_list_clone_to_typed"
        | "talqor_iter_from_list"
        | "talqor_arc_retain" => true,
        _ => false,
    }
}

fn loop_contains_impure_or_container_mutating_call(
    func: &MirFunction,
    loop_info: &LoopInfo,
) -> bool {
    loop_info.body.iter().any(|block_id| {
        func.blocks[*block_id as usize]
            .stmts
            .iter()
            .any(|stmt| match stmt {
                MirStmt::Assign(_, MirRValue::Call { .. } | MirRValue::ClosureCall { .. } | MirRValue::VirtualCall { .. }) => true,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func: callee, .. }) => {
                    !matches!(
                        classify_runtime_call(callee),
                        RuntimeEffect::Pure | RuntimeEffect::ReadOnly | RuntimeEffect::AllocOnly
                    ) && !matches!(
                        callee.as_str(),
                        "talqor_vec_set"
                            | "talqor_list_set"
                            | "talqor_list_set_f64"
                            | "talqor_intrinsic_typed_list_store_i64"
                            | "talqor_intrinsic_typed_list_store_f64"
                            | "talqor_intrinsic_typed_list_store_ptr"
                            | "talqor_intrinsic_mem_store_i64"
                            | "talqor_intrinsic_mem_store_f64"
                            | "talqor_intrinsic_obj_store_ptr"
                            | "talqor_iter_from_list"
                            | "talqor_iter_has_next"
                            | "talqor_iter_next_tag"
                            | "talqor_iter_next_data"
                            | "talqor_intrinsic_list_iter_next_fast"
                            | "talqor_arc_retain"
                    )
                }
                MirStmt::Assign(_, _) => false,
            })
    })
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

fn local_operand(operand: &MirOperand) -> Option<LocalId> {
    match operand {
        MirOperand::Local(local) => Some(*local),
        MirOperand::ConstInt(_) | MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => None,
    }
}

fn local_ty(func: &MirFunction, local: LocalId) -> Option<TyKind> {
    func.locals.get(local as usize).map(|info| info.ty.clone())
}

fn operand_ty(func: &MirFunction, operand: &MirOperand) -> Option<TyKind> {
    match operand {
        MirOperand::Local(local) => local_ty(func, *local),
        MirOperand::ConstInt(_) => Some(TyKind::Int64),
        MirOperand::ConstFloat(_) => Some(TyKind::Float64),
        MirOperand::ConstBool(_) => Some(TyKind::Bool),
    }
}

fn def_strictly_dominates_all_uses(
    func: &MirFunction,
    dom: &DominatorTree,
    local: LocalId,
    def_site: (BlockId, usize),
) -> bool {
    let singleton = BTreeSet::from([local]);
    for block in &func.blocks {
        for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
            let MirStmt::Assign(_, rvalue) = stmt;
            if rvalue_references_any(rvalue, &singleton)
                && !stmt_strictly_dominates(dom, def_site, (block.id, stmt_idx))
            {
                return false;
            }
        }
        if let Some(term) = &block.terminator {
            let uses_in_term = match term {
                crate::mir::MirTerminator::Return(op)
                | crate::mir::MirTerminator::Branch { cond: op, .. } => {
                    operand_references_any(op, &singleton)
                }
                crate::mir::MirTerminator::ReturnVoid | crate::mir::MirTerminator::Goto(_) => false,
            };
            if uses_in_term && !dom.dominates(def_site.0, block.id) {
                return false;
            }
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;
    use std::sync::Arc;

    use crate::mir::opt::verify_module;
    use crate::mir::{MirBlock, MirFuncSig, MirLocal, MirTerminator};

    use super::*;

    fn bounds_changed_result() -> PassResult {
        PassResult::changed_with_preserved(PreservedAnalyses::all().without(AnalysisKind::Liveness))
    }

    fn guarded_vector_loop() -> MirModule {
        MirModule {
            externs: vec![],
            type_layouts: Default::default(),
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
        assert_eq!(
            pass.run(&mut module, &mut PassContext::new(OptLevel::O2)),
            bounds_changed_result()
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
    fn unchanged_run_reuses_cached_dominators_and_loops() {
        let mut module = guarded_vector_loop();
        let pass = BoundsCheckHoistingPass;
        let mut ctx = PassContext::new(OptLevel::O2);

        assert_eq!(pass.run(&mut module, &mut ctx), bounds_changed_result());

        let dominators = ctx.analysis_manager_mut().dominators(&module, 0);
        let loops = ctx.analysis_manager_mut().loops(&module, 0);

        assert_eq!(pass.run(&mut module, &mut ctx), PassResult::unchanged());
        assert!(Arc::ptr_eq(
            &dominators,
            &ctx.analysis_manager_mut().dominators(&module, 0)
        ));
        assert!(Arc::ptr_eq(
            &loops,
            &ctx.analysis_manager_mut().loops(&module, 0)
        ));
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

    #[test]
    fn rejects_post_increment_vector_get_in_same_or_successor_block() {
        // Same-block pre-increment: `i = i + 1` occurs BEFORE `talqor_vec_get(vec, i)`.
        let mut module = guarded_vector_loop();
        module.functions[0].sig.params = vec![TyKind::Vector];
        module.functions[0].blocks[2].stmts.swap(0, 1);

        BoundsCheckHoistingPass.run(&mut module, &mut PassContext::new(OptLevel::O2));

        let func = &module.functions[0];
        assert!(func.blocks[2].stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(4, MirRValue::RuntimeCall { func, .. }) if func == "talqor_vec_get"
            )
        }));
        assert!(!func.blocks[2].stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func == MirRuntimeIntrinsic::VectorLoadUnchecked.runtime_name()
            )
        }));
        verify_module(&module).expect("MIR verify must succeed");
        let mid = crate::mir::mid::MidFunction::from_mir(func).expect("MidMIR lowering");
        mid.verify().expect("MidMIR verify");
        let low = crate::mir::low::LowFunction::from_mid(&mid).expect("LowMIR lowering");
        low.verify().expect("LowMIR verify must not fail");

        // Multi-block post-increment: b2 increments `i`, then jumps to b4 which reads `vec[i]`.
        let mut split = guarded_vector_loop();
        split.functions[0].sig.params = vec![TyKind::Vector];
        let get_stmt = split.functions[0].blocks[2].stmts.remove(0);
        split.functions[0].blocks[2].terminator = Some(MirTerminator::Goto(4));
        split.functions[0].blocks.push(MirBlock {
            id: 4,
            stmts: vec![get_stmt],
            terminator: Some(MirTerminator::Goto(1)),
        });

        BoundsCheckHoistingPass.run(&mut split, &mut PassContext::new(OptLevel::O2));
        assert!(split.functions[0].blocks[4].stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(4, MirRValue::RuntimeCall { func, .. }) if func == "talqor_vec_get"
            )
        }));
    }

    #[test]
    fn does_not_hoist_len_across_append_call_or_aliased_param_mutation() {
        // 1) `while len(xs) < 10 { xs.append(1) }` (`talqor_append` mutates `xs`)
        let mut append_loop = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
                name: "while_len_append".to_string(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Void,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "xs".to_string(),
                        ty: TyKind::untyped_list(),
                    },
                    MirLocal {
                        id: 1,
                        name: "len".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 2,
                        name: "cond".to_string(),
                        ty: TyKind::Bool,
                    },
                    MirLocal {
                        id: 3,
                        name: "void".to_string(),
                        ty: TyKind::Void,
                    },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![MirStmt::Assign(
                            0,
                            MirRValue::RuntimeCall {
                                func: "talqor_list_new".to_string(),
                                args: vec![],
                                arg_types: vec![],
                                ret_ty: TyKind::untyped_list(),
                            },
                        )],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![
                            MirStmt::Assign(
                                1,
                                MirRValue::RuntimeCall {
                                    func: "talqor_list_len".to_string(),
                                    args: vec![MirOperand::Local(0)],
                                    arg_types: vec![TyKind::untyped_list()],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                            MirStmt::Assign(
                                2,
                                MirRValue::BinaryOp(
                                    BinaryOp::Lt,
                                    MirOperand::Local(1),
                                    MirOperand::ConstInt(10),
                                    TyKind::Bool,
                                ),
                            ),
                        ],
                        terminator: Some(MirTerminator::Branch {
                            cond: MirOperand::Local(2),
                            then_block: 2,
                            else_block: 3,
                        }),
                    },
                    MirBlock {
                        id: 2,
                        stmts: vec![MirStmt::Assign(
                            3,
                            MirRValue::RuntimeCall {
                                func: "talqor_append".to_string(),
                                args: vec![
                                    MirOperand::Local(0),
                                    MirOperand::ConstInt(crate::runtime::TAG_INT),
                                    MirOperand::ConstInt(1),
                                ],
                                arg_types: vec![
                                    TyKind::untyped_list(),
                                    TyKind::Int64,
                                    TyKind::Int64,
                                ],
                                ret_ty: TyKind::Void,
                            },
                        )],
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
        assert_eq!(
            BoundsCheckHoistingPass.run(&mut append_loop, &mut PassContext::new(OptLevel::O2)),
            PassResult::unchanged()
        );
        assert!(append_loop.functions[0].blocks[1].stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(1, MirRValue::RuntimeCall { func, .. }) if func == "talqor_list_len"
            )
        }));

        // 2) Loop with `Call` potentially mutating container (passed or escaped)
        let mut call_loop = append_loop.clone();
        call_loop.functions[0].blocks[2].stmts = vec![MirStmt::Assign(
            3,
            MirRValue::Call {
                func: "mutator".to_string(),
                args: vec![MirOperand::Local(0)],
                ret_ty: TyKind::Void,
            },
        )];
        assert_eq!(
            BoundsCheckHoistingPass.run(&mut call_loop, &mut PassContext::new(OptLevel::O2)),
            PassResult::unchanged()
        );

        // 3) `fn f(a: list, b: list)` where `b` is mutated in the loop (`a` and `b` may alias!)
        let mut aliased_params = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
                name: "aliased_params".to_string(),
                sig: MirFuncSig {
                    params: vec![TyKind::untyped_list(), TyKind::untyped_list()],
                    return_ty: TyKind::Void,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "a".to_string(),
                        ty: TyKind::untyped_list(),
                    },
                    MirLocal {
                        id: 1,
                        name: "b".to_string(),
                        ty: TyKind::untyped_list(),
                    },
                    MirLocal {
                        id: 2,
                        name: "len_a".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 3,
                        name: "cond".to_string(),
                        ty: TyKind::Bool,
                    },
                    MirLocal {
                        id: 4,
                        name: "void".to_string(),
                        ty: TyKind::Void,
                    },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![
                            MirStmt::Assign(
                                2,
                                MirRValue::RuntimeCall {
                                    func: "talqor_list_len".to_string(),
                                    args: vec![MirOperand::Local(0)],
                                    arg_types: vec![TyKind::untyped_list()],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                            MirStmt::Assign(
                                3,
                                MirRValue::BinaryOp(
                                    BinaryOp::Lt,
                                    MirOperand::Local(2),
                                    MirOperand::ConstInt(10),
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
                        stmts: vec![MirStmt::Assign(
                            4,
                            MirRValue::RuntimeCall {
                                func: "talqor_list_push".to_string(),
                                args: vec![
                                    MirOperand::Local(1),
                                    MirOperand::ConstInt(crate::runtime::TAG_INT),
                                    MirOperand::ConstInt(99),
                                ],
                                arg_types: vec![
                                    TyKind::untyped_list(),
                                    TyKind::Int64,
                                    TyKind::Int64,
                                ],
                                ret_ty: TyKind::Void,
                            },
                        )],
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
        assert_eq!(
            BoundsCheckHoistingPass.run(&mut aliased_params, &mut PassContext::new(OptLevel::O2)),
            PassResult::unchanged()
        );
        assert!(aliased_params.functions[0].blocks[0].stmts.is_empty());
    }

    #[test]
    fn rejects_reverse_preheader_copy_order_and_redefined_preheader_vector_len() {
        // 1) `stmt 0: i = src; stmt 1: src = 0` must NOT treat `i` as starting at 0.
        let mut reverse_copy = guarded_vector_loop();
        reverse_copy.functions[0].sig.params = vec![TyKind::Vector, TyKind::Int64];
        // Shift locals or add param-like `src` (id 5) read before being assigned 0.
        reverse_copy.functions[0].locals.push(MirLocal {
            id: 5,
            name: "src".to_string(),
            ty: TyKind::Int64,
        });
        reverse_copy.functions[0].blocks[0].stmts = vec![
            MirStmt::Assign(1, MirRValue::Use(MirOperand::Local(5))),
            MirStmt::Assign(5, MirRValue::Use(MirOperand::ConstInt(0))),
        ];
        BoundsCheckHoistingPass.run(&mut reverse_copy, &mut PassContext::new(OptLevel::O2));
        assert!(reverse_copy.functions[0].blocks[2].stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(4, MirRValue::RuntimeCall { func, .. }) if func == "talqor_vec_get"
            )
        }));

        // 2) `len = vec_len(v)` in preheader followed by `v = other_vec` in preheader must NOT prove unchecked load.
        let mut redefined_in_preheader = guarded_vector_loop();
        let func = &mut redefined_in_preheader.functions[0];
        func.locals.push(MirLocal {
            id: 5,
            name: "other_vec".to_string(),
            ty: TyKind::Vector,
        });
        let len_stmt = func.blocks[1].stmts.remove(0);
        func.blocks[0].stmts = vec![
            MirStmt::Assign(
                0,
                MirRValue::RuntimeCall {
                    func: "talqor_vec_with_capacity".to_string(),
                    args: vec![MirOperand::ConstInt(4)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Vector,
                },
            ),
            len_stmt,
            MirStmt::Assign(
                5,
                MirRValue::RuntimeCall {
                    func: "talqor_vec_new".to_string(),
                    args: vec![],
                    arg_types: vec![],
                    ret_ty: TyKind::Vector,
                },
            ),
            MirStmt::Assign(0, MirRValue::Use(MirOperand::Local(5))),
            MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(0))),
        ];
        BoundsCheckHoistingPass.run(
            &mut redefined_in_preheader,
            &mut PassContext::new(OptLevel::O2),
        );
        assert!(redefined_in_preheader.functions[0].blocks[2]
            .stmts
            .iter()
            .any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(4, MirRValue::RuntimeCall { func, .. })
                        if func == "talqor_vec_get"
                )
            }));
    }

    #[test]
    fn rejects_hoisting_len_when_dst_is_param_or_used_before_definition() {
        let mut used_before_def = guarded_vector_loop();
        let func = &mut used_before_def.functions[0];
        // Move `len = talqor_vec_len(vec)` from header b1 into body b2 AFTER header b1 already read `len`!
        let len_stmt = func.blocks[1].stmts.remove(0);
        func.blocks[2].stmts.insert(0, len_stmt);
        assert_eq!(
            BoundsCheckHoistingPass.run(
                &mut used_before_def,
                &mut PassContext::new(OptLevel::O2)
            ),
            PassResult::unchanged()
        );
        assert!(!used_before_def.functions[0].blocks[0]
            .stmts
            .iter()
            .any(|stmt| matches!(stmt, MirStmt::Assign(2, _))));
    }

    #[test]
    fn hoists_list_len_known_across_typed_list_stores_for_params_and_fresh_locals() {
        let list_bool_ty = TyKind::list_of(TyKind::Bool);
        let mut param_module = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
                name: "sieve_like".to_string(),
                sig: MirFuncSig {
                    params: vec![list_bool_ty.clone()],
                    return_ty: TyKind::Void,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "flags".to_string(),
                        ty: list_bool_ty,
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
                        name: "val".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 5,
                        name: "sink".to_string(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(2)))],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![
                            MirStmt::Assign(
                                2,
                                MirRValue::RuntimeCall {
                                    func: MirRuntimeIntrinsic::ListLenKnown
                                        .runtime_name()
                                        .to_string(),
                                    args: vec![MirOperand::Local(0)],
                                    arg_types: MirRuntimeIntrinsic::ListLenKnown.arg_types(),
                                    ret_ty: MirRuntimeIntrinsic::ListLenKnown.ret_ty(),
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
                                    func: MirRuntimeIntrinsic::TypedListLoadI64
                                        .runtime_name()
                                        .to_string(),
                                    args: vec![
                                        MirOperand::Local(0),
                                        MirOperand::Local(1),
                                        MirOperand::ConstInt(1),
                                    ],
                                    arg_types: MirRuntimeIntrinsic::TypedListLoadI64.arg_types(),
                                    ret_ty: MirRuntimeIntrinsic::TypedListLoadI64.ret_ty(),
                                },
                            ),
                            MirStmt::Assign(
                                5,
                                MirRValue::RuntimeCall {
                                    func: MirRuntimeIntrinsic::TypedListStoreI64
                                        .runtime_name()
                                        .to_string(),
                                    args: vec![
                                        MirOperand::Local(0),
                                        MirOperand::Local(1),
                                        MirOperand::ConstInt(0),
                                        MirOperand::ConstInt(1),
                                    ],
                                    arg_types: MirRuntimeIntrinsic::TypedListStoreI64.arg_types(),
                                    ret_ty: MirRuntimeIntrinsic::TypedListStoreI64.ret_ty(),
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
        };

        assert_eq!(
            BoundsCheckHoistingPass.run(&mut param_module, &mut PassContext::new(OptLevel::O2)),
            bounds_changed_result()
        );
        verify_module(&param_module).expect("hoisted typed list param MIR must verify");
        assert!(param_module.functions[0].blocks[0].stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(2, MirRValue::RuntimeCall { func, .. })
                    if func == MirRuntimeIntrinsic::ListLenKnown.runtime_name()
            )
        }));

        // Fresh local `xs = talqor_typed_list_fill_i64(...)` hoists `ListLenKnown(xs)` even when
        // another list `out` receives `talqor_typed_list_push_i64` inside the loop body.
        let list_int_ty = TyKind::list_of(TyKind::Int64);
        let mut fresh_module = param_module.clone();
        let func = &mut fresh_module.functions[0];
        func.sig.params.clear();
        func.locals[0].ty = list_int_ty.clone();
        func.locals.push(MirLocal {
            id: 6,
            name: "out".to_string(),
            ty: list_int_ty,
        });
        func.blocks[0].stmts = vec![
            MirStmt::Assign(
                0,
                MirRValue::RuntimeCall {
                    func: "talqor_typed_list_fill_i64".to_string(),
                    args: vec![
                        MirOperand::ConstInt(crate::runtime::TAG_INT),
                        MirOperand::ConstInt(1),
                        MirOperand::ConstInt(16),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            ),
            MirStmt::Assign(
                6,
                MirRValue::RuntimeCall {
                    func: "talqor_typed_list_with_capacity".to_string(),
                    args: vec![
                        MirOperand::ConstInt(crate::runtime::TAG_INT),
                        MirOperand::ConstInt(0),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            ),
            MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(0))),
        ];
        // Put `ListLenKnown` back into header b1 and add `talqor_typed_list_push_i64(out, val)` to body b2.
        let hoisted_len = param_module.functions[0].blocks[0].stmts[1].clone();
        func.blocks[1].stmts.insert(0, hoisted_len);
        func.blocks[2].stmts.insert(
            1,
            MirStmt::Assign(
                5,
                MirRValue::RuntimeCall {
                    func: "talqor_typed_list_push_i64".to_string(),
                    args: vec![MirOperand::Local(6), MirOperand::Local(4)],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            ),
        );

        assert_eq!(
            BoundsCheckHoistingPass.run(&mut fresh_module, &mut PassContext::new(OptLevel::O2)),
            bounds_changed_result()
        );
        verify_module(&fresh_module).expect("hoisted fresh typed list MIR must verify");
        assert!(fresh_module.functions[0].blocks[0].stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(2, MirRValue::RuntimeCall { func, .. })
                    if func == MirRuntimeIntrinsic::ListLenKnown.runtime_name()
            )
        }));
    }
}
