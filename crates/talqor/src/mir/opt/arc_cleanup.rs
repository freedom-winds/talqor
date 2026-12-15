use std::collections::{HashMap, HashSet};

use crate::ast::BinaryOp;
use crate::hir::TyKind;
use crate::mir::{LocalId, MirFunction, MirModule, MirOperand, MirRValue, MirStmt};

use super::liveness::live_after_each_statement;
use super::pass::{MirPass, PassContext, PassResult};
use super::{classify_runtime_call, RuntimeEffect};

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
    let entry_chain = unconditional_entry_chain(func);
    let mut changed = false;
    let mut removed_by_block: Vec<HashSet<usize>> = vec![HashSet::new(); func.blocks.len()];

    // Borrow-only pointer parameters do not need the conservative entry
    // retain/backend-exit release pair. Marking the local moved also suppresses
    // backend cleanup, so removing the retain cannot create an unmatched drop.
    if !func.is_async_resume {
        for parameter in 0..func.sig.params.len() as LocalId {
            let Some(expected_tag) =
                crate::codegen::arc_cleanup_tag(&func.locals[parameter as usize].ty)
            else {
                continue;
            };
            if func.moved_locals.contains(&parameter)
                || !parameter_is_borrow_only(func, parameter)
            {
                continue;
            }
            if let Some(stmt_idx) = func.blocks[0]
                .stmts
                .iter()
                .position(|stmt| is_retain_of(stmt, parameter, expected_tag))
            {
                removed_by_block[0].insert(stmt_idx);
                changed = true;
                func.moved_locals.insert(parameter);
            }
        }
    }

    for block_idx in 0..func.blocks.len() {
        let stmts = func.blocks[block_idx].stmts.clone();

        // Eliminate an exact balanced pair only inside one straight-line
        // ownership-SSA segment. No call, branch, aliasing use, or exception
        // edge is crossed.
        for stmt_idx in 0..stmts.len().saturating_sub(1) {
            let Some((retain_dst, tag, local)) = arc_call(&stmts[stmt_idx], "talqor_arc_retain")
            else {
                continue;
            };
            let Some((release_dst, release_tag, release_local)) =
                arc_call(&stmts[stmt_idx + 1], "talqor_arc_release")
            else {
                continue;
            };
            if tag == release_tag
                && local == release_local
                && !live_after[block_idx][stmt_idx].contains(&retain_dst)
                && !live_after[block_idx][stmt_idx + 1].contains(&release_dst)
            {
                removed_by_block[block_idx].insert(stmt_idx);
                removed_by_block[block_idx].insert(stmt_idx + 1);
                changed = true;
            }
        }

        for (stmt_idx, stmt) in stmts.iter().enumerate() {
            if let Some(borrowed_local) = borrowed_runtime_result(stmt) {
                changed |= func.moved_locals.insert(borrowed_local);
            }

            let Some(consumed_local) = ownership_transfer_source(stmt, &func.locals) else {
                continue;
            };
            if live_after[block_idx][stmt_idx].contains(&consumed_local)
                || !can_mark_consumed_local_moved(
                    func,
                    &entry_chain,
                    block_idx,
                    stmt_idx,
                    consumed_local,
                )
            {
                continue;
            }

            changed |= func.moved_locals.insert(consumed_local);

            if stmt_idx > 0 {
                if redundant_retain_before_transfer(
                    &stmts[stmt_idx - 1],
                    consumed_local,
                    &func.locals[consumed_local as usize].ty,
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

    for (block_idx, removed) in removed_by_block.iter_mut().enumerate() {
        if func.name != "__talqor_main" {
            let block = &func.blocks[block_idx];
            let returns_without_local = |local: LocalId| match block.terminator.as_ref() {
                Some(crate::mir::MirTerminator::ReturnVoid) => true,
                Some(crate::mir::MirTerminator::Return(op)) => *op != MirOperand::Local(local),
                _ => false,
            };
            for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
                if removed.contains(&stmt_idx) {
                    continue;
                }
                let Some((release_dst, release_tag, local)) = arc_call(stmt, "talqor_arc_release")
                else {
                    continue;
                };
                if func.moved_locals.contains(&local)
                    || !func
                        .locals
                        .get(local as usize)
                        .is_some_and(|info| info.ty.is_pointer() && info.ty.tag() == release_tag)
                    || live_after[block_idx][stmt_idx].contains(&release_dst)
                    || live_after[block_idx][stmt_idx].contains(&local)
                    || !returns_without_local(local)
                {
                    continue;
                }
                let untouched_until_return = block.stmts[stmt_idx + 1..].iter().all(|tail| {
                    let MirStmt::Assign(dst, rvalue) = tail;
                    *dst != local && !super::liveness::locals_used_in_rvalue(rvalue).contains(&local)
                });
                if untouched_until_return {
                    // DCE deleted the overwriting `local = Use(new_val)` after
                    // `talqor_arc_release(tag, local)`, so backend function-exit
                    // cleanup will release `local` at this block's return.
                    // Drop the pre-return release to prevent double-freeing `local`.
                    removed.insert(stmt_idx);
                    changed = true;
                }
            }
        }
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

fn arc_call(stmt: &MirStmt, expected: &str) -> Option<(LocalId, i64, LocalId)> {
    match stmt {
        MirStmt::Assign(dst, MirRValue::RuntimeCall { func, args, .. }) if func == expected => {
            match args.as_slice() {
                [MirOperand::ConstInt(tag), MirOperand::Local(local)] => Some((*dst, *tag, *local)),
                _ => None,
            }
        }
        _ => None,
    }
}

fn is_retain_of(stmt: &MirStmt, local: LocalId, expected_tag: i64) -> bool {
    matches!(arc_call(stmt, "talqor_arc_retain"), Some((_, tag, source)) if tag == expected_tag && source == local)
}

fn parameter_is_borrow_only(func: &MirFunction, parameter: LocalId) -> bool {
    for block in &func.blocks {
        for stmt in &block.stmts {
            let MirStmt::Assign(dst, rvalue) = stmt;
            if *dst == parameter {
                return false;
            }
            if !rvalue_parameter_use_is_borrowed(rvalue, parameter) {
                return false;
            }
        }
        match block.terminator.as_ref() {
            Some(crate::mir::MirTerminator::Return(MirOperand::Local(local)))
                if *local == parameter =>
            {
                return false;
            }
            Some(crate::mir::MirTerminator::Branch {
                cond: MirOperand::Local(local),
                ..
            }) if *local == parameter => return false,
            _ => {}
        }
    }
    true
}

fn rvalue_parameter_use_is_borrowed(rvalue: &MirRValue, parameter: LocalId) -> bool {
    let uses =
        |operand: &MirOperand| matches!(operand, MirOperand::Local(local) if *local == parameter);
    match rvalue {
        MirRValue::RuntimeCall { func, args, .. } => {
            if func == "talqor_arc_retain" {
                return true;
            }
            if !args.iter().any(uses) {
                return true;
            }
            // Soundness invariant (ADR 0011): mutating-method receiver borrow elision
            // relies on the caller holding an independent `+1` strong reference to the
            // receiver across the call, so releasing an overwritten pointer slot inside
            // `obj_store_ptr` cannot drop the receiver's refcount to zero mid-method.
            if matches!(
                func.as_str(),
                "talqor_intrinsic_mem_store_i64"
                    | "talqor_intrinsic_mem_store_f64"
                    | "talqor_intrinsic_obj_store_ptr"
                    | "talqor_intrinsic_typed_list_store_i64"
                    | "talqor_intrinsic_typed_list_store_f64"
                    | "talqor_intrinsic_typed_list_store_ptr"
                    | "talqor_typed_list_push_i64"
                    | "talqor_typed_list_push_f64"
                    | "talqor_typed_list_push_ptr"
                    | "talqor_str_byte_len"
                    | "talqor_str_byte_at"
                    | "talqor_str_byte_slice"
                    | "talqor_str_byte_slice_checked"
                    | "talqor_str_char_at"
            ) {
                return args.first().is_some_and(uses) && !args[1..].iter().any(uses);
            }
            matches!(
                classify_runtime_call(func),
                RuntimeEffect::Pure | RuntimeEffect::ReadOnly
            )
        }
        MirRValue::PrintStr(_) => true,
        MirRValue::PrintInt(operand)
        | MirRValue::PrintFloat(operand)
        | MirRValue::PrintBool(operand)
        | MirRValue::StrFromInt(operand)
        | MirRValue::StrFromFloat(operand)
        | MirRValue::UnaryOp(_, operand, _)
        | MirRValue::Use(operand) => !uses(operand),
        MirRValue::BinaryOp(BinaryOp::Eq | BinaryOp::Ne | BinaryOp::StrictEq, _, _, _) => true,
        MirRValue::BinaryOp(_, left, right, _)
        | MirRValue::StrConcat(left, right)
        | MirRValue::PowInt(left, right)
        | MirRValue::PowFloat(left, right) => !uses(left) && !uses(right),
        MirRValue::Call { args, .. } => !args.iter().any(uses),
        MirRValue::ClosureCall { closure, args, .. } => !uses(closure) && !args.iter().any(uses),
        MirRValue::StringBuilderAppendLiteral { builder, .. } => !uses(builder),
        MirRValue::FuncAddr(_) | MirRValue::StringLit(_) | MirRValue::ImmortalStringLit(_) => true,
    }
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

fn unconditional_entry_chain(func: &MirFunction) -> Vec<usize> {
    if func.blocks.is_empty() {
        return Vec::new();
    }
    let mut all_preds: HashMap<u32, Vec<usize>> = HashMap::new();
    for (idx, block) in func.blocks.iter().enumerate() {
        match block.terminator.as_ref() {
            Some(crate::mir::MirTerminator::Goto(target)) => {
                all_preds.entry(*target).or_default().push(idx);
            }
            Some(crate::mir::MirTerminator::Branch {
                then_block,
                else_block,
                ..
            }) => {
                all_preds.entry(*then_block).or_default().push(idx);
                if else_block != then_block {
                    all_preds.entry(*else_block).or_default().push(idx);
                }
            }
            _ => {}
        }
    }
    if all_preds
        .get(&func.blocks[0].id)
        .is_some_and(|preds| !preds.is_empty())
    {
        return Vec::new();
    }

    let mut chain = vec![0usize];
    let mut current = 0usize;
    while let Some(crate::mir::MirTerminator::Goto(target)) = func.blocks[current].terminator.as_ref()
    {
        let Some(next_idx) = func.blocks.iter().position(|b| b.id == *target) else {
            break;
        };
        if all_preds.get(target).map(Vec::as_slice) != Some(&[current])
            || chain.contains(&next_idx)
        {
            break;
        }
        chain.push(next_idx);
        current = next_idx;
    }
    chain
}

fn can_mark_consumed_local_moved(
    func: &MirFunction,
    _entry_chain: &[usize],
    block_idx: usize,
    stmt_idx: usize,
    consumed_local: LocalId,
) -> bool {
    let mut def_sites = Vec::new();
    for (b_idx, block) in func.blocks.iter().enumerate() {
        for (s_idx, MirStmt::Assign(dst, _)) in block.stmts.iter().enumerate() {
            if *dst == consumed_local {
                def_sites.push((b_idx, s_idx));
            }
        }
    }

    let is_param_or_entry_implicit =
        (consumed_local as usize) < func.sig.params.len() || def_sites.is_empty();

    // Any definition at or after `stmt_idx` inside `block_idx` itself could reach a
    // function return after the transfer without being consumed.
    if def_sites
        .iter()
        .any(|&(def_b, def_s)| def_b == block_idx && def_s >= stmt_idx)
    {
        return false;
    }

    let block_id_to_idx: HashMap<u32, usize> = func
        .blocks
        .iter()
        .enumerate()
        .map(|(idx, b)| (b.id, idx))
        .collect();

    // Check whether any path from a definition of `consumed_local` (including function
    // entry block 0 for parameters / entry-implicit test fixtures) can reach
    // `Return`/`ReturnVoid` while bypassing `block_idx`. Entering `block_idx` from
    // predecessors always executes `0..=stmt_idx` before `block_idx`'s terminator,
    // so `block_idx` acts as a barrier.
    let mut visited = HashSet::new();
    let mut queue = std::collections::VecDeque::new();
    if is_param_or_entry_implicit && block_idx != 0 && visited.insert(0usize) {
        queue.push_back(0usize);
    }
    for &(def_b, _def_s) in &def_sites {
        if def_b != block_idx && visited.insert(def_b) {
            queue.push_back(def_b);
        }
    }

    while let Some(curr) = queue.pop_front() {
        if curr == block_idx {
            continue;
        }
        match func.blocks[curr].terminator.as_ref() {
            Some(crate::mir::MirTerminator::Return(_))
            | Some(crate::mir::MirTerminator::ReturnVoid) => {
                return false;
            }
            Some(crate::mir::MirTerminator::Goto(target)) => {
                if let Some(&next) = block_id_to_idx.get(target) {
                    if next != block_idx && visited.insert(next) {
                        queue.push_back(next);
                    }
                }
            }
            Some(crate::mir::MirTerminator::Branch {
                then_block,
                else_block,
                ..
            }) => {
                for target in [then_block, else_block] {
                    if let Some(&next) = block_id_to_idx.get(target) {
                        if next != block_idx && visited.insert(next) {
                            queue.push_back(next);
                        }
                    }
                }
            }
            None => {}
        }
    }

    true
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
    let source_ty = &func.locals[consumed_local as usize].ty;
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
                [MirOperand::Local(local)] if locals[*local as usize].ty.is_list() => {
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
        MirStmt::Assign(dst, MirRValue::RuntimeCall { func, args, .. })
            if func == "talqor_intrinsic_string_builder_finish" =>
        {
            match args.as_slice() {
                [MirOperand::Local(local)]
                    if *local != *dst && locals[*local as usize].ty == TyKind::String =>
                {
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
    source_ty: &TyKind,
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
            type_layouts: Default::default(),
        }
    }

    #[test]
    fn arc_cleanup_marks_iterator_handoff_as_moved_and_drops_retain() {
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
                ty: TyKind::untyped_list(),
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
            type_layouts: Default::default(),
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
                ty: TyKind::untyped_list(),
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
            type_layouts: Default::default(),
        };

        let mut ctx = PassContext::new(OptLevel::O2);
        let result = ArcCleanupPass.run(&mut module, &mut ctx);
        assert!(!result.changed);
        assert_eq!(module.functions[0].blocks[0].stmts.len(), 1);
        assert!(!module.functions[0].moved_locals.contains(&0));
    }

    #[test]
    fn arc_cleanup_conditional_branch_transfer_keeps_retain_and_preserves_entry_local() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "xs".to_string(),
                ty: TyKind::list_of(TyKind::Int64),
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
                name: "flag".to_string(),
                ty: TyKind::Bool,
            },
        ];
        let mut module = MirModule {
            functions: vec![MirFunction {
                name: "conditional_for".to_string(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Int64,
                },
                locals,
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![MirStmt::Assign(
                            0,
                            MirRValue::RuntimeCall {
                                func: "talqor_list_new".to_string(),
                                args: vec![],
                                arg_types: vec![],
                                ret_ty: TyKind::list_of(TyKind::Int64),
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
                        stmts: vec![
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
                        terminator: Some(MirTerminator::Goto(2)),
                    },
                    MirBlock {
                        id: 2,
                        stmts: vec![],
                        terminator: Some(MirTerminator::Return(MirOperand::ConstInt(0))),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
            externs: vec![],
            type_layouts: Default::default(),
        };

        let mut ctx = PassContext::new(OptLevel::O2);
        let result = ArcCleanupPass.run(&mut module, &mut ctx);
        assert!(!result.changed);
        assert_eq!(module.functions[0].blocks[1].stmts.len(), 2);
        assert!(!module.functions[0].moved_locals.contains(&0));
        verify_module(&module).expect("conditional branch MIR must stay valid");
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
                ty: TyKind::untyped_list(),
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

    #[test]
    fn arc_cleanup_elides_borrow_only_parameter_pair() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "text".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 1,
                name: "dummy".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = single_block_module(
            vec![
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_retain".to_string(),
                        args: vec![
                            MirOperand::ConstInt(runtime::TAG_STRING),
                            MirOperand::Local(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_str_len".to_string(),
                        args: vec![MirOperand::Local(0)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
            ],
            locals,
        );
        module.functions[0].sig.params = vec![TyKind::String];

        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(ArcCleanupPass.run(&mut module, &mut ctx).changed);
        assert_eq!(module.functions[0].blocks[0].stmts.len(), 1);
        assert!(module.functions[0].moved_locals.contains(&0));
    }

    #[test]
    fn arc_cleanup_keeps_parameter_pair_when_value_escapes() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "text".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 1,
                name: "dummy".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = single_block_module(
            vec![MirStmt::Assign(
                1,
                MirRValue::RuntimeCall {
                    func: "talqor_arc_retain".to_string(),
                    args: vec![
                        MirOperand::ConstInt(runtime::TAG_STRING),
                        MirOperand::Local(0),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            )],
            locals,
        );
        module.functions[0].sig.params = vec![TyKind::String];
        module.functions[0].sig.return_ty = TyKind::String;
        module.functions[0].blocks[0].terminator =
            Some(MirTerminator::Return(MirOperand::Local(0)));

        let mut ctx = PassContext::new(OptLevel::O2);
        ArcCleanupPass.run(&mut module, &mut ctx);
        assert_eq!(module.functions[0].blocks[0].stmts.len(), 1);
        assert!(!module.functions[0].moved_locals.contains(&0));
    }

    #[test]
    fn arc_cleanup_removes_adjacent_balanced_pair() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "text".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 1,
                name: "retain".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 2,
                name: "release".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = single_block_module(
            vec![
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_retain".to_string(),
                        args: vec![
                            MirOperand::ConstInt(runtime::TAG_STRING),
                            MirOperand::Local(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_release".to_string(),
                        args: vec![
                            MirOperand::ConstInt(runtime::TAG_STRING),
                            MirOperand::Local(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
            ],
            locals,
        );
        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(ArcCleanupPass.run(&mut module, &mut ctx).changed);
        assert!(module.functions[0].blocks[0].stmts.is_empty());
    }

    #[test]
    fn arc_cleanup_marks_string_builder_finish_source_moved() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "_sb_0".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 1,
                name: "out".to_string(),
                ty: TyKind::String,
            },
        ];
        let mut module = single_block_module(
            vec![
                MirStmt::Assign(
                    0,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_string_builder_new".to_string(),
                        args: vec![MirOperand::ConstInt(16)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::String,
                    },
                ),
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_string_builder_finish".to_string(),
                        args: vec![MirOperand::Local(0)],
                        arg_types: vec![TyKind::String],
                        ret_ty: TyKind::String,
                    },
                ),
            ],
            locals,
        );
        module.functions[0].name = "helper_finish".to_string();
        module.functions[0].sig.return_ty = TyKind::String;
        module.functions[0].blocks[0].terminator =
            Some(MirTerminator::Return(MirOperand::Local(1)));

        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(ArcCleanupPass.run(&mut module, &mut ctx).changed);
        assert!(module.functions[0].moved_locals.contains(&0));
        assert!(!module.functions[0].moved_locals.contains(&1));
    }

    #[test]
    fn arc_cleanup_elides_mutating_method_receiver_retain_without_eliding_stored_param() {
        let node_ty = TyKind::Class("Node".to_string());
        let locals = vec![
            MirLocal {
                id: 0,
                name: "self".to_string(),
                ty: node_ty.clone(),
            },
            MirLocal {
                id: 1,
                name: "child".to_string(),
                ty: node_ty.clone(),
            },
            MirLocal {
                id: 2,
                name: "x".to_string(),
                ty: TyKind::Int64,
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
                        func: "talqor_arc_retain".to_string(),
                        args: vec![
                            MirOperand::ConstInt(runtime::TAG_OBJECT),
                            MirOperand::Local(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_retain".to_string(),
                        args: vec![
                            MirOperand::ConstInt(runtime::TAG_OBJECT),
                            MirOperand::Local(1),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_load_i64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(16),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_store_i64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(16),
                            MirOperand::Local(2),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_store_f64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(24),
                            MirOperand::ConstFloat(3.5),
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
                        func: "talqor_intrinsic_obj_store_ptr".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(32),
                            MirOperand::ConstInt(40),
                            MirOperand::Local(1),
                            MirOperand::ConstInt(runtime::TAG_OBJECT),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![
                            TyKind::Int64,
                            TyKind::Int64,
                            TyKind::Int64,
                            TyKind::Int64,
                            TyKind::Int64,
                            TyKind::Int64,
                        ],
                        ret_ty: TyKind::Void,
                    },
                ),
            ],
            locals,
        );
        module.functions[0].sig.params = vec![node_ty.clone(), node_ty];

        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(ArcCleanupPass.run(&mut module, &mut ctx).changed);
        assert!(module.functions[0].moved_locals.contains(&0));
        assert!(!module.functions[0].moved_locals.contains(&1));
        assert_eq!(module.functions[0].blocks[0].stmts.len(), 5);
        verify_module(&module).expect("mutating receiver ARC cleanup MIR must verify");
    }

    #[test]
    fn elides_entry_retain_for_mutated_typed_list_parameters_but_retains_stored_elements() {
        let node_ty = TyKind::Class("Node".to_string());
        let list_bool_ty = TyKind::list_of(TyKind::Bool);
        let list_node_ty = TyKind::list_of(node_ty.clone());
        let locals = vec![
            MirLocal {
                id: 0,
                name: "flags".to_string(),
                ty: list_bool_ty.clone(),
            },
            MirLocal {
                id: 1,
                name: "nodes".to_string(),
                ty: list_node_ty.clone(),
            },
            MirLocal {
                id: 2,
                name: "elem".to_string(),
                ty: node_ty.clone(),
            },
            MirLocal {
                id: 3,
                name: "sink".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = single_block_module(
            vec![
                MirStmt::Assign(
                    3,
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
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_retain".to_string(),
                        args: vec![
                            MirOperand::ConstInt(runtime::TAG_LIST),
                            MirOperand::Local(1),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_retain".to_string(),
                        args: vec![
                            MirOperand::ConstInt(runtime::TAG_OBJECT),
                            MirOperand::Local(2),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_typed_list_store_i64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(2),
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_typed_list_push_ptr".to_string(),
                        args: vec![
                            MirOperand::Local(1),
                            MirOperand::ConstInt(runtime::TAG_OBJECT),
                            MirOperand::Local(2),
                            MirOperand::ConstInt(1),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
            ],
            locals,
        );
        module.functions[0].sig.params = vec![list_bool_ty, list_node_ty, node_ty];

        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(ArcCleanupPass.run(&mut module, &mut ctx).changed);
        assert!(module.functions[0].moved_locals.contains(&0));
        assert!(module.functions[0].moved_locals.contains(&1));
        assert!(!module.functions[0].moved_locals.contains(&2));
        assert_eq!(module.functions[0].blocks[0].stmts.len(), 3);
        verify_module(&module).expect("typed list receiver ARC cleanup MIR must verify");
    }

    #[test]
    fn elides_entry_retain_for_pointer_equality_and_nullable_none_comparisons() {
        for op in [BinaryOp::Eq, BinaryOp::Ne, BinaryOp::StrictEq] {
            let node_ty = TyKind::Class("Node".to_string());
            let nullable_node_ty = TyKind::nullable(node_ty.clone());
            let locals = vec![
                MirLocal {
                    id: 0,
                    name: "a".to_string(),
                    ty: node_ty.clone(),
                },
                MirLocal {
                    id: 1,
                    name: "b".to_string(),
                    ty: nullable_node_ty.clone(),
                },
                MirLocal {
                    id: 2,
                    name: "same".to_string(),
                    ty: TyKind::Bool,
                },
                MirLocal {
                    id: 3,
                    name: "is_null".to_string(),
                    ty: TyKind::Bool,
                },
                MirLocal {
                    id: 4,
                    name: "sink".to_string(),
                    ty: TyKind::Int64,
                },
            ];
            let mut module = MirModule {
                functions: vec![MirFunction {
                    name: "cmp_ptrs".to_string(),
                    sig: MirFuncSig {
                        params: vec![node_ty, nullable_node_ty],
                        return_ty: TyKind::Bool,
                    },
                    locals,
                    blocks: vec![MirBlock {
                        id: 0,
                        stmts: vec![
                            MirStmt::Assign(
                                4,
                                MirRValue::RuntimeCall {
                                    func: "talqor_arc_retain".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(runtime::TAG_OBJECT),
                                        MirOperand::Local(0),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Void,
                                },
                            ),
                            MirStmt::Assign(
                                4,
                                MirRValue::RuntimeCall {
                                    func: "talqor_arc_retain".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(runtime::TAG_OBJECT),
                                        MirOperand::Local(1),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Void,
                                },
                            ),
                            MirStmt::Assign(
                                2,
                                MirRValue::BinaryOp(
                                    op,
                                    MirOperand::Local(0),
                                    MirOperand::Local(1),
                                    TyKind::Bool,
                                ),
                            ),
                            MirStmt::Assign(
                                3,
                                MirRValue::BinaryOp(
                                    op,
                                    MirOperand::Local(1),
                                    MirOperand::ConstInt(0),
                                    TyKind::Bool,
                                ),
                            ),
                        ],
                        terminator: Some(MirTerminator::Return(MirOperand::Local(2))),
                    }],
                    is_closure_body: false,
                    is_async_resume: false,
                    moved_locals: HashSet::new(),
                }],
                externs: vec![],
                type_layouts: Default::default(),
            };

            let mut ctx = PassContext::new(OptLevel::O2);
            assert!(ArcCleanupPass.run(&mut module, &mut ctx).changed);
            let func = &module.functions[0];
            assert!(func.moved_locals.contains(&0));
            assert!(func.moved_locals.contains(&1));
            assert_eq!(func.blocks[0].stmts.len(), 2);
            verify_module(&module).expect("pointer equality ARC cleanup MIR must verify");
        }
    }

    #[test]
    fn elides_entry_retain_for_string_byte_slice_and_char_borrow_only_parameters() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "s".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 1,
                name: "reassigned".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 2,
                name: "blen".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 3,
                name: "b0".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 4,
                name: "sliced".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 5,
                name: "checked".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 6,
                name: "ch".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 7,
                name: "sink".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = MirModule {
            functions: vec![MirFunction {
                name: "inspect_str_bytes".to_string(),
                sig: MirFuncSig {
                    params: vec![TyKind::String, TyKind::String],
                    return_ty: TyKind::String,
                },
                locals,
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign(
                            7,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_retain".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(runtime::TAG_STRING),
                                    MirOperand::Local(0),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            7,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_retain".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(runtime::TAG_STRING),
                                    MirOperand::Local(1),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            2,
                            MirRValue::RuntimeCall {
                                func: "talqor_str_byte_len".to_string(),
                                args: vec![MirOperand::Local(0)],
                                arg_types: vec![TyKind::String],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            3,
                            MirRValue::RuntimeCall {
                                func: "talqor_str_byte_at".to_string(),
                                args: vec![MirOperand::Local(0), MirOperand::ConstInt(0)],
                                arg_types: vec![TyKind::String, TyKind::Int64],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            4,
                            MirRValue::RuntimeCall {
                                func: "talqor_str_byte_slice".to_string(),
                                args: vec![
                                    MirOperand::Local(0),
                                    MirOperand::ConstInt(0),
                                    MirOperand::Local(2),
                                ],
                                arg_types: vec![TyKind::String, TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::String,
                            },
                        ),
                        MirStmt::Assign(
                            5,
                            MirRValue::RuntimeCall {
                                func: "talqor_str_byte_slice_checked".to_string(),
                                args: vec![
                                    MirOperand::Local(0),
                                    MirOperand::ConstInt(0),
                                    MirOperand::ConstInt(1),
                                ],
                                arg_types: vec![TyKind::String, TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::String,
                            },
                        ),
                        MirStmt::Assign(
                            6,
                            MirRValue::RuntimeCall {
                                func: "talqor_str_char_at".to_string(),
                                args: vec![MirOperand::Local(0), MirOperand::ConstInt(0)],
                                arg_types: vec![TyKind::String, TyKind::Int64],
                                ret_ty: TyKind::String,
                            },
                        ),
                        // Parameter 1 is reassigned, so its entry retain must NOT be elided.
                        MirStmt::Assign(1, MirRValue::StringLit("overwritten".to_string())),
                    ],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(5))),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
            externs: vec![],
            type_layouts: Default::default(),
        };

        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(ArcCleanupPass.run(&mut module, &mut ctx).changed);
        let func = &module.functions[0];
        assert!(func.moved_locals.contains(&0));
        assert!(!func.moved_locals.contains(&1));
        assert_eq!(func.blocks[0].stmts.len(), 7);
        verify_module(&module).expect("string byte borrow ARC cleanup MIR must verify");
    }
}
