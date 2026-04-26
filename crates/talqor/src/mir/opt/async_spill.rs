use std::collections::{BTreeSet, HashMap, HashSet};

use crate::ast::BinaryOp;
use crate::mir::{
    BlockId, LocalId, MirFunction, MirModule, MirOperand, MirRValue, MirStmt, MirTerminator,
};

use super::liveness::live_after_each_statement_with_extra_successors;
use super::pass::{MirPass, PassContext, PassResult};

#[derive(Debug, Default)]
pub struct AsyncSpillNarrowingPass;

impl MirPass for AsyncSpillNarrowingPass {
    fn name(&self) -> &'static str {
        "async_spill_narrowing"
    }

    fn run(&self, module: &mut MirModule, _ctx: &mut PassContext) -> PassResult {
        let function_indices: HashMap<String, usize> = module
            .functions
            .iter()
            .enumerate()
            .map(|(idx, func)| (func.name.clone(), idx))
            .collect();
        let resume_indices: Vec<usize> = module
            .functions
            .iter()
            .enumerate()
            .filter_map(|(idx, func)| func.is_async_resume.then_some(idx))
            .collect();

        let mut changed = false;
        for resume_idx in resume_indices {
            if !has_await_state_writes(&module.functions[resume_idx]) {
                changed |= simplify_no_await_dispatch(&mut module.functions[resume_idx]);
            }

            let await_sites = collect_await_sites(&module.functions[resume_idx]);
            let mut extra_successors = HashMap::new();
            for site in &await_sites {
                extra_successors
                    .entry(site.suspend_block)
                    .or_insert_with(Vec::new)
                    .push(site.ready_block);
            }
            let live_after = live_after_each_statement_with_extra_successors(
                &module.functions[resume_idx],
                &extra_successors,
            );

            let slot_plan = {
                let resume = &mut module.functions[resume_idx];
                let (resume_changed, slot_plan) =
                    narrow_resume_function(resume, &await_sites, &live_after);
                changed |= resume_changed;
                slot_plan
            };

            let Some(base_name) = module.functions[resume_idx].name.strip_suffix("__resume") else {
                continue;
            };
            let Some(&constructor_idx) = function_indices.get(base_name) else {
                continue;
            };
            changed |= update_constructor(&mut module.functions[constructor_idx], &slot_plan);
        }

        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

fn has_await_state_writes(func: &MirFunction) -> bool {
    func.blocks.iter().any(|block| {
        block.stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(
                    _,
                    MirRValue::RuntimeCall {
                        func,
                        args,
                        ..
                    }
                ) if func == "talqor_task_set_state"
                    && matches!(args.as_slice(), [_, MirOperand::ConstInt(state)] if *state > 0)
            )
        })
    })
}

fn simplify_no_await_dispatch(func: &mut MirFunction) -> bool {
    let Some(dispatch) = func.blocks.first_mut() else {
        return false;
    };
    if !dispatch.stmts.iter().any(|stmt| {
        matches!(
            stmt,
            MirStmt::Assign(
                _,
                MirRValue::RuntimeCall {
                    func,
                    ..
                }
            ) if func == "talqor_task_get_state"
        )
    }) {
        return false;
    }

    let Some(MirTerminator::Branch { then_block, .. }) = dispatch.terminator.as_ref() else {
        return false;
    };
    let body_entry = *then_block;
    dispatch.stmts.clear();
    dispatch.terminator = Some(MirTerminator::Goto(body_entry));
    true
}

#[derive(Debug, Clone, Copy)]
struct AwaitSite {
    suspend_block: BlockId,
    ready_block: BlockId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum SlotKind {
    I64,
    F64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct SlotKey {
    kind: SlotKind,
    index: i64,
}

#[derive(Debug, Default)]
struct SlotPlan {
    used_i64: BTreeSet<i64>,
    used_f64: BTreeSet<i64>,
    remap_i64: HashMap<i64, i64>,
    remap_f64: HashMap<i64, i64>,
}

impl SlotPlan {
    fn remap_slot(&self, slot: SlotKey) -> Option<i64> {
        match slot.kind {
            SlotKind::I64 => self.remap_i64.get(&slot.index).copied(),
            SlotKind::F64 => self.remap_f64.get(&slot.index).copied(),
        }
    }

    fn uses_slot(&self, slot: SlotKey) -> bool {
        match slot.kind {
            SlotKind::I64 => self.used_i64.contains(&slot.index),
            SlotKind::F64 => self.used_f64.contains(&slot.index),
        }
    }
}

fn narrow_resume_function(
    func: &mut MirFunction,
    await_sites: &[AwaitSite],
    live_after: &[Vec<HashSet<LocalId>>],
) -> (bool, SlotPlan) {
    let mut changed = false;

    for block_idx in 0..func.blocks.len() {
        let original = func.blocks[block_idx].stmts.clone();
        let mut rewritten = Vec::with_capacity(original.len());
        for (stmt_idx, stmt) in original.iter().enumerate() {
            if let Some(dst) = get_local_reload_destination(stmt) {
                if !live_after[block_idx][stmt_idx].contains(&dst) {
                    changed = true;
                    continue;
                }
            }
            rewritten.push(stmt.clone());
        }
        func.blocks[block_idx].stmts = rewritten;
    }

    let reload_slots_by_ready_block: HashMap<BlockId, HashSet<SlotKey>> = await_sites
        .iter()
        .map(|site| {
            (
                site.ready_block,
                collect_ready_block_reload_slots(func, site.ready_block),
            )
        })
        .collect();

    for site in await_sites {
        let original = func.blocks[site.suspend_block as usize].stmts.clone();
        let mut rewritten = Vec::with_capacity(original.len());
        let keep_slots = reload_slots_by_ready_block
            .get(&site.ready_block)
            .cloned()
            .unwrap_or_default();
        for stmt in original {
            let Some(slot) = slot_for_task_local_call(&stmt) else {
                rewritten.push(stmt);
                continue;
            };
            if is_task_set_local_stmt(&stmt) && !keep_slots.contains(&slot) {
                changed = true;
                continue;
            }
            rewritten.push(stmt);
        }
        func.blocks[site.suspend_block as usize].stmts = rewritten;
    }

    let slot_plan = build_slot_plan(func);
    changed |= rewrite_function_slots(func, &slot_plan);
    (changed, slot_plan)
}

fn update_constructor(func: &mut MirFunction, slot_plan: &SlotPlan) -> bool {
    let mut changed = false;

    for block in &mut func.blocks {
        let original = block.stmts.clone();
        let mut rewritten = Vec::with_capacity(original.len());

        for stmt in original {
            if let Some(slot) = slot_for_task_local_call(&stmt) {
                if is_task_set_local_stmt(&stmt) && !slot_plan.uses_slot(slot) {
                    changed = true;
                    continue;
                }
            }

            let updated = rewrite_stmt_slots(stmt, slot_plan, true);
            changed |= updated.1;
            rewritten.push(updated.0);
        }

        block.stmts = rewritten;
    }

    changed
}

fn collect_await_sites(func: &MirFunction) -> Vec<AwaitSite> {
    dispatch_state_resume_blocks(func)
        .into_iter()
        .filter_map(|(state_id, resume_block)| {
            let suspend_block = find_suspend_block(func, state_id)?;
            let ready_block = derive_ready_block(func, resume_block)?;
            Some(AwaitSite {
                suspend_block,
                ready_block,
            })
        })
        .collect()
}

fn dispatch_state_resume_blocks(func: &MirFunction) -> Vec<(i64, BlockId)> {
    let Some(first_block) = func.blocks.first() else {
        return Vec::new();
    };
    let Some(MirTerminator::Branch { else_block, .. }) = first_block.terminator.as_ref() else {
        return Vec::new();
    };

    let mut results = Vec::new();
    let mut next_test = *else_block;
    while let Some(block) = func.blocks.get(next_test as usize) {
        let Some(MirTerminator::Branch {
            cond: MirOperand::Local(cond_local),
            then_block,
            else_block,
        }) = block.terminator.as_ref()
        else {
            break;
        };

        let Some(state_id) = find_state_id_for_cond(&block.stmts, *cond_local) else {
            break;
        };

        results.push((state_id, *then_block));
        next_test = *else_block;
    }

    results
}

fn find_state_id_for_cond(stmts: &[MirStmt], cond_local: LocalId) -> Option<i64> {
    for stmt in stmts.iter().rev() {
        match stmt {
            MirStmt::Assign(
                dst,
                MirRValue::BinaryOp(BinaryOp::Eq, _, MirOperand::ConstInt(state_id), _),
            ) if *dst == cond_local => return Some(*state_id),
            MirStmt::Assign(
                dst,
                MirRValue::BinaryOp(BinaryOp::Eq, MirOperand::ConstInt(state_id), _, _),
            ) if *dst == cond_local => return Some(*state_id),
            _ => {}
        }
    }
    None
}

fn find_suspend_block(func: &MirFunction, state_id: i64) -> Option<BlockId> {
    for block in &func.blocks {
        let pending_return = matches!(
            block.terminator.as_ref(),
            Some(MirTerminator::Return(MirOperand::ConstInt(status)))
                if *status == crate::runtime::TASK_PENDING
        );
        if !pending_return {
            continue;
        }

        if block
            .stmts
            .iter()
            .any(|stmt| is_task_set_state_stmt(stmt, state_id))
        {
            return Some(block.id);
        }
    }
    None
}

fn derive_ready_block(func: &MirFunction, resume_block: BlockId) -> Option<BlockId> {
    let resume = func.blocks.get(resume_block as usize)?;
    let MirTerminator::Branch {
        else_block: not_pending_block,
        ..
    } = resume.terminator.as_ref()?
    else {
        return None;
    };
    let not_pending = func.blocks.get(*not_pending_block as usize)?;
    let MirTerminator::Branch {
        else_block: ready_block,
        ..
    } = not_pending.terminator.as_ref()?
    else {
        return None;
    };
    Some(*ready_block)
}

fn collect_ready_block_reload_slots(func: &MirFunction, block_id: BlockId) -> HashSet<SlotKey> {
    let mut slots = HashSet::new();
    let Some(block) = func.blocks.get(block_id as usize) else {
        return slots;
    };

    let mut after_clear_awaiting = false;
    let mut collecting = false;

    for stmt in &block.stmts {
        if is_clear_awaiting_stmt(stmt) {
            after_clear_awaiting = true;
            continue;
        }
        if !after_clear_awaiting {
            continue;
        }

        if let Some(slot) = slot_for_task_local_call(stmt) {
            if is_task_get_local_stmt(stmt) {
                slots.insert(slot);
                collecting = true;
                continue;
            }
        }

        if collecting {
            break;
        }
    }

    slots
}

fn build_slot_plan(func: &MirFunction) -> SlotPlan {
    let mut used_i64 = BTreeSet::new();
    let mut used_f64 = BTreeSet::new();

    for block in &func.blocks {
        for stmt in &block.stmts {
            let Some(slot) = slot_for_task_local_call(stmt) else {
                continue;
            };
            match slot.kind {
                SlotKind::I64 => {
                    used_i64.insert(slot.index);
                }
                SlotKind::F64 => {
                    used_f64.insert(slot.index);
                }
            }
        }
    }

    let remap_i64 = used_i64
        .iter()
        .enumerate()
        .map(|(new_idx, old_idx)| (*old_idx, new_idx as i64))
        .collect();
    let remap_f64 = used_f64
        .iter()
        .enumerate()
        .map(|(new_idx, old_idx)| (*old_idx, new_idx as i64))
        .collect();

    SlotPlan {
        used_i64,
        used_f64,
        remap_i64,
        remap_f64,
    }
}

fn rewrite_function_slots(func: &mut MirFunction, slot_plan: &SlotPlan) -> bool {
    let mut changed = false;
    for block in &mut func.blocks {
        for stmt in &mut block.stmts {
            let (rewritten, stmt_changed) = rewrite_stmt_slots(stmt.clone(), slot_plan, false);
            if stmt_changed {
                *stmt = rewritten;
                changed = true;
            }
        }
    }
    changed
}

fn rewrite_stmt_slots(
    stmt: MirStmt,
    slot_plan: &SlotPlan,
    rewrite_task_new: bool,
) -> (MirStmt, bool) {
    match stmt {
        MirStmt::Assign(dst, rvalue) => match rvalue {
            MirRValue::RuntimeCall {
                func,
                mut args,
                arg_types,
                ret_ty,
            } => {
                let mut changed = false;

                if rewrite_task_new && func == "talqor_task_new" && args.len() == 3 {
                    if args[1] != MirOperand::ConstInt(slot_plan.used_i64.len() as i64) {
                        args[1] = MirOperand::ConstInt(slot_plan.used_i64.len() as i64);
                        changed = true;
                    }
                    if args[2] != MirOperand::ConstInt(slot_plan.used_f64.len() as i64) {
                        args[2] = MirOperand::ConstInt(slot_plan.used_f64.len() as i64);
                        changed = true;
                    }
                } else if let Some(slot) = slot_for_runtime_call(&func, &args) {
                    if let Some(new_slot) = slot_plan.remap_slot(slot) {
                        if args[1] != MirOperand::ConstInt(new_slot) {
                            args[1] = MirOperand::ConstInt(new_slot);
                            changed = true;
                        }
                    }
                }

                (
                    MirStmt::Assign(
                        dst,
                        MirRValue::RuntimeCall {
                            func,
                            args,
                            arg_types,
                            ret_ty,
                        },
                    ),
                    changed,
                )
            }
            other => (MirStmt::Assign(dst, other), false),
        },
    }
}

fn is_task_set_state_stmt(stmt: &MirStmt, state_id: i64) -> bool {
    matches!(
        stmt,
        MirStmt::Assign(
            _,
            MirRValue::RuntimeCall {
                func,
                args,
                ..
            }
        ) if func == "talqor_task_set_state"
            && matches!(args.as_slice(), [_, MirOperand::ConstInt(value)] if *value == state_id)
    )
}

fn is_clear_awaiting_stmt(stmt: &MirStmt) -> bool {
    matches!(
        stmt,
        MirStmt::Assign(
            _,
            MirRValue::RuntimeCall {
                func,
                args,
                ..
            }
        ) if func == "talqor_task_set_awaiting"
            && matches!(args.as_slice(), [_, MirOperand::ConstInt(0)])
    )
}

fn is_task_set_local_stmt(stmt: &MirStmt) -> bool {
    matches!(
        stmt,
        MirStmt::Assign(
            _,
            MirRValue::RuntimeCall {
                func,
                ..
            }
        ) if func == "talqor_task_set_local_i64" || func == "talqor_task_set_local_f64"
    )
}

fn is_task_get_local_stmt(stmt: &MirStmt) -> bool {
    matches!(
        stmt,
        MirStmt::Assign(
            _,
            MirRValue::RuntimeCall {
                func,
                ..
            }
        ) if func == "talqor_task_get_local_i64" || func == "talqor_task_get_local_f64"
    )
}

fn get_local_reload_destination(stmt: &MirStmt) -> Option<LocalId> {
    match stmt {
        MirStmt::Assign(dst, MirRValue::RuntimeCall { func, .. })
            if func == "talqor_task_get_local_i64" || func == "talqor_task_get_local_f64" =>
        {
            Some(*dst)
        }
        _ => None,
    }
}

fn slot_for_task_local_call(stmt: &MirStmt) -> Option<SlotKey> {
    match stmt {
        MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. }) => {
            slot_for_runtime_call(func, args)
        }
        _ => None,
    }
}

fn slot_for_runtime_call(func: &str, args: &[MirOperand]) -> Option<SlotKey> {
    let kind = match func {
        "talqor_task_set_local_i64" | "talqor_task_get_local_i64" => SlotKind::I64,
        "talqor_task_set_local_f64" | "talqor_task_get_local_f64" => SlotKind::F64,
        _ => return None,
    };
    match args.get(1) {
        Some(MirOperand::ConstInt(slot)) => Some(SlotKey { kind, index: *slot }),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use crate::hir::ModuleResolutionContext;
    use crate::mir::MirBuilder;

    use super::*;
    use crate::mir::opt::{verify_module, OptLevel};

    fn source_to_mir(src: &str) -> MirModule {
        let (program, diag) = crate::parser::parse(src);
        assert!(
            !diag.has_errors(),
            "parse errors: {}",
            diag.format(src, "<test>")
        );
        let hir = crate::hir::HirLowering::new_with_module_resolution_context(
            ModuleResolutionContext::new(None),
        )
        .lower(&program)
        .unwrap_or_else(|d| panic!("HIR errors: {}", d.format(src, "<test>")));
        MirBuilder::lower_module(&hir)
    }

    fn run_async_spill_only(src: &str) -> MirModule {
        let mut mir = source_to_mir(src);
        let pass = AsyncSpillNarrowingPass;
        let mut ctx = PassContext::new(OptLevel::O2);
        let _ = pass.run(&mut mir, &mut ctx);
        verify_module(&mir).expect("async spill narrowing produced invalid MIR");
        mir
    }

    fn count_slot_ops(func: &MirFunction) -> usize {
        func.blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter(|stmt| slot_for_task_local_call(stmt).is_some())
            .count()
    }

    fn count_runtime_calls(func: &MirFunction, callee: &str) -> usize {
        func.blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(
                        _,
                        MirRValue::RuntimeCall {
                            func,
                            ..
                        }
                    ) if func == callee
                )
            })
            .count()
    }

    fn task_new_slot_counts(func: &MirFunction) -> Option<(i64, i64)> {
        func.blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .find_map(|stmt| match stmt {
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. })
                    if func == "talqor_task_new" =>
                {
                    match args.as_slice() {
                        [_, MirOperand::ConstInt(i64_slots), MirOperand::ConstInt(f64_slots)] => {
                            Some((*i64_slots, *f64_slots))
                        }
                        _ => None,
                    }
                }
                _ => None,
            })
    }

    #[test]
    fn async_spill_narrowing_removes_dead_await_slot_traffic() {
        let src = r#"
            async def func leaf(x: Number.int32) -> Number.int32 {
                return x + 1;
            }

            async def func chain() -> Number.int32 {
                let a = await leaf(1);
                let b = await leaf(2);
                return b;
            }
        "#;

        let before = source_to_mir(src);
        let before_resume = before
            .functions
            .iter()
            .find(|func| func.name == "chain__resume")
            .expect("missing resume");
        let after = run_async_spill_only(src);
        let after_resume = after
            .functions
            .iter()
            .find(|func| func.name == "chain__resume")
            .expect("missing optimized resume");
        let constructor = after
            .functions
            .iter()
            .find(|func| func.name == "chain")
            .expect("missing constructor");

        assert!(count_slot_ops(after_resume) < count_slot_ops(before_resume));
        assert_eq!(count_slot_ops(after_resume), 0);
        assert_eq!(task_new_slot_counts(constructor), Some((0, 0)));
    }

    #[test]
    fn async_spill_narrowing_keeps_live_values_across_await() {
        let src = r#"
            async def func leaf(x: Number.int32) -> Number.int32 {
                return x + 1;
            }

            async def func pipeline(a: Number.int32) -> Number.int32 {
                let x = a + 1;
                let y = await leaf(4);
                return y + x;
            }
        "#;

        let after = run_async_spill_only(src);
        let resume = after
            .functions
            .iter()
            .find(|func| func.name == "pipeline__resume")
            .expect("missing optimized resume");
        let constructor = after
            .functions
            .iter()
            .find(|func| func.name == "pipeline")
            .expect("missing constructor");

        assert!(count_slot_ops(resume) >= 2);
        assert_eq!(task_new_slot_counts(constructor), Some((2, 0)));
    }

    #[test]
    fn async_spill_narrowing_handles_branch_await_sites() {
        let src = r#"
            async def func leaf(x: Number.int32) -> Number.int32 {
                return x + 1;
            }

            async def func branchy(flag: Const.bool) -> Number.int32 {
                let seed = 5;
                if (flag) {
                    let out = await leaf(seed);
                    return out;
                }
                return seed;
            }
        "#;

        let before = source_to_mir(src);
        let after = run_async_spill_only(src);
        let before_resume = before
            .functions
            .iter()
            .find(|func| func.name == "branchy__resume")
            .expect("missing resume");
        let after_resume = after
            .functions
            .iter()
            .find(|func| func.name == "branchy__resume")
            .expect("missing optimized resume");

        assert!(count_slot_ops(after_resume) <= count_slot_ops(before_resume));
    }

    #[test]
    fn async_spill_simplifies_no_await_resume_dispatch() {
        let src = r#"
            async def func immediate(x: Number.int32) -> Number.int32 {
                return x + 1;
            }
        "#;

        let after = run_async_spill_only(src);
        let resume = after
            .functions
            .iter()
            .find(|func| func.name == "immediate__resume")
            .expect("missing optimized resume");

        assert_eq!(count_runtime_calls(resume, "talqor_task_get_state"), 0);
        assert!(matches!(
            resume.blocks[0].terminator,
            Some(MirTerminator::Goto(_))
        ));
    }
}
