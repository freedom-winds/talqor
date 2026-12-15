use std::collections::{BTreeSet, HashMap, HashSet};

use crate::ast::BinaryOp;
use crate::mir::{
    BlockId, LocalId, MirFunction, MirModule, MirOperand, MirRValue, MirStmt, MirTerminator,
};

use super::liveness::live_after_each_statement_with_extra_successors;
use super::pass::{MirPass, PassContext, PassResult};

#[derive(Debug, Default)]
pub struct AsyncSpillNarrowingPass;

/// Structural description of the task frame required at reachable suspension
/// points. This deliberately records MIR identities and runtime slot indices;
/// local debug names are never part of the proof.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AsyncFrameLayout {
    pub suspension_points: Vec<AsyncSuspensionFrame>,
    pub i64_slots: usize,
    pub f64_slots: usize,
    pub ptr_slots: usize,
    /// Pointer locals that would have to survive a return to the scheduler.
    /// The current task ABI has no owned pointer slots, so these make direct
    /// coroutine-to-function promotion unsafe.
    pub unsupported_pointer_locals: BTreeSet<LocalId>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AsyncSuspensionFrame {
    pub state: i64,
    pub suspend_block: BlockId,
    pub resume_block: BlockId,
    pub ready_block: BlockId,
    pub slots: Vec<AsyncFrameSlot>,
    pub unsupported_pointer_locals: BTreeSet<LocalId>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AsyncFrameSlot {
    pub kind: AsyncFrameSlotKind,
    pub index: i64,
    pub spilled_local: LocalId,
    pub reloaded_local: LocalId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum AsyncFrameSlotKind {
    I64,
    F64,
    Ptr,
}

impl AsyncFrameLayout {
    pub fn is_direct_promotion_safe(&self) -> bool {
        self.unsupported_pointer_locals.is_empty()
    }

    pub fn live_scalar_values(&self) -> usize {
        self.suspension_points
            .iter()
            .map(|point| point.slots.len())
            .sum()
    }
}

/// Verify and summarize the exact scalar frame traffic of an async resume
/// function. A reload must have a same-kind/same-index spill at its suspension
/// point. Pointer values live across suspension are reported explicitly rather
/// than being silently treated as scalar task slots.
pub fn analyze_async_frame_layout(func: &MirFunction) -> Result<AsyncFrameLayout, String> {
    if !func.is_async_resume {
        return Err("frame layout analysis requires an async resume function".to_string());
    }

    let sites = collect_await_sites(func);
    let mut extra_successors = HashMap::<BlockId, Vec<BlockId>>::new();
    for site in &sites {
        extra_successors
            .entry(site.suspend_block)
            .or_default()
            .push(site.ready_block);
    }
    let live_after = live_after_each_statement_with_extra_successors(func, &extra_successors);
    let mut suspension_points = Vec::with_capacity(sites.len());
    let mut all_pointer_locals = BTreeSet::new();
    let mut used_i64 = BTreeSet::new();
    let mut used_f64 = BTreeSet::new();
    let mut used_ptr = BTreeSet::new();

    for site in sites {
        let spills = collect_suspend_spills(func, site.suspend_block)?;
        let reloads = collect_live_ready_reloads(func, site.ready_block, &live_after)?;
        let mut slots = Vec::with_capacity(reloads.len());
        for (slot, reloaded_local) in reloads {
            let Some(&spilled_local) = spills.get(&slot) else {
                return Err(format!(
                    "async state {} reloads {:?} slot {} in block {} without a matching spill in block {}",
                    site.state, slot.kind, slot.index, site.ready_block, site.suspend_block
                ));
            };
            match slot.kind {
                SlotKind::I64 => {
                    used_i64.insert(slot.index);
                }
                SlotKind::F64 => {
                    used_f64.insert(slot.index);
                }
                SlotKind::Ptr => {
                    used_ptr.insert(slot.index);
                }
            }
            slots.push(AsyncFrameSlot {
                kind: match slot.kind {
                    SlotKind::I64 => AsyncFrameSlotKind::I64,
                    SlotKind::F64 => AsyncFrameSlotKind::F64,
                    SlotKind::Ptr => AsyncFrameSlotKind::Ptr,
                },
                index: slot.index,
                spilled_local,
                reloaded_local,
            });
        }
        slots.sort_by_key(|slot| (slot.kind, slot.index));

        let mut pointer_locals = pointer_locals_live_across_site(func, &site, &extra_successors);
        for slot in &slots {
            if slot.kind == AsyncFrameSlotKind::Ptr {
                pointer_locals.remove(&slot.spilled_local);
                pointer_locals.remove(&slot.reloaded_local);
            }
        }
        all_pointer_locals.extend(pointer_locals.iter().copied());
        suspension_points.push(AsyncSuspensionFrame {
            state: site.state,
            suspend_block: site.suspend_block,
            resume_block: site.resume_block,
            ready_block: site.ready_block,
            slots,
            unsupported_pointer_locals: pointer_locals,
        });
    }

    Ok(AsyncFrameLayout {
        suspension_points,
        i64_slots: used_i64.len(),
        f64_slots: used_f64.len(),
        ptr_slots: used_ptr.len(),
        unsupported_pointer_locals: all_pointer_locals,
    })
}

pub fn verify_async_frame_layout(func: &MirFunction) -> Result<AsyncFrameLayout, String> {
    let layout = analyze_async_frame_layout(func)?;
    if !layout.unsupported_pointer_locals.is_empty() {
        return Err(format!(
            "async frame requires ownership-aware pointer slots for locals {:?}",
            layout.unsupported_pointer_locals
        ));
    }
    Ok(layout)
}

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
    dispatch.stmts.retain(|stmt| {
        matches!(
            stmt,
            MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                if func == "talqor_arc_retain"
        )
    });
    dispatch.terminator = Some(MirTerminator::Goto(body_entry));
    true
}

#[derive(Debug, Clone, Copy)]
struct AwaitSite {
    state: i64,
    suspend_block: BlockId,
    resume_block: BlockId,
    ready_block: BlockId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum SlotKind {
    I64,
    F64,
    Ptr,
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
    used_ptr: BTreeSet<i64>,
    remap_i64: HashMap<i64, i64>,
    remap_f64: HashMap<i64, i64>,
    remap_ptr: HashMap<i64, i64>,
}

impl SlotPlan {
    fn remap_slot(&self, slot: SlotKey) -> Option<i64> {
        match slot.kind {
            SlotKind::I64 => self.remap_i64.get(&slot.index).copied(),
            SlotKind::F64 => self.remap_f64.get(&slot.index).copied(),
            SlotKind::Ptr => self.remap_ptr.get(&slot.index).copied(),
        }
    }

    fn uses_slot(&self, slot: SlotKey) -> bool {
        match slot.kind {
            SlotKind::I64 => self.used_i64.contains(&slot.index),
            SlotKind::F64 => self.used_f64.contains(&slot.index),
            SlotKind::Ptr => self.used_ptr.contains(&slot.index),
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
                state: state_id,
                suspend_block,
                resume_block,
                ready_block,
            })
        })
        .collect()
}

fn collect_suspend_spills(
    func: &MirFunction,
    block_id: BlockId,
) -> Result<HashMap<SlotKey, LocalId>, String> {
    let block = func
        .blocks
        .get(block_id as usize)
        .ok_or_else(|| format!("invalid async suspend block {block_id}"))?;
    let mut spills = HashMap::new();
    let mut seen_slots = HashSet::new();
    for stmt in &block.stmts {
        let MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. }) = stmt else {
            continue;
        };
        let Some(slot) = slot_for_runtime_call(func, args) else {
            continue;
        };
        if !matches!(
            func.as_str(),
            "talqor_task_set_local_i64" | "talqor_task_set_local_f64" | "talqor_task_set_local_ptr"
        ) {
            continue;
        }
        if !seen_slots.insert(slot) {
            return Err(format!(
                "async suspend block {block_id} stores {:?} slot {} more than once",
                slot.kind, slot.index
            ));
        }
        // Constant spills need no source-local ownership/liveness proof.  Keep
        // them out of the structural local map; a live reload will still be
        // rejected below as lacking a matching local spill, while a dead
        // constant spill cannot block an otherwise safe direct promotion.
        let value_index = if slot.kind == SlotKind::Ptr { 3 } else { 2 };
        if let Some(MirOperand::Local(value)) = args.get(value_index) {
            spills.insert(slot, *value);
        }
    }
    Ok(spills)
}

fn collect_live_ready_reloads(
    func: &MirFunction,
    block_id: BlockId,
    live_after: &[Vec<HashSet<LocalId>>],
) -> Result<Vec<(SlotKey, LocalId)>, String> {
    let block = func
        .blocks
        .get(block_id as usize)
        .ok_or_else(|| format!("invalid async ready block {block_id}"))?;
    let mut reloads = Vec::new();
    let mut seen = HashSet::new();
    for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
        let Some(dst) = get_local_reload_destination(stmt) else {
            continue;
        };
        if !live_after
            .get(block_id as usize)
            .and_then(|block_live| block_live.get(stmt_idx))
            .is_some_and(|live| live.contains(&dst))
        {
            continue;
        }
        let Some(slot) = slot_for_task_local_call(stmt) else {
            return Err(format!(
                "async ready block {block_id} contains an untyped task-slot reload"
            ));
        };
        if !seen.insert(slot) {
            return Err(format!(
                "async ready block {block_id} reloads {:?} slot {} more than once",
                slot.kind, slot.index
            ));
        }
        reloads.push((slot, dst));
    }
    Ok(reloads)
}

fn pointer_locals_live_across_site(
    func: &MirFunction,
    site: &AwaitSite,
    extra_successors: &HashMap<BlockId, Vec<BlockId>>,
) -> BTreeSet<LocalId> {
    let liveness =
        super::liveness::analyze_function_liveness_with_extra_successors(func, extra_successors);
    let mut live = liveness
        .live_out
        .get(site.suspend_block as usize)
        .cloned()
        .unwrap_or_default();

    // Locals recreated while polling the child belong to the current resume
    // invocation; they are not values carried by the task frame.
    for block_id in reentry_path_blocks(func, site) {
        if let Some(block) = func.blocks.get(block_id as usize) {
            for stmt in &block.stmts {
                let MirStmt::Assign(dst, _) = stmt;
                live.remove(dst);
            }
        }
    }
    // The sole resume parameter is the task itself and is supplied by the
    // scheduler on every call.
    for local in func.locals.iter().take(func.sig.params.len()) {
        live.remove(&local.id);
    }
    // The child task at this await site is transferred into `self.awaiting`;
    // that dedicated owning edge, not a generic pointer frame slot, carries
    // it across the scheduler return.
    if let Some(block) = func.blocks.get(site.suspend_block as usize) {
        for stmt in &block.stmts {
            if let MirStmt::Assign(
                _,
                MirRValue::RuntimeCall {
                    func: callee, args, ..
                },
            ) = stmt
            {
                if callee == "talqor_task_set_awaiting" {
                    if let [_, MirOperand::Local(child)] = args.as_slice() {
                        live.remove(child);
                    }
                }
            }
        }
    }
    // Polling aliases loaded from the dedicated `awaiting` field are also
    // scheduler/frame-owned borrows, regardless of which await site's CFG
    // re-entry path makes them appear live in the conservative union.
    for block in &func.blocks {
        for stmt in &block.stmts {
            if let MirStmt::Assign(dst, MirRValue::RuntimeCall { func: callee, .. }) = stmt {
                if callee == "talqor_task_get_awaiting" {
                    live.remove(dst);
                }
            }
        }
    }

    live.into_iter()
        .filter(|local| {
            func.locals
                .get(*local as usize)
                .is_some_and(|info| info.ty.is_pointer())
        })
        .collect()
}

fn reentry_path_blocks(func: &MirFunction, site: &AwaitSite) -> Vec<BlockId> {
    let mut blocks = vec![site.resume_block];
    let Some(resume) = func.blocks.get(site.resume_block as usize) else {
        return blocks;
    };
    let Some(MirTerminator::Branch {
        else_block: not_pending,
        ..
    }) = resume.terminator.as_ref()
    else {
        return blocks;
    };
    blocks.push(*not_pending);
    blocks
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
            }
        }
    }

    slots
}

fn build_slot_plan(func: &MirFunction) -> SlotPlan {
    let mut used_i64 = BTreeSet::new();
    let mut used_f64 = BTreeSet::new();
    let mut used_ptr = BTreeSet::new();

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
                SlotKind::Ptr => {
                    used_ptr.insert(slot.index);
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
    let remap_ptr = used_ptr
        .iter()
        .enumerate()
        .map(|(new_idx, old_idx)| (*old_idx, new_idx as i64))
        .collect();

    SlotPlan {
        used_i64,
        used_f64,
        used_ptr,
        remap_i64,
        remap_f64,
        remap_ptr,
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

                if rewrite_task_new
                    && matches!(
                        func.as_str(),
                        "talqor_task_new" | "talqor_task_new_with_ptrs"
                    )
                    && args.len() >= 3
                {
                    if args[1] != MirOperand::ConstInt(slot_plan.used_i64.len() as i64) {
                        args[1] = MirOperand::ConstInt(slot_plan.used_i64.len() as i64);
                        changed = true;
                    }
                    if args[2] != MirOperand::ConstInt(slot_plan.used_f64.len() as i64) {
                        args[2] = MirOperand::ConstInt(slot_plan.used_f64.len() as i64);
                        changed = true;
                    }
                    if func == "talqor_task_new_with_ptrs"
                        && args.get(3)
                            != Some(&MirOperand::ConstInt(slot_plan.used_ptr.len() as i64))
                    {
                        args[3] = MirOperand::ConstInt(slot_plan.used_ptr.len() as i64);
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
        ) if matches!(func.as_str(),
            "talqor_task_set_local_i64" | "talqor_task_set_local_f64" | "talqor_task_set_local_ptr")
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
        ) if matches!(func.as_str(),
            "talqor_task_get_local_i64" | "talqor_task_get_local_f64" | "talqor_task_get_local_ptr")
    )
}

fn get_local_reload_destination(stmt: &MirStmt) -> Option<LocalId> {
    match stmt {
        MirStmt::Assign(dst, MirRValue::RuntimeCall { func, .. })
            if matches!(
                func.as_str(),
                "talqor_task_get_local_i64"
                    | "talqor_task_get_local_f64"
                    | "talqor_task_get_local_ptr"
            ) =>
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
        "talqor_task_set_local_ptr" | "talqor_task_get_local_ptr" => SlotKind::Ptr,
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

    fn task_new_slot_counts(func: &MirFunction) -> Option<(i64, i64, i64)> {
        func.blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .find_map(|stmt| match stmt {
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. })
                    if func == "talqor_task_new_with_ptrs" =>
                {
                    match args.as_slice() {
                        [
                            _,
                            MirOperand::ConstInt(i64_slots),
                            MirOperand::ConstInt(f64_slots),
                            MirOperand::ConstInt(ptr_slots),
                        ] => Some((*i64_slots, *f64_slots, *ptr_slots)),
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
        assert_eq!(task_new_slot_counts(constructor), Some((0, 0, 0)));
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
        assert_eq!(task_new_slot_counts(constructor), Some((2, 0, 0)));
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

    #[test]
    fn frame_layout_reports_only_live_scalar_slots() {
        let src = r#"
            async def func leaf(x: Number.int32) -> Number.int32 {
                return x + 1;
            }

            async def func pipeline(a: Number.int32) -> Number.int32 {
                let dead = a + 10;
                let live = a + 1;
                let value = await leaf(4);
                return value + live;
            }
        "#;
        let mir = run_async_spill_only(src);
        let resume = mir
            .functions
            .iter()
            .find(|func| func.name == "pipeline__resume")
            .expect("missing optimized resume");
        let layout = verify_async_frame_layout(resume).expect("valid scalar frame layout");

        assert_eq!(layout.suspension_points.len(), 1);
        assert_eq!(layout.i64_slots, 1);
        assert_eq!(layout.f64_slots, 0);
        assert_eq!(layout.live_scalar_values(), 1);
        assert!(layout.unsupported_pointer_locals.is_empty());
    }

    #[test]
    fn frame_verifier_accepts_owned_pointer_slot_live_across_await() {
        let src = r#"
            async def func leaf(x: Number.int32) -> Number.int32 {
                return x + 1;
            }

            async def func keep_text(text: Character.string) -> Number.int32 {
                let value = await leaf(4);
                return value + len(text);
            }
        "#;
        let mir = source_to_mir(src);
        let resume = mir
            .functions
            .iter()
            .find(|func| func.name == "keep_text__resume")
            .expect("missing resume");
        let layout = analyze_async_frame_layout(resume).expect("layout analysis failed");

        assert!(layout.is_direct_promotion_safe(), "{layout:?}");
        assert_eq!(layout.ptr_slots, 1);
        assert!(layout.unsupported_pointer_locals.is_empty());
        verify_async_frame_layout(resume).expect("ownership-aware pointer frame must verify");
    }
}
