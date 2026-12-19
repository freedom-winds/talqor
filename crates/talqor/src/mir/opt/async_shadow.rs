use std::collections::{HashMap, HashSet, VecDeque};

use crate::hir::TyKind;
use crate::mir::{
    BlockId, LocalId, MirBlock, MirFuncSig, MirFunction, MirLocal, MirModule, MirOperand,
    MirRValue, MirStmt, MirTerminator,
};

use super::async_ready::{
    analyze_async_readiness, timer_call_is_proven_ready_at, AsyncReadinessClass,
};
use super::async_spill::verify_async_frame_layout;
use super::intrinsic::MirRuntimeIntrinsic;
use super::pass::{MirPass, PassContext, PassResult};

#[derive(Debug, Default)]
pub struct AsyncShadowRewritePass;

#[derive(Debug, Clone)]
enum LenPiece {
    Const(i64),
    Int(MirOperand),
}

#[derive(Debug, Clone)]
struct ShadowInfo {
    name: String,
    ret_ty: TyKind,
    function: MirFunction,
}

#[derive(Debug, Clone)]
struct LenShadowInfo {
    pieces: Vec<LenPiece>,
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

impl MirPass for AsyncShadowRewritePass {
    fn name(&self) -> &'static str {
        "async_shadow_rewrite"
    }

    fn run(&self, module: &mut MirModule, _ctx: &mut PassContext) -> PassResult {
        let function_indices: HashMap<String, usize> = module
            .functions
            .iter()
            .enumerate()
            .map(|(idx, func)| (func.name.clone(), idx))
            .collect();
        let mut known_shadow_names: HashSet<String> = module
            .functions
            .iter()
            .map(|func| func.name.clone())
            .collect();

        let mut shadow_map = HashMap::<String, ShadowInfo>::new();
        let mut new_shadows = Vec::new();
        let mut generated_bases = HashSet::<String>::new();

        loop {
            let mut generated_this_round = false;
            for (resume_idx, resume) in module.functions.iter().enumerate() {
                if !resume.is_async_resume {
                    continue;
                }
                let Some(base_name) = resume.name.strip_suffix("__resume") else {
                    continue;
                };
                if generated_bases.contains(base_name) {
                    continue;
                }
                let shadow_name = format!("{base_name}__sync_shadow");
                if known_shadow_names.contains(&shadow_name) {
                    continue;
                }
                let Some(&constructor_idx) = function_indices.get(base_name) else {
                    continue;
                };
                let constructor = &module.functions[constructor_idx];
                let resume = &module.functions[resume_idx];
                let Some(shadow) =
                    build_sync_shadow(constructor, resume, &shadow_name, &shadow_map)
                else {
                    continue;
                };
                shadow_map.insert(
                    base_name.to_string(),
                    ShadowInfo {
                        name: shadow.name.clone(),
                        ret_ty: shadow.sig.return_ty.clone(),
                        function: shadow.clone(),
                    },
                );
                known_shadow_names.insert(shadow.name.clone());
                generated_bases.insert(base_name.to_string());
                new_shadows.push(shadow);
                generated_this_round = true;
            }
            if !generated_this_round {
                break;
            }
        }

        let len_shadow_map = build_string_len_shadow_templates(&module, &function_indices);

        if shadow_map.is_empty() && len_shadow_map.is_empty() {
            return PassResult::unchanged();
        }

        let mut changed = !new_shadows.is_empty();
        module.functions.extend(new_shadows);

        for func in &mut module.functions {
            if func.is_async_resume || func.name.ends_with("__sync_shadow") {
                continue;
            }
            changed |= rewrite_ready_run_task_len_calls(func, &len_shadow_map);
            changed |= rewrite_ready_run_task_calls(func, &shadow_map);
        }

        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

fn build_sync_shadow(
    constructor: &MirFunction,
    resume: &MirFunction,
    shadow_name: &str,
    shadow_map: &HashMap<String, ShadowInfo>,
) -> Option<MirFunction> {
    if constructor.sig.return_ty != TyKind::Task {
        return None;
    }
    let readiness = analyze_async_readiness(resume);
    let result = match readiness.class {
        AsyncReadinessClass::ReadyImmediatePure
        | AsyncReadinessClass::ReadyImmediateSideEffectful => {
            build_ready_immediate_shadow(constructor, resume, shadow_name)
        }
        AsyncReadinessClass::SingleAwaitLinear | AsyncReadinessClass::MultiAwaitLinear => {
            build_linear_await_shadow(constructor, resume, shadow_name, shadow_map)
        }
        _ => None,
    };
    result
}

fn build_string_len_shadow_templates(
    module: &MirModule,
    function_indices: &HashMap<String, usize>,
) -> HashMap<String, LenShadowInfo> {
    let mut templates = HashMap::new();
    for resume in &module.functions {
        if !resume.is_async_resume {
            continue;
        }
        let Some(base_name) = resume.name.strip_suffix("__resume") else {
            continue;
        };
        let Some(&constructor_idx) = function_indices.get(base_name) else {
            continue;
        };
        let constructor = &module.functions[constructor_idx];
        let Some(template) = build_ready_string_len_template(constructor, resume) else {
            continue;
        };
        templates.insert(base_name.to_string(), template);
    }
    templates
}

fn build_ready_string_len_template(
    constructor: &MirFunction,
    resume: &MirFunction,
) -> Option<LenShadowInfo> {
    if constructor.sig.return_ty != TyKind::Task {
        return None;
    }

    let slot_values = constructor_slot_values(constructor)?;
    let body_entry = async_body_entry(resume)?;
    let block = resume.blocks.get(body_entry as usize)?;

    let mut env = HashMap::<LocalId, MirOperand>::new();
    let mut builders = HashMap::<LocalId, Vec<LenPiece>>::new();
    let mut finishes = HashMap::<LocalId, Vec<LenPiece>>::new();
    let mut result = None::<Vec<LenPiece>>;

    for stmt in &block.stmts {
        let MirStmt::Assign(dst, rvalue) = stmt;
        match rvalue {
            MirRValue::RuntimeCall { func, args, .. } => {
                if let Some(slot) = task_get_local_slot(func, args) {
                    let value = slot_values.get(&slot)?.clone();
                    env.insert(*dst, value);
                    continue;
                }

                if func == MirRuntimeIntrinsic::StringBuilderNew.runtime_name() {
                    builders.insert(*dst, Vec::new());
                    continue;
                }

                if func == MirRuntimeIntrinsic::StringBuilderAppendInt.runtime_name() {
                    let [MirOperand::Local(builder), value] = args.as_slice() else {
                        return None;
                    };
                    if *dst != *builder {
                        return None;
                    }
                    let value = remap_len_operand(value, &env)?;
                    builders.get_mut(builder)?.push(LenPiece::Int(value));
                    continue;
                }

                if func == MirRuntimeIntrinsic::StringBuilderFinish.runtime_name() {
                    let [MirOperand::Local(builder)] = args.as_slice() else {
                        return None;
                    };
                    let pieces = builders.get(builder)?.clone();
                    finishes.insert(*dst, pieces);
                    continue;
                }

                if let Some(value) = string_task_result_value(func, args) {
                    let MirOperand::Local(local) = value else {
                        return None;
                    };
                    if result.replace(finishes.get(local)?.clone()).is_some() {
                        return None;
                    }
                    continue;
                }

                return None;
            }
            MirRValue::StringBuilderAppendLiteral { builder, text } => {
                let MirOperand::Local(builder) = builder else {
                    return None;
                };
                if *dst != *builder {
                    return None;
                }
                builders
                    .get_mut(builder)?
                    .push(LenPiece::Const(text.len() as i64));
            }
            _ => return None,
        }
    }

    match block.terminator.as_ref()? {
        MirTerminator::Return(MirOperand::ConstInt(status))
            if *status == crate::runtime::TASK_READY => {}
        _ => return None,
    }

    result.map(|pieces| LenShadowInfo { pieces })
}

fn remap_len_operand(
    operand: &MirOperand,
    env: &HashMap<LocalId, MirOperand>,
) -> Option<MirOperand> {
    match operand {
        MirOperand::Local(local) => env.get(local).cloned(),
        MirOperand::ConstInt(_) => Some(operand.clone()),
        MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => None,
    }
}

fn string_task_result_value<'a>(func: &str, args: &'a [MirOperand]) -> Option<&'a MirOperand> {
    if func != "talqor_task_set_result_i64" {
        return None;
    }
    let [_, MirOperand::ConstInt(tag), value] = args else {
        return None;
    };
    (*tag == crate::runtime::TAG_STRING).then_some(value)
}

fn build_ready_immediate_shadow(
    constructor: &MirFunction,
    resume: &MirFunction,
    shadow_name: &str,
) -> Option<MirFunction> {
    let body_entry = async_body_entry(resume)?;
    let reachable = reachable_blocks(resume, body_entry)?;
    let assignment_counts = assignment_counts(resume, &reachable);
    let slot_values = constructor_slot_values(constructor)?;
    let (slot_replacements, ptr_slot_copies, retained_ptr_params) = collect_slot_replacements(
        constructor,
        resume,
        body_entry,
        &reachable,
        &assignment_counts,
        &slot_values,
    )?;

    let (mut locals, local_map) = shadow_locals(constructor, resume);
    let mut moved_locals = remap_moved_locals(resume, &local_map);
    for (param_idx, param_ty) in constructor.sig.params.iter().enumerate() {
        let param_id = param_idx as LocalId;
        if param_ty.is_pointer() && !retained_ptr_params.contains(&param_id) {
            moved_locals.insert(param_id);
        }
    }

    let mut reachable_sorted = reachable.into_iter().collect::<Vec<_>>();
    reachable_sorted.sort_unstable();
    let block_map: HashMap<BlockId, BlockId> = reachable_sorted
        .iter()
        .enumerate()
        .map(|(new_id, old_id)| (*old_id, new_id as BlockId))
        .collect();

    let mut return_ty = None::<TyKind>;
    let mut blocks = Vec::new();
    for old_id in &reachable_sorted {
        let old_block = resume.blocks.get(*old_id as usize)?;
        let new_block = transform_shadow_block(
            old_block,
            &block_map,
            &local_map,
            &slot_replacements,
            &ptr_slot_copies,
            &mut return_ty,
        )?;
        blocks.push(new_block);
    }

    let return_ty = return_ty.unwrap_or(TyKind::Int64);
    reconcile_shadow_moved_locals(
        constructor.sig.params.len(),
        &locals,
        &blocks,
        &mut moved_locals,
    );
    if blocks.len() == 1 {
        mark_released_unreassigned_locals_moved(&blocks[0].stmts, &mut moved_locals);
    }
    if return_ty.is_pointer() {
        ensure_owned_pointer_returns(&mut locals, &mut blocks, &return_ty, &moved_locals);
    }
    Some(MirFunction {
        name: shadow_name.to_string(),
        sig: MirFuncSig {
            params: constructor.sig.params.clone(),
            return_ty,
        },
        locals,
        blocks,
        is_closure_body: false,
        is_async_resume: false,
        moved_locals,
    })
}

fn build_linear_await_shadow(
    constructor: &MirFunction,
    resume: &MirFunction,
    shadow_name: &str,
    shadow_map: &HashMap<String, ShadowInfo>,
) -> Option<MirFunction> {
    // The scalar task-frame ABI cannot preserve owned pointer values across a
    // scheduler return. Refuse direct promotion until such values have an
    // ownership-aware frame representation.
    verify_async_frame_layout(resume).ok()?;
    let mut slot_values = constructor_slot_values(constructor)?;
    let await_sites = linear_await_sites(resume)?;
    let (mut locals, local_map) = shadow_locals(constructor, resume);
    let mut moved_locals = remap_moved_locals(resume, &local_map);
    let reassigned_ptr_locals = reassigned_pointer_reload_locals(resume);
    let mut owned_ptr_slots = HashMap::<SlotKey, LocalId>::new();
    let mut slot_reload_targets = HashMap::<SlotKey, LocalId>::new();
    let mut retained_ptr_params = HashSet::<LocalId>::new();
    let mut block = async_body_entry(resume)?;
    let mut stmts = Vec::<MirStmt>::new();
    let mut env = HashMap::<LocalId, MirOperand>::new();
    let mut task_results = HashMap::<LocalId, MirOperand>::new();
    let mut current_awaiting = None::<LocalId>;
    let mut return_ty = None::<TyKind>;

    for _ in 0..resume.blocks.len().saturating_mul(2).max(1) {
        let old_block = resume.blocks.get(block as usize)?;
        let mut pending_state = None::<i64>;
        let mut pending_return = None::<MirOperand>;

        let mut stmt_idx = 0usize;
        while stmt_idx < old_block.stmts.len() {
            let MirStmt::Assign(dst, rvalue) = &old_block.stmts[stmt_idx];
            match rvalue {
                MirRValue::RuntimeCall { func, args, .. } => {
                    if timer_call_is_proven_ready_at(resume, block as usize, stmt_idx, func, args) {
                        // `timer_sleep(ms <= 0)` is semantically an already
                        // ready task.  Represent its no-value result directly;
                        // the surrounding await bookkeeping is consumed below.
                        task_results.insert(*dst, MirOperand::ConstInt(0));
                        stmt_idx += 1;
                        continue;
                    }
                    if let Some(slot) = task_get_local_slot(func, args) {
                        if slot.kind != SlotKind::Ptr {
                            let value = slot_values.get(&slot)?.clone();
                            env.insert(*dst, value);
                            stmt_idx += 1;
                            continue;
                        }

                        // Every pointer frame reload in `resume` must be paired
                        // with an immediate `talqor_arc_retain(tag, Local(dst))`.
                        let Some(MirStmt::Assign(
                            retain_dst,
                            MirRValue::RuntimeCall {
                                func: next_fn,
                                args: next_args,
                                ..
                            },
                        )) = old_block.stmts.get(stmt_idx + 1)
                        else {
                            return None;
                        };
                        if next_fn != "talqor_arc_retain"
                            || !matches!(
                                next_args.as_slice(),
                                [MirOperand::ConstInt(_), MirOperand::Local(retained)]
                                    if *retained == *dst
                            )
                        {
                            return None;
                        }

                        if *slot_reload_targets.entry(slot).or_insert(*dst) != *dst {
                            return None;
                        }

                        if let Some(&owner_local) = owned_ptr_slots.get(&slot) {
                            if slot_values.get(&slot) != Some(&MirOperand::Local(owner_local))
                                || moved_locals.contains(&owner_local)
                            {
                                return None;
                            }
                            // The shadow local already holds a +1 owned reference
                            // across the elided suspension point; strip both the
                            // slot reload and its paired retain so exit cleanup
                            // stays 1-to-1 balanced.
                            env.insert(*dst, MirOperand::Local(owner_local));
                            env.insert(*retain_dst, MirOperand::ConstInt(0));
                            stmt_idx += 2;
                            continue;
                        }

                        // First-entry reload of a pointer parameter from constructor.
                        let Some(MirOperand::Local(param_id)) = slot_values.get(&slot).cloned()
                        else {
                            return None;
                        };
                        if (param_id as usize) >= constructor.sig.params.len() {
                            return None;
                        }
                        if !reassigned_ptr_locals.contains(dst) {
                            if !retained_ptr_params.insert(param_id) {
                                return None;
                            }
                            env.insert(*dst, MirOperand::Local(param_id));
                            owned_ptr_slots.insert(slot, param_id);
                        } else {
                            let new_dst = *local_map.get(dst)?;
                            if moved_locals.contains(&new_dst) {
                                return None;
                            }
                            stmts.push(MirStmt::Assign(
                                new_dst,
                                MirRValue::Use(MirOperand::Local(param_id)),
                            ));
                            env.insert(*dst, MirOperand::Local(new_dst));
                            slot_values.insert(slot, MirOperand::Local(new_dst));
                            owned_ptr_slots.insert(slot, new_dst);
                        }
                        stmt_idx += 1;
                        continue;
                    }
                    if let Some((kind, slot, ptr_tag, value)) = task_set_local_value(func, args) {
                        let value = remap_linear_operand(value, &local_map, &env)?;
                        let key = SlotKey { kind, index: slot };
                        if kind == SlotKind::Ptr {
                            let MirOperand::Local(ptr_local) = value else {
                                return None;
                            };
                            let slot_ty = task_result_type_from_tag(ptr_tag?)?;
                            if !locals
                                .get(ptr_local as usize)
                                .is_some_and(|local| same_pointer_rep(&local.ty, &slot_ty))
                            {
                                return None;
                            }
                            if moved_locals.contains(&ptr_local) {
                                // Copy propagation + DCE before shadow lowering can fold
                                // `named = Use(_t_alloc); task_set_local_ptr(slot, named)`
                                // directly into `task_set_local_ptr(slot, _t_alloc)`.
                                // Materialize the move into the slot's canonical owning
                                // shadow local so 1-to-1 ARC ownership is preserved.
                                let ptr_local_ty = locals[ptr_local as usize].ty.clone();
                                let owner = if let Some(&existing) = owned_ptr_slots.get(&key) {
                                    if !locals
                                        .get(existing as usize)
                                        .is_some_and(|local| {
                                            same_pointer_rep(&local.ty, &ptr_local_ty)
                                        })
                                    {
                                        return None;
                                    }
                                    existing
                                } else {
                                    let fresh = push_shadow_local(
                                        &mut locals,
                                        "__async_ptr_slot",
                                        ptr_local_ty,
                                    );
                                    owned_ptr_slots.insert(key, fresh);
                                    fresh
                                };
                                stmts.push(MirStmt::Assign(
                                    owner,
                                    MirRValue::Use(MirOperand::Local(ptr_local)),
                                ));
                                slot_values.insert(key, MirOperand::Local(owner));
                                stmt_idx += 1;
                                continue;
                            }
                            if let Some(&existing_owner) = owned_ptr_slots.get(&key) {
                                if existing_owner != ptr_local {
                                    return None;
                                }
                            }
                            owned_ptr_slots.insert(key, ptr_local);
                        }
                        slot_values.insert(key, value);
                        stmt_idx += 1;
                        continue;
                    }
                    if let Some((result_ty, value)) = task_set_result_value(func, args) {
                        update_return_ty(&mut return_ty, result_ty)?;
                        pending_return = Some(remap_linear_operand(value, &local_map, &env)?);
                        stmt_idx += 1;
                        continue;
                    }
                    if func == "talqor_task_set_state" {
                        let [_, MirOperand::ConstInt(state)] = args.as_slice() else {
                            return None;
                        };
                        pending_state = Some(*state);
                        stmt_idx += 1;
                        continue;
                    }
                    if func == "talqor_task_set_awaiting" {
                        match args.as_slice() {
                            [_, MirOperand::Local(task)] => current_awaiting = Some(*task),
                            [_, MirOperand::ConstInt(0)] => current_awaiting = None,
                            _ => return None,
                        }
                        stmt_idx += 1;
                        continue;
                    }
                    if func == "talqor_task_get_awaiting" {
                        let task = current_awaiting?;
                        let value = task_results.get(&task)?.clone();
                        task_results.insert(*dst, value);
                        stmt_idx += 1;
                        continue;
                    }
                    if matches!(
                        func.as_str(),
                        "talqor_task_get_result_i64" | "talqor_task_get_result_f64"
                    ) {
                        let [MirOperand::Local(task)] = args.as_slice() else {
                            return None;
                        };
                        let value = task_results.get(task)?.clone();
                        if let MirOperand::Local(res_local) = value {
                            if resume.moved_locals.contains(dst)
                                && locals
                                    .get(res_local as usize)
                                    .is_some_and(|local| local.ty.is_pointer())
                            {
                                moved_locals.insert(res_local);
                            }
                        }
                        env.insert(*dst, value);
                        stmt_idx += 1;
                        continue;
                    }
                    if matches!(
                        func.as_str(),
                        "talqor_task_note_await_ready"
                            | "talqor_task_note_await_pending"
                            | "talqor_task_note_await_error"
                            | "talqor_task_poll"
                            | "talqor_task_propagate_error"
                    ) {
                        stmt_idx += 1;
                        continue;
                    }
                    if func.starts_with("talqor_task_") || func.starts_with("talqor_timer_") {
                        return None;
                    }
                    let new_dst = *local_map.get(dst)?;
                    let new_rvalue = remap_linear_rvalue(rvalue, &local_map, &env)?;
                    stmts.push(MirStmt::Assign(new_dst, new_rvalue));
                    env.insert(*dst, MirOperand::Local(new_dst));
                }
                MirRValue::Call {
                    func,
                    args,
                    ret_ty: TyKind::Task,
                } => {
                    let child = shadow_map.get(func)?;
                    push_shadow_marker(&mut locals, &mut stmts);
                    let result_local =
                        push_shadow_local(&mut locals, "__async_await", child.ret_ty.clone());
                    stmts.push(MirStmt::Assign(
                        result_local,
                        MirRValue::Call {
                            func: child.name.clone(),
                            args: remap_linear_operands(args, &local_map, &env)?,
                            ret_ty: child.ret_ty.clone(),
                        },
                    ));
                    task_results.insert(*dst, MirOperand::Local(result_local));
                }
                _ => {
                    let new_dst = *local_map.get(dst)?;
                    let new_rvalue = remap_linear_rvalue(rvalue, &local_map, &env)?;
                    stmts.push(MirStmt::Assign(new_dst, new_rvalue));
                    env.insert(*dst, MirOperand::Local(new_dst));
                }
            }
            stmt_idx += 1;
        }

        match old_block.terminator.as_ref()? {
            MirTerminator::Return(MirOperand::ConstInt(status))
                if *status == crate::runtime::TASK_PENDING =>
            {
                let state = pending_state?;
                let site = await_sites.get(&state)?;
                let task = current_awaiting?;
                let value = task_results.get(&task)?.clone();
                task_results.insert(site.awaiting_local, value);
                block = site.ready_block;
            }
            MirTerminator::Return(MirOperand::ConstInt(status))
                if *status == crate::runtime::TASK_READY =>
            {
                let value = pending_return.unwrap_or(MirOperand::ConstInt(0));
                let return_ty = return_ty.unwrap_or(TyKind::Int64);
                for (param_idx, param_ty) in constructor.sig.params.iter().enumerate() {
                    let param_id = param_idx as LocalId;
                    if param_ty.is_pointer() && !retained_ptr_params.contains(&param_id) {
                        moved_locals.insert(param_id);
                    }
                }
                let mut blocks = vec![MirBlock {
                    id: 0,
                    stmts,
                    terminator: Some(MirTerminator::Return(value)),
                }];
                reconcile_shadow_moved_locals(
                    constructor.sig.params.len(),
                    &locals,
                    &blocks,
                    &mut moved_locals,
                );
                mark_released_unreassigned_locals_moved(&blocks[0].stmts, &mut moved_locals);
                if return_ty.is_pointer() {
                    ensure_owned_pointer_returns(
                        &mut locals,
                        &mut blocks,
                        &return_ty,
                        &moved_locals,
                    );
                }
                return Some(MirFunction {
                    name: shadow_name.to_string(),
                    sig: MirFuncSig {
                        params: constructor.sig.params.clone(),
                        return_ty,
                    },
                    locals,
                    blocks,
                    is_closure_body: false,
                    is_async_resume: false,
                    moved_locals,
                });
            }
            MirTerminator::Goto(target) => block = *target,
            MirTerminator::Return(_) | MirTerminator::ReturnVoid | MirTerminator::Branch { .. } => {
                return None;
            }
        }
    }

    None
}

fn remap_moved_locals(
    resume: &MirFunction,
    local_map: &HashMap<LocalId, LocalId>,
) -> HashSet<LocalId> {
    resume
        .moved_locals
        .iter()
        .filter_map(|old_id| local_map.get(old_id).copied())
        .collect()
}

/// Remove non-parameter locals from `moved_locals` when earlier copy-prop + DCE
/// already eliminated their `owner = Use(Local(temp))` transfer (so `temp`
/// itself remains the sole owner of its +1 allocation in `shadow`).
fn reconcile_shadow_moved_locals(
    num_params: usize,
    locals: &[MirLocal],
    blocks: &[MirBlock],
    moved_locals: &mut HashSet<LocalId>,
) {
    let mut transferred = HashSet::<LocalId>::new();
    for block in blocks {
        for stmt in &block.stmts {
            match stmt {
                MirStmt::Assign(dst, MirRValue::Use(MirOperand::Local(src))) if *dst != *src => {
                    transferred.insert(*src);
                }
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. })
                    if func == "talqor_iter_from_list" =>
                {
                    if let [MirOperand::Local(src)] = args.as_slice() {
                        transferred.insert(*src);
                    }
                }
                MirStmt::Assign(dst, MirRValue::RuntimeCall { func, .. })
                    if func == "talqor_task_get_awaiting" =>
                {
                    transferred.insert(*dst);
                }
                _ => {}
            }
        }
    }
    moved_locals.retain(|&local_id| {
        (local_id as usize) < num_params
            || !locals
                .get(local_id as usize)
                .is_some_and(|local| local.ty.is_pointer())
            || transferred.contains(&local_id)
    });
}

/// In a single-block linear shadow, if `talqor_arc_release` explicitly released
/// a local before a reassignment whose `dst = Use(new_tmp)` was subsequently
/// eliminated by copy-prop + DCE, suppress exit cleanup on that already-released
/// local so it is not double-freed.
fn mark_released_unreassigned_locals_moved(
    stmts: &[MirStmt],
    moved_locals: &mut HashSet<LocalId>,
) {
    let mut released_since_last_assign = HashSet::<LocalId>::new();
    for stmt in stmts {
        let MirStmt::Assign(dst, rvalue) = stmt;
        if let MirRValue::RuntimeCall { func, args, .. } = rvalue {
            if func == "talqor_arc_release" {
                if let [MirOperand::ConstInt(_), MirOperand::Local(released)] = args.as_slice() {
                    released_since_last_assign.insert(*released);
                }
            }
        }
        released_since_last_assign.remove(dst);
    }
    moved_locals.extend(released_since_last_assign);
}

fn reassigned_pointer_reload_locals(resume: &MirFunction) -> HashSet<LocalId> {
    let mut total_assigns = HashMap::<LocalId, usize>::new();
    let mut ptr_reloads = HashMap::<LocalId, usize>::new();
    for block in &resume.blocks {
        for MirStmt::Assign(dst, rvalue) in &block.stmts {
            *total_assigns.entry(*dst).or_insert(0) += 1;
            if let MirRValue::RuntimeCall { func, args, .. } = rvalue {
                if task_get_local_slot(func, args).is_some_and(|slot| slot.kind == SlotKind::Ptr) {
                    *ptr_reloads.entry(*dst).or_insert(0) += 1;
                }
            }
        }
    }
    ptr_reloads
        .into_iter()
        .filter_map(|(local, reloads)| {
            (reloads > 0 && total_assigns.get(&local).copied().unwrap_or(0) > reloads)
                .then_some(local)
        })
        .collect()
}

fn ensure_owned_pointer_returns(
    locals: &mut Vec<MirLocal>,
    blocks: &mut [MirBlock],
    return_ty: &TyKind,
    moved_locals: &HashSet<LocalId>,
) {
    for block in blocks {
        let Some(MirTerminator::Return(MirOperand::Local(ret_local))) = block.terminator else {
            continue;
        };
        if !moved_locals.contains(&ret_local) {
            continue;
        }
        let retain_tmp = push_shadow_local(locals, "__async_ret_retain", TyKind::Int64);
        block.stmts.push(MirStmt::Assign(
            retain_tmp,
            MirRValue::RuntimeCall {
                func: "talqor_arc_retain".to_string(),
                args: vec![
                    MirOperand::ConstInt(return_ty.tag()),
                    MirOperand::Local(ret_local),
                ],
                arg_types: vec![TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Void,
            },
        ));
        let owned_ret = push_shadow_local(locals, "__async_ret_owned", return_ty.clone());
        block.stmts.push(MirStmt::Assign(
            owned_ret,
            MirRValue::Use(MirOperand::Local(ret_local)),
        ));
        block.terminator = Some(MirTerminator::Return(MirOperand::Local(owned_ret)));
    }
}

#[derive(Debug, Clone, Copy)]
struct LinearAwaitSite {
    ready_block: BlockId,
    awaiting_local: LocalId,
}

fn linear_await_sites(func: &MirFunction) -> Option<HashMap<i64, LinearAwaitSite>> {
    let mut sites = HashMap::new();
    for (state, resume_block) in dispatch_state_resume_blocks(func)? {
        let ready_block = derive_ready_block(func, resume_block)?;
        let awaiting_local = awaiting_local_in_resume_block(func, resume_block)?;
        sites.insert(
            state,
            LinearAwaitSite {
                ready_block,
                awaiting_local,
            },
        );
    }
    if sites.is_empty() {
        None
    } else {
        Some(sites)
    }
}

fn dispatch_state_resume_blocks(func: &MirFunction) -> Option<Vec<(i64, BlockId)>> {
    let first_block = func.blocks.first()?;
    let MirTerminator::Branch { else_block, .. } = first_block.terminator.as_ref()? else {
        return None;
    };

    let mut results = Vec::new();
    let mut next_test = *else_block;
    while let Some(block) = func.blocks.get(next_test as usize) {
        let MirTerminator::Branch {
            cond: MirOperand::Local(cond_local),
            then_block,
            else_block,
        } = block.terminator.as_ref()?
        else {
            break;
        };
        let state_id = find_state_id_for_cond(&block.stmts, *cond_local)?;
        results.push((state_id, *then_block));
        next_test = *else_block;
    }
    Some(results)
}

fn find_state_id_for_cond(stmts: &[MirStmt], cond_local: LocalId) -> Option<i64> {
    for stmt in stmts.iter().rev() {
        match stmt {
            MirStmt::Assign(
                dst,
                MirRValue::BinaryOp(crate::ast::BinaryOp::Eq, _, MirOperand::ConstInt(state), _),
            ) if *dst == cond_local => return Some(*state),
            MirStmt::Assign(
                dst,
                MirRValue::BinaryOp(crate::ast::BinaryOp::Eq, MirOperand::ConstInt(state), _, _),
            ) if *dst == cond_local => return Some(*state),
            _ => {}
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

fn awaiting_local_in_resume_block(func: &MirFunction, resume_block: BlockId) -> Option<LocalId> {
    let block = func.blocks.get(resume_block as usize)?;
    block.stmts.iter().find_map(|stmt| match stmt {
        MirStmt::Assign(dst, MirRValue::RuntimeCall { func, .. })
            if func == "talqor_task_get_awaiting" =>
        {
            Some(*dst)
        }
        _ => None,
    })
}

fn shadow_locals(
    constructor: &MirFunction,
    resume: &MirFunction,
) -> (Vec<MirLocal>, HashMap<LocalId, LocalId>) {
    let mut locals = Vec::new();
    for (idx, ty) in constructor.sig.params.iter().cloned().enumerate() {
        let name = constructor
            .locals
            .get(idx)
            .map(|local| local.name.clone())
            .unwrap_or_else(|| format!("arg{idx}"));
        locals.push(MirLocal {
            id: idx as LocalId,
            name,
            ty,
        });
    }

    let mut local_map = HashMap::<LocalId, LocalId>::new();
    for local in &resume.locals {
        if local.id == 0 {
            continue;
        }
        let id = locals.len() as LocalId;
        local_map.insert(local.id, id);
        locals.push(MirLocal {
            id,
            name: local.name.clone(),
            ty: local.ty.clone(),
        });
    }
    (locals, local_map)
}

fn push_shadow_marker(locals: &mut Vec<MirLocal>, stmts: &mut Vec<MirStmt>) -> LocalId {
    let marker = push_shadow_local(locals, "__async_shadow_hit", TyKind::Int64);
    stmts.push(MirStmt::Assign(
        marker,
        MirRValue::RuntimeCall {
            func: MirRuntimeIntrinsic::TaskElisionHit
                .runtime_name()
                .to_string(),
            args: vec![MirOperand::ConstInt(0)],
            arg_types: MirRuntimeIntrinsic::TaskElisionHit.arg_types(),
            ret_ty: MirRuntimeIntrinsic::TaskElisionHit.ret_ty(),
        },
    ));
    marker
}

fn push_shadow_local(locals: &mut Vec<MirLocal>, prefix: &str, ty: TyKind) -> LocalId {
    let id = locals.len() as LocalId;
    locals.push(MirLocal {
        id,
        name: format!("{prefix}{id}"),
        ty,
    });
    id
}

fn async_body_entry(func: &MirFunction) -> Option<BlockId> {
    let dispatch = func.blocks.first()?;
    match dispatch.terminator.as_ref()? {
        MirTerminator::Goto(target) => Some(*target),
        MirTerminator::Branch { then_block, .. } => Some(*then_block),
        MirTerminator::Return(_) | MirTerminator::ReturnVoid => None,
    }
}

fn reachable_blocks(func: &MirFunction, entry: BlockId) -> Option<HashSet<BlockId>> {
    if entry as usize >= func.blocks.len() {
        return None;
    }
    let mut seen = HashSet::new();
    let mut queue = VecDeque::from([entry]);
    while let Some(block_id) = queue.pop_front() {
        if !seen.insert(block_id) {
            continue;
        }
        let block = func.blocks.get(block_id as usize)?;
        match block.terminator.as_ref()? {
            MirTerminator::Goto(target) => queue.push_back(*target),
            MirTerminator::Branch {
                then_block,
                else_block,
                ..
            } => {
                queue.push_back(*then_block);
                queue.push_back(*else_block);
            }
            MirTerminator::Return(_) | MirTerminator::ReturnVoid => {}
        }
    }
    Some(seen)
}

fn assignment_counts(func: &MirFunction, reachable: &HashSet<BlockId>) -> HashMap<LocalId, usize> {
    let mut counts = HashMap::new();
    for block_id in reachable {
        let Some(block) = func.blocks.get(*block_id as usize) else {
            continue;
        };
        for stmt in &block.stmts {
            let MirStmt::Assign(dst, _) = stmt;
            *counts.entry(*dst).or_insert(0) += 1;
        }
    }
    counts
}

fn constructor_slot_values(constructor: &MirFunction) -> Option<HashMap<SlotKey, MirOperand>> {
    let mut values = HashMap::new();
    for block in &constructor.blocks {
        for stmt in &block.stmts {
            let MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. }) = stmt else {
                continue;
            };
            let Some((kind, slot, _, value)) = task_set_local_value(func, args) else {
                continue;
            };
            let value = constructor_operand_to_shadow_operand(constructor, value)?;
            values.insert(SlotKey { kind, index: slot }, value);
        }
    }
    Some(values)
}

fn constructor_operand_to_shadow_operand(
    constructor: &MirFunction,
    operand: &MirOperand,
) -> Option<MirOperand> {
    match operand {
        MirOperand::Local(local) if (*local as usize) < constructor.sig.params.len() => {
            Some(MirOperand::Local(*local))
        }
        MirOperand::ConstInt(_) | MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => {
            Some(operand.clone())
        }
        MirOperand::Local(_) => None,
    }
}

fn collect_slot_replacements(
    constructor: &MirFunction,
    func: &MirFunction,
    body_entry: BlockId,
    reachable: &HashSet<BlockId>,
    assignment_counts: &HashMap<LocalId, usize>,
    slot_values: &HashMap<SlotKey, MirOperand>,
) -> Option<(
    HashMap<LocalId, MirOperand>,
    HashMap<LocalId, LocalId>,
    HashSet<LocalId>,
)> {
    let mut replacements = HashMap::new();
    let mut ptr_slot_copies = HashMap::new();
    let mut seen_ptr_slots = HashSet::new();
    let mut retained_ptr_params = HashSet::new();
    let entry_has_loop_backedge = reachable.iter().any(|&block_id| {
        func.blocks
            .get(block_id as usize)
            .and_then(|b| b.terminator.as_ref())
            .is_some_and(|term| match term {
                MirTerminator::Goto(t) => *t == body_entry,
                MirTerminator::Branch {
                    then_block,
                    else_block,
                    ..
                } => *then_block == body_entry || *else_block == body_entry,
                MirTerminator::Return(_) | MirTerminator::ReturnVoid => false,
            })
    });

    for block_id in reachable {
        let block = func.blocks.get(*block_id as usize)?;
        for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
            let MirStmt::Assign(dst, MirRValue::RuntimeCall { func: callee, args, .. }) = stmt
            else {
                continue;
            };
            let Some(slot) = task_get_local_slot(callee, args) else {
                continue;
            };
            let replacement = slot_values.get(&slot)?.clone();
            if slot.kind == SlotKind::Ptr {
                if *block_id != body_entry || entry_has_loop_backedge || !seen_ptr_slots.insert(slot)
                {
                    return None;
                }
                let MirOperand::Local(param_id) = replacement else {
                    return None;
                };
                if (param_id as usize) >= constructor.sig.params.len() {
                    return None;
                }
                if !func
                    .locals
                    .get(*dst as usize)
                    .is_some_and(|l| {
                        same_pointer_rep(&l.ty, &constructor.sig.params[param_id as usize])
                    })
                {
                    return None;
                }
                let Some(MirStmt::Assign(
                    _,
                    MirRValue::RuntimeCall {
                        func: next_fn,
                        args: next_args,
                        ..
                    },
                )) = block.stmts.get(stmt_idx + 1)
                else {
                    return None;
                };
                if next_fn != "talqor_arc_retain"
                    || !matches!(
                        next_args.as_slice(),
                        [MirOperand::ConstInt(_), MirOperand::Local(retained)] if *retained == *dst
                    )
                {
                    return None;
                }
                // Copy-prop + DCE before shadow rewriting can fold a pointer
                // parameter reassignment `xs = Use(_t_new)` while leaving
                // `talqor_arc_release(tag, xs)` in the body. Never alias `*dst`
                // directly to `Local(param_id)` when `*dst` is reassigned or
                // referenced by `talqor_arc_release`: in single-block shadows,
                // keep `*dst` as its own shadow local initialized from
                // `param_id` (`param_id` marked moved); in multi-block bodies,
                // bail out conservatively.
                let single_unreleased = assignment_counts.get(dst).copied().unwrap_or(0) == 1
                    && !local_is_arc_released_in_blocks(func, reachable, *dst);
                if single_unreleased {
                    if !retained_ptr_params.insert(param_id) {
                        return None;
                    }
                    replacements.insert(*dst, MirOperand::Local(param_id));
                } else if reachable.len() == 1 {
                    ptr_slot_copies.insert(*dst, param_id);
                } else {
                    return None;
                }
            } else {
                if assignment_counts.get(dst).copied().unwrap_or(0) != 1 {
                    return None;
                }
                replacements.insert(*dst, replacement);
            }
        }
    }
    Some((replacements, ptr_slot_copies, retained_ptr_params))
}

fn local_is_arc_released_in_blocks(
    func: &MirFunction,
    blocks: &HashSet<BlockId>,
    target: LocalId,
) -> bool {
    blocks.iter().any(|block_id| {
        func.blocks.get(*block_id as usize).is_some_and(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(_, MirRValue::RuntimeCall { func: callee, args, .. })
                        if callee == "talqor_arc_release"
                            && args.iter().any(|arg| matches!(arg, MirOperand::Local(id) if *id == target))
                )
            })
        })
    })
}

fn transform_shadow_block(
    old_block: &MirBlock,
    block_map: &HashMap<BlockId, BlockId>,
    local_map: &HashMap<LocalId, LocalId>,
    replacements: &HashMap<LocalId, MirOperand>,
    ptr_slot_copies: &HashMap<LocalId, LocalId>,
    return_ty: &mut Option<TyKind>,
) -> Option<MirBlock> {
    let new_id = *block_map.get(&old_block.id)?;
    let mut stmts = Vec::with_capacity(old_block.stmts.len());
    let mut pending_return = None::<MirOperand>;

    for stmt in &old_block.stmts {
        let MirStmt::Assign(dst, rvalue) = stmt;
        if let MirRValue::RuntimeCall { func, args, .. } = rvalue {
            if task_get_local_slot(func, args).is_some() {
                if let Some(&param_id) = ptr_slot_copies.get(dst) {
                    let new_dst = *local_map.get(dst)?;
                    stmts.push(MirStmt::Assign(
                        new_dst,
                        MirRValue::Use(MirOperand::Local(param_id)),
                    ));
                }
                continue;
            }
            if let Some((result_ty, value)) = task_set_result_value(func, args) {
                update_return_ty(return_ty, result_ty)?;
                pending_return = Some(remap_operand(value, local_map, replacements)?);
                continue;
            }
            if func.starts_with("talqor_task_") || func.starts_with("talqor_timer_") {
                return None;
            }
        }

        let new_dst = *local_map.get(dst)?;
        let new_rvalue = remap_rvalue(rvalue, local_map, replacements)?;
        stmts.push(MirStmt::Assign(new_dst, new_rvalue));
    }

    let terminator = transform_shadow_terminator(
        old_block.terminator.as_ref()?,
        block_map,
        local_map,
        replacements,
        pending_return,
    )?;

    Some(MirBlock {
        id: new_id,
        stmts,
        terminator: Some(terminator),
    })
}

fn update_return_ty(return_ty: &mut Option<TyKind>, new_ty: TyKind) -> Option<()> {
    match return_ty {
        Some(existing) if *existing != new_ty => None,
        Some(_) => Some(()),
        None => {
            *return_ty = Some(new_ty);
            Some(())
        }
    }
}

fn transform_shadow_terminator(
    term: &MirTerminator,
    block_map: &HashMap<BlockId, BlockId>,
    local_map: &HashMap<LocalId, LocalId>,
    replacements: &HashMap<LocalId, MirOperand>,
    pending_return: Option<MirOperand>,
) -> Option<MirTerminator> {
    match term {
        MirTerminator::Return(MirOperand::ConstInt(status))
            if *status == crate::runtime::TASK_READY =>
        {
            Some(MirTerminator::Return(
                pending_return.unwrap_or(MirOperand::ConstInt(0)),
            ))
        }
        MirTerminator::Return(_) => None,
        MirTerminator::ReturnVoid => Some(MirTerminator::Return(MirOperand::ConstInt(0))),
        MirTerminator::Goto(target) => Some(MirTerminator::Goto(*block_map.get(target)?)),
        MirTerminator::Branch {
            cond,
            then_block,
            else_block,
        } => Some(MirTerminator::Branch {
            cond: remap_operand(cond, local_map, replacements)?,
            then_block: *block_map.get(then_block)?,
            else_block: *block_map.get(else_block)?,
        }),
    }
}

fn remap_rvalue(
    rvalue: &MirRValue,
    local_map: &HashMap<LocalId, LocalId>,
    replacements: &HashMap<LocalId, MirOperand>,
) -> Option<MirRValue> {
    match rvalue {
        MirRValue::Use(op) => Some(MirRValue::Use(remap_operand(op, local_map, replacements)?)),
        MirRValue::BinaryOp(op, left, right, ty) => Some(MirRValue::BinaryOp(
            *op,
            remap_operand(left, local_map, replacements)?,
            remap_operand(right, local_map, replacements)?,
            ty.clone(),
        )),
        MirRValue::UnaryOp(op, operand, ty) => Some(MirRValue::UnaryOp(
            *op,
            remap_operand(operand, local_map, replacements)?,
            ty.clone(),
        )),
        MirRValue::Call { func, args, ret_ty } => Some(MirRValue::Call {
            func: func.clone(),
            args: remap_operands(args, local_map, replacements)?,
            ret_ty: ret_ty.clone(),
        }),
        MirRValue::RuntimeCall {
            func,
            args,
            arg_types,
            ret_ty,
        } => Some(MirRValue::RuntimeCall {
            func: func.clone(),
            args: remap_operands(args, local_map, replacements)?,
            arg_types: arg_types.clone(),
            ret_ty: ret_ty.clone(),
        }),
        MirRValue::FuncAddr(name) => Some(MirRValue::FuncAddr(name.clone())),
        MirRValue::ClosureCall {
            closure,
            args,
            arg_types,
            ret_ty,
        } => Some(MirRValue::ClosureCall {
            closure: remap_operand(closure, local_map, replacements)?,
            args: remap_operands(args, local_map, replacements)?,
            arg_types: arg_types.clone(),
            ret_ty: ret_ty.clone(),
        }),
        MirRValue::VirtualCall {
            receiver,
            base_class,
            vtable_slot,
            args,
            ret_ty,
        } => Some(MirRValue::VirtualCall {
            receiver: remap_operand(receiver, local_map, replacements)?,
            base_class: base_class.clone(),
            vtable_slot: *vtable_slot,
            args: remap_operands(args, local_map, replacements)?,
            ret_ty: ret_ty.clone(),
        }),
        MirRValue::PrintInt(op) => Some(MirRValue::PrintInt(remap_operand(
            op,
            local_map,
            replacements,
        )?)),
        MirRValue::PrintFloat(op) => Some(MirRValue::PrintFloat(remap_operand(
            op,
            local_map,
            replacements,
        )?)),
        MirRValue::PrintBool(op) => Some(MirRValue::PrintBool(remap_operand(
            op,
            local_map,
            replacements,
        )?)),
        MirRValue::PrintStr(op) => Some(MirRValue::PrintStr(remap_operand(
            op,
            local_map,
            replacements,
        )?)),
        MirRValue::StrFromInt(op) => Some(MirRValue::StrFromInt(remap_operand(
            op,
            local_map,
            replacements,
        )?)),
        MirRValue::StrFromFloat(op) => Some(MirRValue::StrFromFloat(remap_operand(
            op,
            local_map,
            replacements,
        )?)),
        MirRValue::StrConcat(left, right) => Some(MirRValue::StrConcat(
            remap_operand(left, local_map, replacements)?,
            remap_operand(right, local_map, replacements)?,
        )),
        MirRValue::StringLit(text) => Some(MirRValue::StringLit(text.clone())),
        MirRValue::ImmortalStringLit(text) => Some(MirRValue::ImmortalStringLit(text.clone())),
        MirRValue::StringBuilderAppendLiteral { builder, text } => {
            Some(MirRValue::StringBuilderAppendLiteral {
                builder: remap_operand(builder, local_map, replacements)?,
                text: text.clone(),
            })
        }
        MirRValue::PowInt(left, right) => Some(MirRValue::PowInt(
            remap_operand(left, local_map, replacements)?,
            remap_operand(right, local_map, replacements)?,
        )),
        MirRValue::PowFloat(left, right) => Some(MirRValue::PowFloat(
            remap_operand(left, local_map, replacements)?,
            remap_operand(right, local_map, replacements)?,
        )),
    }
}

fn remap_operands(
    operands: &[MirOperand],
    local_map: &HashMap<LocalId, LocalId>,
    replacements: &HashMap<LocalId, MirOperand>,
) -> Option<Vec<MirOperand>> {
    operands
        .iter()
        .map(|operand| remap_operand(operand, local_map, replacements))
        .collect()
}

fn remap_operand(
    operand: &MirOperand,
    local_map: &HashMap<LocalId, LocalId>,
    replacements: &HashMap<LocalId, MirOperand>,
) -> Option<MirOperand> {
    match operand {
        MirOperand::Local(local) => replacements
            .get(local)
            .cloned()
            .or_else(|| local_map.get(local).copied().map(MirOperand::Local)),
        MirOperand::ConstInt(_) | MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => {
            Some(operand.clone())
        }
    }
}

fn remap_linear_rvalue(
    rvalue: &MirRValue,
    local_map: &HashMap<LocalId, LocalId>,
    env: &HashMap<LocalId, MirOperand>,
) -> Option<MirRValue> {
    match rvalue {
        MirRValue::Use(op) => Some(MirRValue::Use(remap_linear_operand(op, local_map, env)?)),
        MirRValue::BinaryOp(op, left, right, ty) => Some(MirRValue::BinaryOp(
            *op,
            remap_linear_operand(left, local_map, env)?,
            remap_linear_operand(right, local_map, env)?,
            ty.clone(),
        )),
        MirRValue::UnaryOp(op, operand, ty) => Some(MirRValue::UnaryOp(
            *op,
            remap_linear_operand(operand, local_map, env)?,
            ty.clone(),
        )),
        MirRValue::Call { func, args, ret_ty } => Some(MirRValue::Call {
            func: func.clone(),
            args: remap_linear_operands(args, local_map, env)?,
            ret_ty: ret_ty.clone(),
        }),
        MirRValue::RuntimeCall {
            func,
            args,
            arg_types,
            ret_ty,
        } => Some(MirRValue::RuntimeCall {
            func: func.clone(),
            args: remap_linear_operands(args, local_map, env)?,
            arg_types: arg_types.clone(),
            ret_ty: ret_ty.clone(),
        }),
        MirRValue::FuncAddr(name) => Some(MirRValue::FuncAddr(name.clone())),
        MirRValue::ClosureCall {
            closure,
            args,
            arg_types,
            ret_ty,
        } => Some(MirRValue::ClosureCall {
            closure: remap_linear_operand(closure, local_map, env)?,
            args: remap_linear_operands(args, local_map, env)?,
            arg_types: arg_types.clone(),
            ret_ty: ret_ty.clone(),
        }),
        MirRValue::VirtualCall {
            receiver,
            base_class,
            vtable_slot,
            args,
            ret_ty,
        } => Some(MirRValue::VirtualCall {
            receiver: remap_linear_operand(receiver, local_map, env)?,
            base_class: base_class.clone(),
            vtable_slot: *vtable_slot,
            args: remap_linear_operands(args, local_map, env)?,
            ret_ty: ret_ty.clone(),
        }),
        MirRValue::PrintInt(op) => Some(MirRValue::PrintInt(remap_linear_operand(
            op, local_map, env,
        )?)),
        MirRValue::PrintFloat(op) => Some(MirRValue::PrintFloat(remap_linear_operand(
            op, local_map, env,
        )?)),
        MirRValue::PrintBool(op) => Some(MirRValue::PrintBool(remap_linear_operand(
            op, local_map, env,
        )?)),
        MirRValue::PrintStr(op) => Some(MirRValue::PrintStr(remap_linear_operand(
            op, local_map, env,
        )?)),
        MirRValue::StrFromInt(op) => Some(MirRValue::StrFromInt(remap_linear_operand(
            op, local_map, env,
        )?)),
        MirRValue::StrFromFloat(op) => Some(MirRValue::StrFromFloat(remap_linear_operand(
            op, local_map, env,
        )?)),
        MirRValue::StrConcat(left, right) => Some(MirRValue::StrConcat(
            remap_linear_operand(left, local_map, env)?,
            remap_linear_operand(right, local_map, env)?,
        )),
        MirRValue::StringLit(text) => Some(MirRValue::StringLit(text.clone())),
        MirRValue::ImmortalStringLit(text) => Some(MirRValue::ImmortalStringLit(text.clone())),
        MirRValue::StringBuilderAppendLiteral { builder, text } => {
            Some(MirRValue::StringBuilderAppendLiteral {
                builder: remap_linear_operand(builder, local_map, env)?,
                text: text.clone(),
            })
        }
        MirRValue::PowInt(left, right) => Some(MirRValue::PowInt(
            remap_linear_operand(left, local_map, env)?,
            remap_linear_operand(right, local_map, env)?,
        )),
        MirRValue::PowFloat(left, right) => Some(MirRValue::PowFloat(
            remap_linear_operand(left, local_map, env)?,
            remap_linear_operand(right, local_map, env)?,
        )),
    }
}

fn remap_linear_operands(
    operands: &[MirOperand],
    local_map: &HashMap<LocalId, LocalId>,
    env: &HashMap<LocalId, MirOperand>,
) -> Option<Vec<MirOperand>> {
    operands
        .iter()
        .map(|operand| remap_linear_operand(operand, local_map, env))
        .collect()
}

fn remap_linear_operand(
    operand: &MirOperand,
    local_map: &HashMap<LocalId, LocalId>,
    env: &HashMap<LocalId, MirOperand>,
) -> Option<MirOperand> {
    match operand {
        MirOperand::Local(local) => env
            .get(local)
            .cloned()
            .or_else(|| local_map.get(local).copied().map(MirOperand::Local)),
        MirOperand::ConstInt(_) | MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => {
            Some(operand.clone())
        }
    }
}

fn rewrite_ready_run_task_calls(
    func: &mut MirFunction,
    shadow_map: &HashMap<String, ShadowInfo>,
) -> bool {
    let use_counts = local_use_counts(func);
    let mut changed = false;

    for block_idx in 0..func.blocks.len() {
        let original = func.blocks[block_idx].stmts.clone();
        let mut rewritten = Vec::with_capacity(original.len());
        let mut idx = 0usize;
        while idx < original.len() {
            if let Some(rewrite) =
                match_ready_run_task(func, &original, idx, shadow_map, &use_counts)
            {
                rewritten.extend(rewrite.stmts);
                idx = rewrite.next_idx;
                changed = true;
            } else {
                rewritten.push(original[idx].clone());
                idx += 1;
            }
        }
        func.blocks[block_idx].stmts = rewritten;
    }

    changed
}

fn rewrite_ready_run_task_len_calls(
    func: &mut MirFunction,
    len_shadow_map: &HashMap<String, LenShadowInfo>,
) -> bool {
    if len_shadow_map.is_empty() {
        return false;
    }

    let use_counts = local_use_counts(func);
    let mut changed = false;

    for block_idx in 0..func.blocks.len() {
        let original = func.blocks[block_idx].stmts.clone();
        let mut rewritten = Vec::with_capacity(original.len());
        let mut idx = 0usize;
        while idx < original.len() {
            if let Some(rewrite) =
                match_ready_run_task_len(func, &original, idx, len_shadow_map, &use_counts)
            {
                rewritten.extend(rewrite.stmts);
                idx = rewrite.next_idx;
                changed = true;
            } else {
                rewritten.push(original[idx].clone());
                idx += 1;
            }
        }
        func.blocks[block_idx].stmts = rewritten;
    }

    changed
}

#[derive(Debug)]
struct RunTaskRewrite {
    stmts: Vec<MirStmt>,
    next_idx: usize,
}

fn match_ready_run_task_len(
    func: &mut MirFunction,
    stmts: &[MirStmt],
    idx: usize,
    len_shadow_map: &HashMap<String, LenShadowInfo>,
    use_counts: &HashMap<LocalId, usize>,
) -> Option<RunTaskRewrite> {
    let MirStmt::Assign(
        task_dst,
        MirRValue::Call {
            func: async_func,
            args,
            ret_ty,
        },
    ) = stmts.get(idx)?
    else {
        return None;
    };
    if *ret_ty != TyKind::Task {
        return None;
    }
    let template = len_shadow_map.get(async_func)?;

    let mut task_local = *task_dst;
    let mut run_idx = idx + 1;
    if let Some(MirStmt::Assign(alias, MirRValue::Use(MirOperand::Local(source)))) =
        stmts.get(run_idx)
    {
        if *source == *task_dst {
            if use_counts.get(task_dst).copied().unwrap_or(0) != 1 {
                return None;
            }
            task_local = *alias;
            run_idx += 1;
        }
    }

    if use_counts.get(&task_local).copied().unwrap_or(0) != 2 {
        return None;
    }

    let MirStmt::Assign(
        run_dst,
        MirRValue::RuntimeCall {
            func: run_func,
            args: run_args,
            ..
        },
    ) = stmts.get(run_idx)?
    else {
        return None;
    };
    if run_func != "talqor_task_run"
        || !matches!(run_args.as_slice(), [MirOperand::Local(local)] if *local == task_local)
        || use_counts.get(run_dst).copied().unwrap_or(0) != 0
    {
        return None;
    }

    let get_idx = run_idx + 1;
    let MirStmt::Assign(
        result_dst,
        MirRValue::RuntimeCall {
            func: get_func,
            args: get_args,
            ..
        },
    ) = stmts.get(get_idx)?
    else {
        return None;
    };
    if get_func != "talqor_task_get_result_i64"
        || !matches!(get_args.as_slice(), [MirOperand::Local(local)] if *local == task_local)
    {
        return None;
    }

    let (len_idx, len_input) = match_result_len_use(stmts, get_idx + 1, *result_dst, use_counts)?;
    let MirStmt::Assign(
        len_dst,
        MirRValue::RuntimeCall {
            func: len_func,
            args: len_args,
            ..
        },
    ) = stmts.get(len_idx)?
    else {
        return None;
    };
    if len_func != "talqor_len"
        || !matches!(
            len_args.as_slice(),
            [MirOperand::ConstInt(tag), MirOperand::Local(local)]
                if *tag == crate::runtime::TAG_STRING && *local == len_input
        )
    {
        return None;
    }

    let pieces = instantiate_len_pieces(&template.pieces, args)?;
    let mut next_local = func
        .locals
        .iter()
        .map(|local| local.id)
        .max()
        .unwrap_or(0)
        .saturating_add(1);
    let mut extra_locals = Vec::new();

    let marker_local = add_local(func, "__async_len_shadow_hit", TyKind::Int64);
    let marker = MirStmt::Assign(
        marker_local,
        MirRValue::RuntimeCall {
            func: MirRuntimeIntrinsic::TaskElisionHit
                .runtime_name()
                .to_string(),
            args: vec![MirOperand::ConstInt(0)],
            arg_types: MirRuntimeIntrinsic::TaskElisionHit.arg_types(),
            ret_ty: MirRuntimeIntrinsic::TaskElisionHit.ret_ty(),
        },
    );
    next_local = next_local.max(marker_local.saturating_add(1));

    let mut rewritten = vec![marker];
    rewritten.extend(length_statements(
        *len_dst,
        &pieces,
        &mut next_local,
        &mut extra_locals,
    ));
    func.locals.extend(extra_locals);

    Some(RunTaskRewrite {
        stmts: rewritten,
        next_idx: len_idx + 1,
    })
}

fn match_result_len_use(
    stmts: &[MirStmt],
    next_idx: usize,
    result_dst: LocalId,
    use_counts: &HashMap<LocalId, usize>,
) -> Option<(usize, LocalId)> {
    if use_counts.get(&result_dst).copied().unwrap_or(0) != 1 {
        return None;
    }

    if let Some(MirStmt::Assign(alias, MirRValue::Use(MirOperand::Local(source)))) =
        stmts.get(next_idx)
    {
        if *source == result_dst {
            if use_counts.get(alias).copied().unwrap_or(0) != 1 {
                return None;
            }
            return Some((next_idx + 1, *alias));
        }
    }

    Some((next_idx, result_dst))
}

fn instantiate_len_pieces(pieces: &[LenPiece], args: &[MirOperand]) -> Option<Vec<LenPiece>> {
    pieces
        .iter()
        .map(|piece| match piece {
            LenPiece::Const(value) => Some(LenPiece::Const(*value)),
            LenPiece::Int(MirOperand::Local(param)) => {
                args.get(*param as usize).cloned().map(LenPiece::Int)
            }
            LenPiece::Int(MirOperand::ConstInt(value)) => {
                Some(LenPiece::Int(MirOperand::ConstInt(*value)))
            }
            LenPiece::Int(MirOperand::ConstFloat(_) | MirOperand::ConstBool(_)) => None,
        })
        .collect()
}

fn length_statements(
    dst: LocalId,
    pieces: &[LenPiece],
    next_local: &mut LocalId,
    extra_locals: &mut Vec<MirLocal>,
) -> Vec<MirStmt> {
    let const_len = pieces
        .iter()
        .filter_map(|piece| match piece {
            LenPiece::Const(value) => Some(*value),
            LenPiece::Int(_) => None,
        })
        .fold(0i64, i64::wrapping_add);
    let mut stmts = Vec::new();
    let mut current = MirOperand::ConstInt(const_len);

    for piece in pieces {
        let LenPiece::Int(value) = piece else {
            continue;
        };
        let digits = push_len_local(extra_locals, next_local, "_text_len_digits", TyKind::Int64);
        stmts.push(MirStmt::Assign(
            digits,
            MirRValue::RuntimeCall {
                func: "talqor_int_decimal_len".to_string(),
                args: vec![value.clone()],
                arg_types: vec![TyKind::Int64],
                ret_ty: TyKind::Int64,
            },
        ));
        let sum = push_len_local(extra_locals, next_local, "_text_len_sum", TyKind::Int64);
        stmts.push(MirStmt::Assign(
            sum,
            MirRValue::BinaryOp(
                crate::ast::BinaryOp::Add,
                current,
                MirOperand::Local(digits),
                TyKind::Int64,
            ),
        ));
        current = MirOperand::Local(sum);
    }

    stmts.push(MirStmt::Assign(dst, MirRValue::Use(current)));
    stmts
}

fn push_len_local(
    extra_locals: &mut Vec<MirLocal>,
    next_local: &mut LocalId,
    prefix: &str,
    ty: TyKind,
) -> LocalId {
    let id = *next_local;
    *next_local = (*next_local).saturating_add(1);
    extra_locals.push(MirLocal {
        id,
        name: format!("{}_{}", prefix, id),
        ty,
    });
    id
}

fn match_ready_run_task(
    func: &mut MirFunction,
    stmts: &[MirStmt],
    idx: usize,
    shadow_map: &HashMap<String, ShadowInfo>,
    use_counts: &HashMap<LocalId, usize>,
) -> Option<RunTaskRewrite> {
    let MirStmt::Assign(
        task_dst,
        MirRValue::Call {
            func: async_func,
            args,
            ret_ty,
        },
    ) = stmts.get(idx)?
    else {
        return None;
    };
    if *ret_ty != TyKind::Task {
        return None;
    }
    let shadow = shadow_map.get(async_func)?;

    let mut task_local = *task_dst;
    let mut run_idx = idx + 1;
    if let Some(MirStmt::Assign(alias, MirRValue::Use(MirOperand::Local(source)))) =
        stmts.get(run_idx)
    {
        if *source == *task_dst {
            if use_counts.get(task_dst).copied().unwrap_or(0) != 1 {
                return None;
            }
            task_local = *alias;
            run_idx += 1;
        }
    }

    let required_task_uses = if task_local == *task_dst { 2 } else { 2 };
    if use_counts.get(&task_local).copied().unwrap_or(0) != required_task_uses {
        return None;
    }

    let MirStmt::Assign(
        run_dst,
        MirRValue::RuntimeCall {
            func: run_func,
            args: run_args,
            ..
        },
    ) = stmts.get(run_idx)?
    else {
        return None;
    };
    if run_func != "talqor_task_run"
        || !matches!(run_args.as_slice(), [MirOperand::Local(local)] if *local == task_local)
    {
        return None;
    }
    if use_counts.get(run_dst).copied().unwrap_or(0) != 0 {
        return None;
    }

    let get_idx = run_idx + 1;
    let MirStmt::Assign(
        result_dst,
        MirRValue::RuntimeCall {
            func: get_func,
            args: get_args,
            ..
        },
    ) = stmts.get(get_idx)?
    else {
        return None;
    };
    if !matches!(get_args.as_slice(), [MirOperand::Local(local)] if *local == task_local) {
        return None;
    }
    match get_func.as_str() {
        "talqor_task_get_result_f64" if shadow.ret_ty == TyKind::Float64 => {}
        "talqor_task_get_result_i64" if shadow.ret_ty != TyKind::Float64 => {}
        _ => return None,
    }

    let current_result_ty = func.locals.get(*result_dst as usize)?.ty.clone();
    if shadow.ret_ty.is_pointer() && !same_pointer_rep(&current_result_ty, &shadow.ret_ty) {
        let assign_count = stmts
            .iter()
            .filter(|MirStmt::Assign(dst, _)| *dst == *result_dst)
            .count();
        let total_assigns = func
            .blocks
            .iter()
            .flat_map(|b| &b.stmts)
            .filter(|MirStmt::Assign(dst, _)| *dst == *result_dst)
            .count();
        if (*result_dst as usize) < func.sig.params.len()
            || assign_count != 1
            || total_assigns != 1
            || !local_uses_compatible_with_pointer_ty(func, *result_dst, &shadow.ret_ty)
        {
            return None;
        }
    }

    let direct_inlined = (current_result_ty == shadow.ret_ty)
        .then(|| instantiate_direct_shadow(func, shadow, args, shadow_map, 0))
        .flatten();
    let marker_local = add_local(func, "__async_shadow_hit", TyKind::Int64);
    let marker = MirStmt::Assign(
        marker_local,
        MirRValue::RuntimeCall {
            func: MirRuntimeIntrinsic::TaskElisionHit
                .runtime_name()
                .to_string(),
            args: vec![MirOperand::ConstInt(0)],
            arg_types: MirRuntimeIntrinsic::TaskElisionHit.arg_types(),
            ret_ty: MirRuntimeIntrinsic::TaskElisionHit.ret_ty(),
        },
    );
    let mut rewritten = vec![marker];
    if let Some((mut direct, value)) = direct_inlined {
        rewritten.append(&mut direct);
        rewritten.push(MirStmt::Assign(*result_dst, MirRValue::Use(value)));
    } else {
        if shadow.ret_ty.is_pointer() {
            if !same_pointer_rep(&current_result_ty, &shadow.ret_ty) {
                if let Some(local) = func.locals.get_mut(*result_dst as usize) {
                    local.ty = shadow.ret_ty.clone();
                }
            }
            let total_assigns = func
                .blocks
                .iter()
                .flat_map(|b| &b.stmts)
                .filter(|MirStmt::Assign(dst, _)| *dst == *result_dst)
                .count();
            if total_assigns == 1 {
                let still_moved_to_owner =
                    func.blocks.iter().flat_map(|b| &b.stmts).any(|stmt| {
                        matches!(
                            stmt,
                            MirStmt::Assign(dst, MirRValue::Use(MirOperand::Local(src)))
                                if *src == *result_dst
                                    && *dst != *result_dst
                                    && !func.moved_locals.contains(dst)
                                    && func
                                        .locals
                                        .get(*dst as usize)
                                        .is_some_and(|l| l.ty.is_pointer())
                        )
                    });
                if !still_moved_to_owner {
                    func.moved_locals.remove(result_dst);
                }
            }
        }
        rewritten.push(MirStmt::Assign(
            *result_dst,
            MirRValue::Call {
                func: shadow.name.clone(),
                args: args.clone(),
                ret_ty: shadow.ret_ty.clone(),
            },
        ));
    }

    Some(RunTaskRewrite {
        stmts: rewritten,
        next_idx: get_idx + 1,
    })
}

fn same_pointer_rep(left: &TyKind, right: &TyKind) -> bool {
    left.is_pointer() && right.is_pointer() && left.same_runtime_rep(right)
}

fn local_uses_compatible_with_pointer_ty(
    func: &MirFunction,
    target: LocalId,
    ptr_ty: &TyKind,
) -> bool {
    let operand_ty_after = |op: &MirOperand| -> Option<TyKind> {
        match op {
            MirOperand::Local(id) if *id == target => Some(ptr_ty.clone()),
            MirOperand::Local(id) => func.locals.get(*id as usize).map(|l| l.ty.clone()),
            MirOperand::ConstInt(_) => Some(TyKind::Int64),
            MirOperand::ConstFloat(_) => Some(TyKind::Float64),
            MirOperand::ConstBool(_) => Some(TyKind::Bool),
        }
    };

    for block in &func.blocks {
        for MirStmt::Assign(dst, rvalue) in &block.stmts {
            if !super::liveness::locals_used_in_rvalue(rvalue).contains(&target) {
                continue;
            }
            let ok = match rvalue {
                MirRValue::Use(MirOperand::Local(id)) if *id == target => func
                    .locals
                    .get(*dst as usize)
                    .is_some_and(|l| same_pointer_rep(&l.ty, ptr_ty)),
                MirRValue::RuntimeCall {
                    func: callee,
                    args,
                    arg_types,
                    ..
                } => {
                    args.len() == arg_types.len()
                        && args.iter().zip(arg_types.iter()).all(|(arg, expected)| {
                            if !matches!(arg, MirOperand::Local(id) if *id == target) {
                                return true;
                            }
                            if MirRuntimeIntrinsic::from_runtime_name(callee).is_some()
                                && expected.is_pointer()
                            {
                                same_pointer_rep(expected, ptr_ty)
                            } else {
                                same_pointer_rep(expected, ptr_ty) || *expected == TyKind::Int64
                            }
                        })
                }
                MirRValue::Call { .. } => true,
                MirRValue::ClosureCall {
                    closure,
                    args,
                    arg_types,
                    ..
                } => {
                    let closure_ok = !matches!(closure, MirOperand::Local(id) if *id == target)
                        || matches!(ptr_ty, TyKind::Closure | TyKind::Func { .. });
                    closure_ok
                        && args.len() == arg_types.len()
                        && args.iter().zip(arg_types.iter()).all(|(arg, expected)| {
                            !matches!(arg, MirOperand::Local(id) if *id == target)
                                || same_pointer_rep(expected, ptr_ty)
                                || *expected == TyKind::Int64
                        })
                }
                MirRValue::PrintStr(MirOperand::Local(id)) if *id == target => {
                    *ptr_ty == TyKind::String
                }
                MirRValue::StrConcat(left, right) => {
                    *ptr_ty == TyKind::String
                        && operand_ty_after(left) == Some(TyKind::String)
                        && operand_ty_after(right) == Some(TyKind::String)
                }
                MirRValue::StringBuilderAppendLiteral {
                    builder: MirOperand::Local(id),
                    ..
                } if *id == target => *ptr_ty == TyKind::String,
                MirRValue::BinaryOp(op, left, right, res_ty) => {
                    matches!(
                        op,
                        crate::ast::BinaryOp::Eq
                            | crate::ast::BinaryOp::Ne
                            | crate::ast::BinaryOp::StrictEq
                    ) && *res_ty == TyKind::Bool
                        && operand_ty_after(left).is_some_and(|t| same_pointer_rep(&t, ptr_ty))
                        && operand_ty_after(right).is_some_and(|t| same_pointer_rep(&t, ptr_ty))
                }
                _ => false,
            };
            if !ok {
                return false;
            }
        }
        if let Some(term) = block.terminator.as_ref() {
            match term {
                MirTerminator::Return(MirOperand::Local(id)) if *id == target => {
                    if !same_pointer_rep(&func.sig.return_ty, ptr_ty) {
                        return false;
                    }
                }
                MirTerminator::Branch {
                    cond: MirOperand::Local(id),
                    ..
                } if *id == target => return false,
                _ => {}
            }
        }
    }
    true
}

/// Instantiate a proven-ready scalar shadow directly into its caller.  The
/// provenance is the shadow map produced by readiness analysis, not a naming
/// convention. Restricting this path to pointer-free single-entry functions
/// keeps ownership and exceptional control flow on the ordinary call path.
fn instantiate_direct_shadow(
    caller: &mut MirFunction,
    shadow: &ShadowInfo,
    args: &[MirOperand],
    shadow_map: &HashMap<String, ShadowInfo>,
    depth: usize,
) -> Option<(Vec<MirStmt>, MirOperand)> {
    if depth > 16
        || shadow.function.blocks.len() != 1
        || args.len() != shadow.function.sig.params.len()
        || shadow.function.sig.return_ty.is_pointer()
        || shadow.function.sig.params.iter().any(|ty| ty.is_pointer())
        || block_assigns_pointer(&shadow.function)
    {
        return None;
    }
    let block = shadow.function.blocks.first()?;
    let MirTerminator::Return(return_value) = block.terminator.as_ref()? else {
        return None;
    };

    let mut env = HashMap::<LocalId, MirOperand>::new();
    for (index, arg) in args.iter().enumerate() {
        env.insert(index as LocalId, arg.clone());
    }
    let mut local_map = HashMap::<LocalId, LocalId>::new();
    for local in shadow
        .function
        .locals
        .iter()
        .skip(shadow.function.sig.params.len())
    {
        local_map.insert(
            local.id,
            add_local(caller, "__async_direct", local.ty.clone()),
        );
    }

    let mut output = Vec::new();
    for stmt in &block.stmts {
        let MirStmt::Assign(dst, rvalue) = stmt;
        if matches!(
            rvalue,
            MirRValue::RuntimeCall { func, .. }
                if func == MirRuntimeIntrinsic::TaskElisionHit.runtime_name()
        ) {
            continue;
        }
        if let MirRValue::Call {
            func: callee,
            args: nested_args,
            ..
        } = rvalue
        {
            let nested = shadow_map.values().find(|info| info.name == *callee)?;
            let nested_args = remap_linear_operands(nested_args, &local_map, &env)?;
            let (mut nested_stmts, value) =
                instantiate_direct_shadow(caller, nested, &nested_args, shadow_map, depth + 1)?;
            output.append(&mut nested_stmts);
            env.insert(*dst, value);
            continue;
        }

        let target = *local_map.get(dst)?;
        let remapped = remap_linear_rvalue(rvalue, &local_map, &env)?;
        output.push(MirStmt::Assign(target, remapped));
        env.insert(*dst, MirOperand::Local(target));
    }
    let value = remap_linear_operand(return_value, &local_map, &env)?;
    Some((output, value))
}

fn block_assigns_pointer(function: &MirFunction) -> bool {
    function
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| {
            let MirStmt::Assign(dst, _) = stmt;
            function
                .locals
                .get(*dst as usize)
                .is_some_and(|local| local.ty.is_pointer())
        })
}

fn add_local(func: &mut MirFunction, prefix: &str, ty: TyKind) -> LocalId {
    let id = func.locals.len() as LocalId;
    func.locals.push(MirLocal {
        id,
        name: format!("{prefix}{id}"),
        ty,
    });
    id
}

fn local_use_counts(func: &MirFunction) -> HashMap<LocalId, usize> {
    let mut counts = HashMap::new();
    for block in &func.blocks {
        for stmt in &block.stmts {
            let MirStmt::Assign(_, rvalue) = stmt;
            collect_rvalue_uses(rvalue, &mut counts);
        }
        if let Some(term) = &block.terminator {
            collect_terminator_uses(term, &mut counts);
        }
    }
    counts
}

fn collect_rvalue_uses(rvalue: &MirRValue, counts: &mut HashMap<LocalId, usize>) {
    match rvalue {
        MirRValue::Use(op)
        | MirRValue::UnaryOp(_, op, _)
        | MirRValue::PrintInt(op)
        | MirRValue::PrintFloat(op)
        | MirRValue::PrintBool(op)
        | MirRValue::PrintStr(op)
        | MirRValue::StrFromInt(op)
        | MirRValue::StrFromFloat(op) => collect_operand_use(op, counts),
        MirRValue::BinaryOp(_, left, right, _)
        | MirRValue::StrConcat(left, right)
        | MirRValue::PowInt(left, right)
        | MirRValue::PowFloat(left, right) => {
            collect_operand_use(left, counts);
            collect_operand_use(right, counts);
        }
        MirRValue::Call { args, .. } | MirRValue::RuntimeCall { args, .. } => {
            for arg in args {
                collect_operand_use(arg, counts);
            }
        }
        MirRValue::ClosureCall { closure, args, .. } => {
            collect_operand_use(closure, counts);
            for arg in args {
                collect_operand_use(arg, counts);
            }
        }
        MirRValue::VirtualCall { receiver, args, .. } => {
            collect_operand_use(receiver, counts);
            for arg in args {
                collect_operand_use(arg, counts);
            }
        }
        MirRValue::StringBuilderAppendLiteral { builder, .. } => {
            collect_operand_use(builder, counts);
        }
        MirRValue::FuncAddr(_) | MirRValue::StringLit(_) | MirRValue::ImmortalStringLit(_) => {}
    }
}

fn collect_terminator_uses(term: &MirTerminator, counts: &mut HashMap<LocalId, usize>) {
    match term {
        MirTerminator::Return(op) | MirTerminator::Branch { cond: op, .. } => {
            collect_operand_use(op, counts)
        }
        MirTerminator::ReturnVoid | MirTerminator::Goto(_) => {}
    }
}

fn collect_operand_use(operand: &MirOperand, counts: &mut HashMap<LocalId, usize>) {
    if let MirOperand::Local(local) = operand {
        *counts.entry(*local).or_insert(0) += 1;
    }
}

fn task_get_local_slot(func: &str, args: &[MirOperand]) -> Option<SlotKey> {
    let kind = match func {
        "talqor_task_get_local_i64" => SlotKind::I64,
        "talqor_task_get_local_f64" => SlotKind::F64,
        "talqor_task_get_local_ptr" => SlotKind::Ptr,
        _ => return None,
    };
    let [_, MirOperand::ConstInt(index)] = args else {
        return None;
    };
    Some(SlotKey {
        kind,
        index: *index,
    })
}

fn task_set_local_value<'a>(
    func: &str,
    args: &'a [MirOperand],
) -> Option<(SlotKind, i64, Option<i64>, &'a MirOperand)> {
    let kind = match func {
        "talqor_task_set_local_i64" => SlotKind::I64,
        "talqor_task_set_local_f64" => SlotKind::F64,
        "talqor_task_set_local_ptr" => {
            let [_, MirOperand::ConstInt(index), MirOperand::ConstInt(tag), value] = args else {
                return None;
            };
            return Some((SlotKind::Ptr, *index, Some(*tag), value));
        }
        _ => return None,
    };
    let [_, MirOperand::ConstInt(index), value] = args else {
        return None;
    };
    Some((kind, *index, None, value))
}

fn task_set_result_value<'a>(
    func: &str,
    args: &'a [MirOperand],
) -> Option<(TyKind, &'a MirOperand)> {
    match func {
        "talqor_task_set_result_i64" => {
            let [_, MirOperand::ConstInt(tag), value] = args else {
                return None;
            };
            Some((task_result_type_from_tag(*tag)?, value))
        }
        "talqor_task_set_result_f64" => {
            let [_, value] = args else {
                return None;
            };
            Some((TyKind::Float64, value))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use crate::hir::ModuleResolutionContext;
    use crate::mir::opt::{optimize_module, verify_module, OptLevel, OptimizeOptions};
    use crate::mir::MirBuilder;

    use super::*;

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

    #[test]
    fn rewrites_ready_run_task_to_sync_shadow_call() {
        let src = r#"
            async def func inc(x: Number.int32) -> Number.int32 {
                return x + 1;
            }

            let total = run_task(inc(41));
            print(total);
        "#;
        let mut mir = source_to_mir(src);
        let report = optimize_module(
            &mut mir,
            OptimizeOptions::new(OptLevel::O2)
                .with_stats_mode(crate::mir::opt::MirStatsMode::Summary),
        )
        .expect("optimization failed");
        verify_module(&mir).expect("invalid optimized MIR");

        assert!(mir
            .functions
            .iter()
            .any(|func| func.name == "inc__sync_shadow"));
        assert!(report.after.task_runtime_calls < report.before.task_runtime_calls);
        let main = mir
            .functions
            .iter()
            .find(|func| func.name == "__talqor_main")
            .expect("missing main");
        assert!(!main
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(
                        _,
                        MirRValue::RuntimeCall {
                            func,
                            ..
                        }
                    ) if func == "talqor_task_run"
                )
            }));
    }

    #[test]
    fn rewrites_ready_run_task_string_len_template() {
        let src = r#"
            async def func route(id: Number.int32) -> Character.string {
                return "{\"id\":" + str(id) + ",\"ok\":true}";
            }

            let body = run_task(route(41));
            print(len(body));
        "#;
        let mut mir = source_to_mir(src);
        optimize_module(&mut mir, OptimizeOptions::new(OptLevel::O2)).expect("optimization failed");
        verify_module(&mir).expect("invalid optimized MIR");

        let main = mir
            .functions
            .iter()
            .find(|func| func.name == "__talqor_main")
            .expect("missing main");
        let runtime_calls = main
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter_map(|stmt| match stmt {
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. }) => Some(func.as_str()),
                _ => None,
            })
            .collect::<Vec<_>>();

        assert!(runtime_calls.contains(&"talqor_int_decimal_len"));
        assert!(!runtime_calls.contains(&"talqor_task_run"));
        assert!(!runtime_calls.contains(&"talqor_task_get_result_i64"));
        assert!(!runtime_calls.contains(&"talqor_len"));
    }

    #[test]
    fn rewrites_side_effectful_immediate_task_without_debug_name_assumptions() {
        let src = r#"
            async def func announce(x: Number.int32) -> Number.int32 {
                print(x);
                return x + 1;
            }

            let total = run_task(announce(41));
            print(total);
        "#;
        let mut mir = source_to_mir(src);
        for func in &mut mir.functions {
            for local in &mut func.locals {
                local.name = format!("renamed_{}", local.id);
            }
        }

        optimize_module(&mut mir, OptimizeOptions::new(OptLevel::O2)).expect("optimization failed");
        verify_module(&mir).expect("invalid optimized MIR");

        assert!(mir
            .functions
            .iter()
            .any(|func| func.name == "announce__sync_shadow"));
        let main = mir
            .functions
            .iter()
            .find(|func| func.name == "__talqor_main")
            .expect("missing main");
        assert!(!main
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func == "talqor_task_run"
            )));
    }

    #[test]
    fn promotes_shadow_when_owned_pointer_is_live_across_await() {
        let src = r#"
            async def func leaf(x: Number.int32) -> Number.int32 {
                return x + 1;
            }

            async def func keep_text(text: Character.string) -> Number.int32 {
                let value = await leaf(4);
                return value + len(text);
            }

            let total = run_task(keep_text("abc"));
            print(total);
        "#;
        let mut mir = source_to_mir(src);
        optimize_module(&mut mir, OptimizeOptions::new(OptLevel::O2)).expect("optimization failed");
        verify_module(&mir).expect("invalid optimized MIR");

        assert!(mir
            .functions
            .iter()
            .any(|func| func.name == "keep_text__sync_shadow"));
        let main = mir
            .functions
            .iter()
            .find(|func| func.name == "__talqor_main")
            .expect("missing main");
        assert!(!main
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func == "talqor_task_run"
            )));
    }

    #[test]
    fn promotes_list_pointer_across_nested_ready_awaits() {
        let src = r#"
            async def func leaf(x: Number.int32) -> Number.int32 {
                return x + 1;
            }

            async def func keep_list(items: Dataset.list) -> Number.int32 {
                let first = await leaf(1);
                let second = await leaf(first);
                return second + len(items);
            }

            let total = run_task(keep_list([1, 2, 3]));
            print(total);
        "#;
        let mut mir = source_to_mir(src);
        let frame = verify_async_frame_layout(
            mir.functions
                .iter()
                .find(|func| func.name == "keep_list__resume")
                .expect("missing keep_list resume"),
        );
        assert!(
            frame.is_ok(),
            "{frame:?}; locals={:?}",
            mir.functions
                .iter()
                .find(|func| func.name == "keep_list__resume")
                .map(|func| &func.locals)
        );
        optimize_module(&mut mir, OptimizeOptions::new(OptLevel::O2)).expect("optimization failed");
        verify_module(&mir).expect("invalid optimized MIR");

        assert!(mir
            .functions
            .iter()
            .any(|func| func.name == "keep_list__sync_shadow"));
        let main = mir
            .functions
            .iter()
            .find(|func| func.name == "__talqor_main")
            .expect("missing main");
        assert!(!main
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func == "talqor_task_run"
            )));
    }

    #[test]
    fn preserves_host_dependent_pending_task_runtime() {
        let src = r#"
            async def func delayed() -> Number.int32 {
                let ignored = await timer_sleep(1);
                return 7;
            }

            let total = run_task(delayed());
            print(total);
        "#;
        let mut mir = source_to_mir(src);
        optimize_module(&mut mir, OptimizeOptions::new(OptLevel::O2)).expect("optimization failed");
        verify_module(&mir).expect("invalid optimized MIR");

        assert!(!mir
            .functions
            .iter()
            .any(|func| func.name == "delayed__sync_shadow"));
        let main = mir
            .functions
            .iter()
            .find(|func| func.name == "__talqor_main")
            .expect("missing main");
        assert!(main
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func == "talqor_task_run"
            )));
    }

    #[test]
    fn eliminates_non_positive_timer_tasks_but_preserves_positive_and_dynamic_timers() {
        let src = r#"
            async def func negative() -> Number.int32 {
                let ignored = await timer_sleep(-1);
                return 7;
            }

            async def func zero() -> Number.int32 {
                let delay = 1 - 1;
                let ignored = await timer_sleep(delay);
                return 8;
            }

            async def func positive() -> Number.int32 {
                let ignored = await timer_sleep(1);
                return 9;
            }

            async def func dynamic(delay: Number.int32) -> Number.int32 {
                let ignored = await timer_sleep(delay);
                return 10;
            }

            print(run_task(negative()));
            print(run_task(zero()));
            print(run_task(positive()));
            print(run_task(dynamic(0)));
        "#;
        let mut mir = source_to_mir(src);
        for func in &mut mir.functions {
            for local in &mut func.locals {
                local.name = format!("opaque_{}", local.id);
            }
        }
        let zero_readiness = analyze_async_readiness(
            mir.functions
                .iter()
                .find(|func| func.name == "zero__resume")
                .expect("missing zero resume"),
        );
        assert_eq!(
            zero_readiness.class,
            AsyncReadinessClass::SingleAwaitLinear,
            "{}",
            zero_readiness.reason
        );
        optimize_module(&mut mir, OptimizeOptions::new(OptLevel::O2)).expect("optimization failed");
        verify_module(&mir).expect("invalid optimized MIR");

        assert!(mir
            .functions
            .iter()
            .any(|func| func.name == "negative__sync_shadow"));
        assert!(mir
            .functions
            .iter()
            .any(|func| func.name == "zero__sync_shadow"));
        assert!(!mir
            .functions
            .iter()
            .any(|func| func.name == "positive__sync_shadow"));
        assert!(!mir
            .functions
            .iter()
            .any(|func| func.name == "dynamic__sync_shadow"));

        let main = mir
            .functions
            .iter()
            .find(|func| func.name == "__talqor_main")
            .expect("missing main");
        let run_calls = main
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                        if func == "talqor_task_run"
                )
            })
            .count();
        assert_eq!(run_calls, 2);
    }

    #[test]
    fn eliminates_nested_immediate_timer_awaits() {
        let src = r#"
            async def func nested() -> Number.int32 {
                let a = await timer_sleep(0);
                let b = await timer_sleep(-2);
                return 42;
            }

            print(run_task(nested()));
        "#;
        let mut mir = source_to_mir(src);
        optimize_module(&mut mir, OptimizeOptions::new(OptLevel::O2)).expect("optimization failed");
        verify_module(&mir).expect("invalid optimized MIR");

        assert!(mir
            .functions
            .iter()
            .any(|func| func.name == "nested__sync_shadow"));
        let main = mir
            .functions
            .iter()
            .find(|func| func.name == "__talqor_main")
            .expect("missing main");
        assert!(!main
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func.starts_with("talqor_task_") || func.starts_with("talqor_timer_")
            )));
        let calls = main
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter_map(|stmt| match stmt {
                MirStmt::Assign(_, MirRValue::Call { func, .. }) => Some(func.as_str()),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert!(
            calls.is_empty(),
            "direct calls survived: {calls:?}; shadow={:#?}",
            mir.functions
                .iter()
                .find(|func| func.name == "nested__sync_shadow")
        );
    }

    #[test]
    fn sync_shadow_balances_arc_refcounts_for_multi_await_pointers_and_fresh_allocations() {
        let src = r#"
            async def func leaf(x: Number.int32) -> Number.int32 {
                return x + 1;
            }

            async def func make_pair(base: Number.int32) -> Dataset.list {
                let pair = [base, base + 10];
                return pair;
            }

            async def func multi_work(items: Dataset.list) -> Dataset.list {
                let xs = [1, 2];
                let a = await leaf(5);
                let b = await leaf(a + len(xs) + len(items));
                xs = [a, b, items[0]];
                let c = await leaf(b + len(items) + len(xs));
                let _unused = c;
                return xs;
            }

            def func driver(items: Dataset.list, sink: Dataset.list) -> Number.int32 {
                let pair = run_task(make_pair(7));
                let out = run_task(multi_work(items));
                append(sink, pair);
                append(sink, out);
                return len(pair) + len(out) + len(items);
            }

            print(driver([100, 200, 300], []));
        "#;

        let mut mir = source_to_mir(src);
        let report = optimize_module(&mut mir, OptimizeOptions::new(OptLevel::O2))
            .expect("optimization failed");
        verify_module(&mir).expect("invalid optimized MIR");

        let make_pair_shadow = mir
            .functions
            .iter()
            .find(|func| func.name == "make_pair__sync_shadow")
            .expect("missing make_pair__sync_shadow");
        assert_eq!(make_pair_shadow.sig.return_ty, TyKind::untyped_list());

        let multi_work_shadow = mir
            .functions
            .iter()
            .find(|func| func.name == "multi_work__sync_shadow")
            .expect("missing multi_work__sync_shadow");
        let retain_count = multi_work_shadow
            .blocks
            .iter()
            .flat_map(|b| &b.stmts)
            .filter(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                        if func == "talqor_arc_retain"
                )
            })
            .count();
        assert!(
            retain_count <= 1,
            "multi-await shadow must strip redundant post-await reload retains (saw {retain_count} retains)"
        );

        let driver = mir
            .functions
            .iter()
            .find(|func| func.name == "driver")
            .expect("missing driver");
        assert!(!driver
            .blocks
            .iter()
            .flat_map(|b| &b.stmts)
            .any(|stmt| matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func == "talqor_task_run"
            )));

        // Execute through the native Cranelift JIT with owned runtime lists and
        // verify exact post-execution ARC reference counts (neither UAF nor +N leak).
        let input_list = crate::runtime::talqor_list_new();
        crate::runtime::talqor_list_push(input_list, crate::runtime::TAG_INT, 100);
        crate::runtime::talqor_list_push(input_list, crate::runtime::TAG_INT, 200);
        crate::runtime::talqor_list_push(input_list, crate::runtime::TAG_INT, 300);

        let sink_list = crate::runtime::talqor_list_new();

        let main = mir
            .functions
            .iter_mut()
            .find(|func| func.name == "__talqor_main")
            .expect("missing __talqor_main");
        let call_res = add_local(main, "__jit_driver_res", TyKind::Int64);
        main.blocks = vec![MirBlock {
            id: 0,
            stmts: vec![MirStmt::Assign(
                call_res,
                MirRValue::Call {
                    func: "driver".to_string(),
                    args: vec![
                        MirOperand::ConstInt(input_list),
                        MirOperand::ConstInt(sink_list),
                    ],
                    ret_ty: TyKind::Int64,
                },
            )],
            terminator: Some(MirTerminator::ReturnVoid),
        }];
        verify_module(&mir).expect("patched JIT harness MIR should verify");

        // Honor T1 `Move`/`MoveUnique` ABI when replacing `main.blocks` post-optimization.
        if let Some(abi) = report.call_abis.get("driver") {
            for (idx, (tag, ptr)) in [
                (crate::runtime::TAG_LIST, input_list),
                (crate::runtime::TAG_LIST, sink_list),
            ]
            .into_iter()
            .enumerate()
            {
                if matches!(
                    abi.param_ownership.get(idx),
                    Some(
                        crate::mir::low::ParamOwnership::Move
                            | crate::mir::low::ParamOwnership::MoveUnique
                    )
                ) {
                    crate::runtime::talqor_arc_retain(tag, ptr);
                }
            }
        }

        let mut jit = crate::codegen::JitCompiler::new().expect("JIT init");
        jit.compile_and_run(&mir).expect("JIT execution failed");

        let raw_input = unsafe { &*(input_list as *const crate::runtime::TalqorList) };
        assert_eq!(
            raw_input.ref_count, 1,
            "input_list ref_count must remain 1 across multi-await shadow execution"
        );

        assert_eq!(crate::runtime::talqor_list_len(sink_list), 2);
        let raw_sink = unsafe { &*(sink_list as *const crate::runtime::TalqorList) };
        let raw_sink_data = crate::runtime::talqor_list_data_slice(raw_sink);
        let pair_list = raw_sink_data[0];
        assert_ne!(pair_list, 0);
        let raw_pair = unsafe { &*(pair_list as *const crate::runtime::TalqorList) };
        assert_eq!(
            raw_pair.ref_count, 1,
            "ready-immediate returned list stored in sink_list must have exact ref_count == 1"
        );
        assert_eq!(crate::runtime::talqor_list_len(pair_list), 2);
        assert_eq!(crate::runtime::talqor_list_get_data(pair_list, 0), 7);
        assert_eq!(crate::runtime::talqor_list_get_data(pair_list, 1), 17);

        let out_list = raw_sink_data[1];
        assert_ne!(out_list, 0);
        let raw_out = unsafe { &*(out_list as *const crate::runtime::TalqorList) };
        assert_eq!(
            raw_out.ref_count, 1,
            "multi-await returned list stored in sink_list must have exact ref_count == 1"
        );
        assert_eq!(crate::runtime::talqor_list_len(out_list), 3);
        // a = 6, len(xs) = 2, len(items) = 3 => a + 2 + 3 = 11 => b = 12, items[0] = 100
        assert_eq!(crate::runtime::talqor_list_get_data(out_list, 0), 6);
        assert_eq!(crate::runtime::talqor_list_get_data(out_list, 1), 12);
        assert_eq!(crate::runtime::talqor_list_get_data(out_list, 2), 100);

        crate::runtime::talqor_arc_release(crate::runtime::TAG_LIST, sink_list);
        crate::runtime::talqor_arc_release(crate::runtime::TAG_LIST, input_list);

        // Also verify `ensure_owned_pointer_returns` retains and copies into an
        // unmoved local whenever a pointer return operand is in `moved_locals`.
        let mut ret_locals = vec![MirLocal {
            id: 0,
            name: "arg".to_string(),
            ty: TyKind::untyped_list(),
        }];
        let mut ret_blocks = vec![MirBlock {
            id: 0,
            stmts: vec![],
            terminator: Some(MirTerminator::Return(MirOperand::Local(0))),
        }];
        let moved = HashSet::from([0]);
        ensure_owned_pointer_returns(
            &mut ret_locals,
            &mut ret_blocks,
            &TyKind::untyped_list(),
            &moved,
        );
        assert!(ret_blocks[0].stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func == "talqor_arc_retain"
            )
        }));
        assert!(matches!(
            ret_blocks[0].terminator,
            Some(MirTerminator::Return(MirOperand::Local(id))) if !moved.contains(&id)
        ));
    }

    #[test]
    fn ready_immediate_reassigned_pointer_param_preserves_caller_list_at_o2() {
        let src = r#"
            async def func replace_immediate(xs: Dataset.list) -> Number.int32 {
                xs = [10, 20, 30];
                return len(xs);
            }

            def func caller(data: Dataset.list, out_box: Dataset.list) -> Number.int32 {
                let n = run_task(replace_immediate(data));
                append(out_box, n + len(data) + data[0]);
                return n;
            }

            print(caller([77, 88], []));
        "#;

        let mut mir = source_to_mir(src);
        let report = optimize_module(&mut mir, OptimizeOptions::new(OptLevel::O2))
            .expect("O2 optimization and Mid/LowMIR verification should succeed");
        verify_module(&mir).expect("invalid optimized MIR");

        let shadow = mir
            .functions
            .iter()
            .find(|func| func.name == "replace_immediate__sync_shadow")
            .expect("single-block replace_immediate should lower with distinct shadow local");
        assert!(
            shadow.moved_locals.contains(&0),
            "reassigned pointer parameter 0 must be marked moved so param 0 is never double-released"
        );

        let data_list = crate::runtime::talqor_list_new();
        crate::runtime::talqor_list_push(data_list, crate::runtime::TAG_INT, 77);
        crate::runtime::talqor_list_push(data_list, crate::runtime::TAG_INT, 88);
        let out_box = crate::runtime::talqor_list_new();

        let main = mir
            .functions
            .iter_mut()
            .find(|func| func.name == "__talqor_main")
            .expect("missing __talqor_main");
        let call_res = add_local(main, "__jit_res", TyKind::Int64);
        main.blocks = vec![MirBlock {
            id: 0,
            stmts: vec![MirStmt::Assign(
                call_res,
                MirRValue::Call {
                    func: "caller".to_string(),
                    args: vec![
                        MirOperand::ConstInt(data_list),
                        MirOperand::ConstInt(out_box),
                    ],
                    ret_ty: TyKind::Int64,
                },
            )],
            terminator: Some(MirTerminator::ReturnVoid),
        }];

        // Honor T1 `Move`/`MoveUnique` ABI when replacing `main.blocks` post-optimization.
        if let Some(abi) = report.call_abis.get("caller") {
            for (idx, (tag, ptr)) in [
                (crate::runtime::TAG_LIST, data_list),
                (crate::runtime::TAG_LIST, out_box),
            ]
            .into_iter()
            .enumerate()
            {
                if matches!(
                    abi.param_ownership.get(idx),
                    Some(
                        crate::mir::low::ParamOwnership::Move
                            | crate::mir::low::ParamOwnership::MoveUnique
                    )
                ) {
                    crate::runtime::talqor_arc_retain(tag, ptr);
                }
            }
        }

        let mut jit = crate::codegen::JitCompiler::new().expect("JIT init");
        jit.compile_and_run(&mir).expect("JIT execution failed");

        let raw_data = unsafe { &*(data_list as *const crate::runtime::TalqorList) };
        assert_eq!(
            raw_data.ref_count, 1,
            "caller's data_list ref_count must stay 1 after replace_immediate"
        );
        assert_eq!(crate::runtime::talqor_list_len(data_list), 2);
        assert_eq!(crate::runtime::talqor_list_get_data(data_list, 0), 77);
        assert_eq!(crate::runtime::talqor_list_get_data(data_list, 1), 88);
        assert_eq!(crate::runtime::talqor_list_get_data(out_box, 0), 82);

        crate::runtime::talqor_arc_release(crate::runtime::TAG_LIST, out_box);
        crate::runtime::talqor_arc_release(crate::runtime::TAG_LIST, data_list);
    }

    #[test]
    fn match_ready_run_task_rejects_unretypable_multi_assigned_pointer_result_dst() {
        let src = r#"
            async def func make_items() -> Dataset.list {
                let items = [4, 5];
                return items;
            }

            print(len(run_task(make_items())));
        "#;
        let mut mir = source_to_mir(src);
        // Modify `__talqor_main` so `result_dst` of `talqor_task_get_result_i64`
        // is typed `Int64`, multi-assigned, and used in integer arithmetic.
        {
            let main = mir
                .functions
                .iter_mut()
                .find(|func| func.name == "__talqor_main")
                .expect("missing __talqor_main");
            let get_local = main
                .blocks
                .iter()
                .flat_map(|b| &b.stmts)
                .find_map(|stmt| match stmt {
                    MirStmt::Assign(dst, MirRValue::RuntimeCall { func, .. })
                        if func == "talqor_task_get_result_i64" =>
                    {
                        Some(*dst)
                    }
                    _ => None,
                })
                .expect("missing talqor_task_get_result_i64");
            main.locals[get_local as usize].ty = TyKind::Int64;
            main.blocks[0]
                .stmts
                .insert(0, MirStmt::Assign(get_local, MirRValue::Use(MirOperand::ConstInt(0))));
        }

        let mut ctx = PassContext::new(OptLevel::O2);
        AsyncShadowRewritePass.run(&mut mir, &mut ctx);
        verify_module(&mir).expect("MIR must verify");

        let main = mir
            .functions
            .iter()
            .find(|func| func.name == "__talqor_main")
            .expect("missing __talqor_main");
        assert!(
            main.blocks[0].stmts.iter().any(|stmt| matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. }) if func == "talqor_task_run"
            )),
            "unretypable multi-assigned Int64 result_dst must bail out instead of emitting mismatched pointer Call"
        );
        for func in &mir.functions {
            let mid = crate::mir::mid::MidFunction::from_mir(func)
                .expect("MidMIR lowering must succeed");
            mid.verify().expect("MidMIR verification must succeed");
            let low = crate::mir::low::LowFunction::from_mid(&mid)
                .expect("LowMIR lowering must succeed");
            low.verify().expect("LowMIR verification must succeed");
        }
    }
}

/// The task result ABI stores every non-f64 value in an i64-sized slot, but
/// the adjacent runtime tag preserves its semantic type.  Sync shadows must
/// recover that type instead of treating pointer handles and booleans as
/// source-level integers.
fn task_result_type_from_tag(tag: i64) -> Option<TyKind> {
    match tag {
        crate::runtime::TAG_INT => Some(TyKind::Int64),
        crate::runtime::TAG_FLOAT => Some(TyKind::Float64),
        crate::runtime::TAG_BOOL => Some(TyKind::Bool),
        crate::runtime::TAG_STRING => Some(TyKind::String),
        crate::runtime::TAG_NONE => Some(TyKind::None),
        crate::runtime::TAG_OBJECT => Some(TyKind::Object),
        crate::runtime::TAG_LIST => Some(TyKind::untyped_list()),
        crate::runtime::TAG_TUPLE => Some(TyKind::Tuple),
        crate::runtime::TAG_DICT => Some(TyKind::Dict),
        crate::runtime::TAG_VECTOR => Some(TyKind::Vector),
        crate::runtime::TAG_CLOSURE => Some(TyKind::Closure),
        crate::runtime::TAG_ITERATOR => Some(TyKind::Iterator),
        crate::runtime::TAG_TASK => Some(TyKind::Task),
        crate::runtime::TAG_PYOBJECT => Some(TyKind::PyObject),
        crate::runtime::TAG_TENSOR => Some(TyKind::Tensor),
        _ => None,
    }
}
