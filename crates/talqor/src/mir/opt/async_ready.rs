use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{BinaryOp, UnaryOp};
use crate::hir::TyKind;
use crate::mir::{BlockId, LocalId, MirFunction, MirOperand, MirRValue, MirStmt};

use super::analysis::analyze_control_flow;
use super::effect::{classify_runtime_call, RuntimeEffect};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AsyncReadinessClass {
    NonAsync,
    ReadyImmediatePure,
    ReadyImmediateSideEffectful,
    SingleAwaitLinear,
    MultiAwaitLinear,
    BranchyAwait,
    MaybePending,
    TimerOrHostDependent,
}

impl AsyncReadinessClass {
    pub const fn label(self) -> &'static str {
        match self {
            Self::NonAsync => "non_async",
            Self::ReadyImmediatePure => "ready_immediate_pure",
            Self::ReadyImmediateSideEffectful => "ready_immediate_side_effectful",
            Self::SingleAwaitLinear => "single_await_linear",
            Self::MultiAwaitLinear => "multi_await_linear",
            Self::BranchyAwait => "branchy_await",
            Self::MaybePending => "maybe_pending",
            Self::TimerOrHostDependent => "timer_or_host_dependent",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AsyncReadiness {
    pub class: AsyncReadinessClass,
    pub await_sites: usize,
    pub reason: String,
}

pub fn analyze_async_readiness(func: &MirFunction) -> AsyncReadiness {
    if !func.is_async_resume {
        return AsyncReadiness {
            class: AsyncReadinessClass::NonAsync,
            await_sites: 0,
            reason: "not an async resume function".to_string(),
        };
    }

    let mut await_sites = 0usize;
    let mut state_tests = 0usize;
    let mut has_host_or_timer = false;
    let mut has_side_effect = false;
    let mut has_unknown_child = false;
    let mut task_value_defs = BTreeMap::<LocalId, &'static str>::new();
    let (block_in_ranges, top_state) = infer_block_entry_ranges(func);

    for (block_idx, block) in func.blocks.iter().enumerate() {
        let mut state = block_in_ranges
            .get(block_idx)
            .and_then(Clone::clone)
            .unwrap_or_else(|| top_state.clone());
        for stmt in &block.stmts {
            let MirStmt::Assign(dst, rvalue) = stmt;
            match rvalue {
                MirRValue::RuntimeCall { func, args, .. } => {
                    if is_host_or_timer_runtime(func)
                        && !timer_call_is_proven_ready(func, args, &state)
                    {
                        has_host_or_timer = true;
                    }
                    if is_side_effect_runtime(func) {
                        has_side_effect = true;
                    }
                    if is_await_state_set(func, args) {
                        await_sites += 1;
                    }
                    if is_task_state_test_source(func) {
                        task_value_defs.insert(*dst, "state");
                    }
                    if func == "talqor_task_set_awaiting"
                        && !await_child_is_known(args, &task_value_defs)
                    {
                        has_unknown_child = true;
                    }
                    if runtime_returns_task(func) {
                        task_value_defs.insert(*dst, "task");
                    }
                }
                MirRValue::Call { ret_ty, .. } | MirRValue::VirtualCall { ret_ty, .. }
                    if *ret_ty == TyKind::Task =>
                {
                    task_value_defs.insert(*dst, "task");
                }
                MirRValue::Call { .. }
                | MirRValue::VirtualCall { .. }
                | MirRValue::ClosureCall { .. } => {
                    has_side_effect = true;
                }
                MirRValue::BinaryOp(crate::ast::BinaryOp::Eq, left, right, _) => {
                    if is_state_test(left, right, &task_value_defs) {
                        state_tests += 1;
                    }
                }
                _ => {}
            }
            let next_range = rvalue_range(rvalue, &state);
            state.insert(*dst, next_range);
        }
    }

    let class = if has_host_or_timer {
        AsyncReadinessClass::TimerOrHostDependent
    } else if await_sites == 0 {
        if has_side_effect {
            AsyncReadinessClass::ReadyImmediateSideEffectful
        } else {
            AsyncReadinessClass::ReadyImmediatePure
        }
    } else if has_unknown_child {
        AsyncReadinessClass::MaybePending
    } else if state_tests > await_sites.saturating_add(1) {
        AsyncReadinessClass::BranchyAwait
    } else if await_sites == 1 {
        AsyncReadinessClass::SingleAwaitLinear
    } else {
        AsyncReadinessClass::MultiAwaitLinear
    };

    AsyncReadiness {
        class,
        await_sites,
        reason: readiness_reason(class, await_sites, state_tests, has_side_effect),
    }
}

/// The timer runtime contract guarantees immediate readiness exactly when
/// `ms <= 0`.  This proof is intentionally structural: it follows MIR values
/// and integer arithmetic, and never consults source/debug local names.
pub(crate) fn timer_call_is_proven_ready_at(
    function: &MirFunction,
    block_idx: usize,
    stmt_idx: usize,
    runtime: &str,
    args: &[MirOperand],
) -> bool {
    if runtime != "talqor_timer_new" {
        return false;
    }
    let Some(block) = function.blocks.get(block_idx) else {
        return false;
    };
    if stmt_idx >= block.stmts.len() {
        return false;
    }
    let (block_in_ranges, top_state) = infer_block_entry_ranges(function);
    let mut state = block_in_ranges
        .get(block_idx)
        .and_then(Clone::clone)
        .unwrap_or(top_state);
    for MirStmt::Assign(dst, rvalue) in &block.stmts[..stmt_idx] {
        let next_range = rvalue_range(rvalue, &state);
        state.insert(*dst, next_range);
    }
    timer_call_is_proven_ready(runtime, args, &state)
}

#[allow(dead_code)]
pub(crate) fn timer_call_is_proven_ready_in_function(
    function: &MirFunction,
    runtime: &str,
    args: &[MirOperand],
) -> bool {
    if runtime != "talqor_timer_new" {
        return false;
    }
    if matches!(args, [MirOperand::ConstInt(ms)] if *ms <= 0) {
        return true;
    }
    let (block_in_ranges, top_state) = infer_block_entry_ranges(function);
    let mut matched_any = false;
    for (block_idx, block) in function.blocks.iter().enumerate() {
        let mut state = block_in_ranges
            .get(block_idx)
            .and_then(Clone::clone)
            .unwrap_or_else(|| top_state.clone());
        for MirStmt::Assign(dst, rvalue) in &block.stmts {
            if let MirRValue::RuntimeCall {
                func: callee,
                args: call_args,
                ..
            } = rvalue
            {
                if callee == runtime && call_args.as_slice() == args {
                    matched_any = true;
                    if !timer_call_is_proven_ready(runtime, args, &state) {
                        return false;
                    }
                }
            }
            let next_range = rvalue_range(rvalue, &state);
            state.insert(*dst, next_range);
        }
    }
    matched_any
}

fn timer_call_is_proven_ready(runtime: &str, args: &[MirOperand], state: &RangeState) -> bool {
    runtime == "talqor_timer_new"
        && matches!(
            args,
            [delay] if matches!(operand_range(delay, state), ValueRange::Interval { max, .. } if max <= 0)
        )
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ValueRange {
    Bottom,
    Interval { min: i64, max: i64 },
    Top,
}

impl ValueRange {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Bottom, x) | (x, Self::Bottom) => x,
            (Self::Top, _) | (_, Self::Top) => Self::Top,
            (
                Self::Interval {
                    min: a_min,
                    max: a_max,
                },
                Self::Interval {
                    min: b_min,
                    max: b_max,
                },
            ) => Self::Interval {
                min: a_min.min(b_min),
                max: a_max.max(b_max),
            },
        }
    }

    fn widen(self, next: Self) -> Self {
        let joined = self.join(next);
        match (self, joined) {
            (Self::Bottom, x) => x,
            (_, Self::Bottom) => self,
            (Self::Top, _) | (_, Self::Top) => Self::Top,
            (
                Self::Interval {
                    min: old_min,
                    max: old_max,
                },
                Self::Interval {
                    min: j_min,
                    max: j_max,
                },
            ) => {
                let min = if j_min < old_min { i64::MIN } else { old_min };
                let max = if j_max > old_max { i64::MAX } else { old_max };
                if min == i64::MIN && max == i64::MAX {
                    Self::Top
                } else {
                    Self::Interval { min, max }
                }
            }
        }
    }
}

type RangeState = BTreeMap<LocalId, ValueRange>;

fn join_states(left: &RangeState, right: &RangeState) -> RangeState {
    let mut out = left.clone();
    for (local, right_val) in right {
        let left_val = out.get(local).copied().unwrap_or(ValueRange::Top);
        out.insert(*local, left_val.join(*right_val));
    }
    for (local, left_val) in left {
        if !right.contains_key(local) {
            out.insert(*local, left_val.join(ValueRange::Top));
        }
    }
    out
}

fn widen_states(old: &RangeState, new: &RangeState) -> RangeState {
    let mut out = old.clone();
    for (local, new_val) in new {
        let old_val = out.get(local).copied().unwrap_or(ValueRange::Top);
        out.insert(*local, old_val.widen(*new_val));
    }
    for (local, old_val) in old {
        if !new.contains_key(local) {
            out.insert(*local, old_val.widen(ValueRange::Top));
        }
    }
    out
}

fn compute_rpo(
    func: &MirFunction,
    cfg: &super::analysis::ControlFlowInfo,
) -> (Vec<BlockId>, BTreeMap<BlockId, usize>) {
    fn dfs(
        block: BlockId,
        cfg: &super::analysis::ControlFlowInfo,
        visited: &mut BTreeSet<BlockId>,
        postorder: &mut Vec<BlockId>,
    ) {
        if !visited.insert(block) {
            return;
        }
        for &succ in cfg.successors(block) {
            dfs(succ, cfg, visited, postorder);
        }
        postorder.push(block);
    }

    if func.blocks.is_empty() {
        return (Vec::new(), BTreeMap::new());
    }
    let mut visited = BTreeSet::new();
    let mut postorder = Vec::with_capacity(func.blocks.len());
    dfs(0, cfg, &mut visited, &mut postorder);
    postorder.reverse();
    let index = postorder
        .iter()
        .copied()
        .enumerate()
        .map(|(idx, block)| (block, idx))
        .collect();
    (postorder, index)
}

fn infer_block_entry_ranges(func: &MirFunction) -> (Vec<Option<RangeState>>, RangeState) {
    let top_state: RangeState = func
        .locals
        .iter()
        .map(|local| (local.id, ValueRange::Top))
        .collect();
    if func.blocks.is_empty() {
        return (Vec::new(), top_state);
    }

    let cfg = analyze_control_flow(func);
    let (rpo, rpo_idx) = compute_rpo(func, &cfg);
    let widen_headers: BTreeSet<BlockId> = rpo
        .iter()
        .copied()
        .filter(|&block| {
            let Some(&b_pos) = rpo_idx.get(&block) else {
                return false;
            };
            cfg.predecessors(block)
                .iter()
                .any(|pred| rpo_idx.get(pred).is_some_and(|&p_pos| p_pos >= b_pos))
        })
        .collect();

    let mut block_in: Vec<Option<RangeState>> = vec![None; func.blocks.len()];
    let mut block_out: Vec<Option<RangeState>> = vec![None; func.blocks.len()];
    let max_iters = rpo
        .len()
        .saturating_mul(func.locals.len().max(1))
        .saturating_mul(4)
        .max(64);
    let mut converged = false;

    for _ in 0..max_iters {
        let mut changed = false;
        for &block_id in &rpo {
            let mut acc = if block_id == 0 {
                Some(top_state.clone())
            } else {
                None
            };
            for &pred in cfg.predecessors(block_id) {
                if let Some(pred_out) = &block_out[pred as usize] {
                    acc = Some(match acc {
                        None => pred_out.clone(),
                        Some(cur) => join_states(&cur, pred_out),
                    });
                }
            }
            let Some(joined_in) = acc else {
                continue;
            };
            let next_in = if widen_headers.contains(&block_id) {
                match &block_in[block_id as usize] {
                    Some(prev_in) => widen_states(prev_in, &joined_in),
                    None => joined_in,
                }
            } else {
                joined_in
            };

            let mut state = next_in.clone();
            for MirStmt::Assign(dst, rvalue) in &func.blocks[block_id as usize].stmts {
                let range = rvalue_range(rvalue, &state);
                state.insert(*dst, range);
            }

            if block_in[block_id as usize].as_ref() != Some(&next_in) {
                block_in[block_id as usize] = Some(next_in);
                changed = true;
            }
            if block_out[block_id as usize].as_ref() != Some(&state) {
                block_out[block_id as usize] = Some(state);
                changed = true;
            }
        }
        if !changed {
            converged = true;
            break;
        }
    }

    if !converged {
        return (vec![Some(top_state.clone()); func.blocks.len()], top_state);
    }
    (block_in, top_state)
}

fn operand_range(operand: &MirOperand, state: &RangeState) -> ValueRange {
    match operand {
        MirOperand::ConstInt(value) => ValueRange::Interval {
            min: *value,
            max: *value,
        },
        MirOperand::Local(local) => state.get(local).copied().unwrap_or(ValueRange::Top),
        MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => ValueRange::Top,
    }
}

fn interval_from_i128(min_128: i128, max_128: i128) -> ValueRange {
    if min_128 >= i128::from(i64::MIN) && max_128 <= i128::from(i64::MAX) {
        ValueRange::Interval {
            min: min_128 as i64,
            max: max_128 as i64,
        }
    } else if min_128 == max_128 {
        let wrapped = min_128 as i64;
        ValueRange::Interval {
            min: wrapped,
            max: wrapped,
        }
    } else {
        ValueRange::Top
    }
}

fn rvalue_range(rvalue: &MirRValue, state: &RangeState) -> ValueRange {
    match rvalue {
        MirRValue::Use(operand) => operand_range(operand, state),
        MirRValue::UnaryOp(UnaryOp::Neg, operand, TyKind::Int64) => {
            match operand_range(operand, state) {
                ValueRange::Bottom => ValueRange::Bottom,
                ValueRange::Top => ValueRange::Top,
                ValueRange::Interval { min, max } => {
                    interval_from_i128(-i128::from(max), -i128::from(min))
                }
            }
        }
        MirRValue::BinaryOp(op, left, right, TyKind::Int64) => {
            let left_range = operand_range(left, state);
            let right_range = operand_range(right, state);
            let (
                ValueRange::Interval {
                    min: lmin,
                    max: lmax,
                },
                ValueRange::Interval {
                    min: rmin,
                    max: rmax,
                },
            ) = (left_range, right_range)
            else {
                return if matches!(left_range, ValueRange::Bottom)
                    || matches!(right_range, ValueRange::Bottom)
                {
                    ValueRange::Bottom
                } else {
                    ValueRange::Top
                };
            };
            match op {
                BinaryOp::Add => {
                    interval_from_i128(i128::from(lmin) + i128::from(rmin), i128::from(lmax) + i128::from(rmax))
                }
                BinaryOp::Sub => {
                    interval_from_i128(i128::from(lmin) - i128::from(rmax), i128::from(lmax) - i128::from(rmin))
                }
                BinaryOp::Mul => {
                    let candidates = [
                        i128::from(lmin) * i128::from(rmin),
                        i128::from(lmin) * i128::from(rmax),
                        i128::from(lmax) * i128::from(rmin),
                        i128::from(lmax) * i128::from(rmax),
                    ];
                    let min_128 = *candidates.iter().min().expect("non-empty");
                    let max_128 = *candidates.iter().max().expect("non-empty");
                    interval_from_i128(min_128, max_128)
                }
                _ => ValueRange::Top,
            }
        }
        _ => ValueRange::Top,
    }
}

fn readiness_reason(
    class: AsyncReadinessClass,
    await_sites: usize,
    state_tests: usize,
    has_side_effect: bool,
) -> String {
    match class {
        AsyncReadinessClass::NonAsync => "not an async resume function".to_string(),
        AsyncReadinessClass::ReadyImmediatePure => "no await sites and no impure calls".to_string(),
        AsyncReadinessClass::ReadyImmediateSideEffectful => {
            "no await sites but contains side-effectful calls".to_string()
        }
        AsyncReadinessClass::SingleAwaitLinear => {
            "one known await site with linear dispatch".to_string()
        }
        AsyncReadinessClass::MultiAwaitLinear => {
            format!("{await_sites} known await sites with linear dispatch")
        }
        AsyncReadinessClass::BranchyAwait => {
            format!(
                "state tests ({state_tests}) exceed linear dispatch budget for await sites ({await_sites})"
            )
        }
        AsyncReadinessClass::MaybePending => {
            "await child is not a direct known task producer".to_string()
        }
        AsyncReadinessClass::TimerOrHostDependent => {
            if has_side_effect {
                "contains timer/host runtime calls and side effects".to_string()
            } else {
                "contains timer/host runtime calls".to_string()
            }
        }
    }
}

fn is_await_state_set(func: &str, args: &[MirOperand]) -> bool {
    func == "talqor_task_set_state"
        && matches!(args, [_, MirOperand::ConstInt(state)] if *state > 0)
}

fn is_task_state_test_source(func: &str) -> bool {
    func == "talqor_task_get_state"
}

fn is_state_test(
    left: &MirOperand,
    right: &MirOperand,
    defs: &BTreeMap<LocalId, &'static str>,
) -> bool {
    matches!(
        (left, right),
        (MirOperand::Local(local), MirOperand::ConstInt(_))
            | (MirOperand::ConstInt(_), MirOperand::Local(local))
            if defs.get(local) == Some(&"state")
    )
}

fn await_child_is_known(args: &[MirOperand], defs: &BTreeMap<LocalId, &'static str>) -> bool {
    match args {
        [_, MirOperand::Local(local)] => defs.get(local) == Some(&"task"),
        [_, MirOperand::ConstInt(0)] => true,
        _ => false,
    }
}

fn runtime_returns_task(func: &str) -> bool {
    matches!(
        func,
        "talqor_task_new" | "talqor_timer_new" | "talqor_io_read_line_async"
    )
}

fn is_host_or_timer_runtime(func: &str) -> bool {
    func.starts_with("talqor_timer_")
        || func.starts_with("talqor_io_")
        || func.starts_with("talqor_py_")
        || func.starts_with("talqor_brook_")
}

fn is_side_effect_runtime(func: &str) -> bool {
    if is_async_bookkeeping_runtime(func) {
        return false;
    }
    matches!(
        classify_runtime_call(func),
        RuntimeEffect::Impure | RuntimeEffect::MayRaise | RuntimeEffect::RetainRelease
    )
}

fn is_async_bookkeeping_runtime(func: &str) -> bool {
    matches!(
        func,
        "talqor_task_get_state"
            | "talqor_task_set_state"
            | "talqor_task_set_local_i64"
            | "talqor_task_set_local_f64"
            | "talqor_task_get_local_i64"
            | "talqor_task_get_local_f64"
            | "talqor_task_set_result_i64"
            | "talqor_task_set_result_f64"
            | "talqor_task_set_awaiting"
            | "talqor_task_get_awaiting"
            | "talqor_task_poll"
            | "talqor_task_get_result_i64"
            | "talqor_task_get_result_f64"
            | "talqor_task_propagate_error"
            | "talqor_task_note_await_ready"
            | "talqor_task_note_await_pending"
            | "talqor_task_note_await_error"
    )
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::mir::{MirBlock, MirFuncSig, MirLocal, MirTerminator};

    use super::*;

    fn resume(stmts: Vec<MirStmt>) -> MirFunction {
        MirFunction {
            name: "f__resume".to_string(),
            sig: MirFuncSig {
                params: vec![TyKind::Task],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "self".to_string(),
                    ty: TyKind::Task,
                },
                MirLocal {
                    id: 1,
                    name: "tmp".to_string(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts,
                terminator: Some(MirTerminator::Return(MirOperand::ConstInt(1))),
            }],
            is_closure_body: false,
            is_async_resume: true,
            moved_locals: HashSet::new(),
        }
    }

    #[test]
    fn classifies_no_await_resume_as_ready_immediate() {
        let func = resume(vec![MirStmt::Assign(
            1,
            MirRValue::RuntimeCall {
                func: "talqor_task_set_result_i64".to_string(),
                args: vec![
                    MirOperand::Local(0),
                    MirOperand::ConstInt(crate::runtime::TAG_INT),
                    MirOperand::ConstInt(7),
                ],
                arg_types: vec![TyKind::Task, TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Void,
            },
        )]);

        let readiness = analyze_async_readiness(&func);
        assert_eq!(readiness.class, AsyncReadinessClass::ReadyImmediatePure);
    }

    #[test]
    fn timer_readiness_joins_branches_and_invalidates_unknown_reassignments() {
        // Branch 1 leaves `delay = 1000`, branch 2 sets `delay = 0`; merged `delay`
        // has interval `[0, 1000]` so `talqor_timer_new(delay)` is NOT proven ready.
        let branched = MirFunction {
            name: "branched_timer__resume".to_string(),
            sig: MirFuncSig {
                params: vec![TyKind::Task, TyKind::Bool],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "self".to_string(),
                    ty: TyKind::Task,
                },
                MirLocal {
                    id: 1,
                    name: "cond".to_string(),
                    ty: TyKind::Bool,
                },
                MirLocal {
                    id: 2,
                    name: "delay".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 3,
                    name: "timer".to_string(),
                    ty: TyKind::Task,
                },
            ],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![MirStmt::Assign(2, MirRValue::Use(MirOperand::ConstInt(1000)))],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(1),
                        then_block: 1,
                        else_block: 2,
                    }),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Goto(3)),
                },
                MirBlock {
                    id: 2,
                    stmts: vec![MirStmt::Assign(2, MirRValue::Use(MirOperand::ConstInt(0)))],
                    terminator: Some(MirTerminator::Goto(3)),
                },
                MirBlock {
                    id: 3,
                    stmts: vec![MirStmt::Assign(
                        3,
                        MirRValue::RuntimeCall {
                            func: "talqor_timer_new".to_string(),
                            args: vec![MirOperand::Local(2)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Task,
                        },
                    )],
                    terminator: Some(MirTerminator::Return(MirOperand::ConstInt(1))),
                },
            ],
            is_closure_body: false,
            is_async_resume: true,
            moved_locals: HashSet::new(),
        };
        assert_eq!(
            analyze_async_readiness(&branched).class,
            AsyncReadinessClass::TimerOrHostDependent
        );

        // Overwriting `delay = 0` with an opaque `Call` must widen `delay` to `Top`.
        let mut overwritten = resume(vec![
            MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(0))),
            MirStmt::Assign(
                1,
                MirRValue::Call {
                    func: "dynamic_delay".to_string(),
                    args: vec![],
                    ret_ty: TyKind::Int64,
                },
            ),
            MirStmt::Assign(
                2,
                MirRValue::RuntimeCall {
                    func: "talqor_timer_new".to_string(),
                    args: vec![MirOperand::Local(1)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Task,
                },
            ),
        ]);
        overwritten.locals.push(MirLocal {
            id: 2,
            name: "timer".to_string(),
            ty: TyKind::Task,
        });
        assert_eq!(
            analyze_async_readiness(&overwritten).class,
            AsyncReadinessClass::TimerOrHostDependent
        );
    }

    #[test]
    fn timer_readiness_detects_i64_min_wrapping_underflow() {
        // `i64::MIN - 1` wraps in two's complement to `i64::MAX > 0`, so it must
        // NEVER be classified as an immediately-ready (`<= 0`) timer!
        let mut underflow = resume(vec![
            MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(i64::MIN))),
            MirStmt::Assign(
                1,
                MirRValue::BinaryOp(
                    BinaryOp::Sub,
                    MirOperand::Local(1),
                    MirOperand::ConstInt(1),
                    TyKind::Int64,
                ),
            ),
            MirStmt::Assign(
                2,
                MirRValue::RuntimeCall {
                    func: "talqor_timer_new".to_string(),
                    args: vec![MirOperand::Local(1)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Task,
                },
            ),
        ]);
        underflow.locals.push(MirLocal {
            id: 2,
            name: "timer".to_string(),
            ty: TyKind::Task,
        });
        assert_eq!(
            analyze_async_readiness(&underflow).class,
            AsyncReadinessClass::TimerOrHostDependent
        );
    }
}
