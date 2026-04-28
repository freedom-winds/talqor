use std::collections::BTreeMap;

use crate::hir::TyKind;
use crate::mir::{LocalId, MirFunction, MirOperand, MirRValue, MirStmt};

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

    for block in &func.blocks {
        for stmt in &block.stmts {
            let MirStmt::Assign(dst, rvalue) = stmt;
            match rvalue {
                MirRValue::RuntimeCall { func, args, .. } => {
                    if is_host_or_timer_runtime(func) {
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
                MirRValue::Call { ret_ty, .. } if *ret_ty == TyKind::Task => {
                    task_value_defs.insert(*dst, "task");
                }
                MirRValue::Call { .. } | MirRValue::ClosureCall { .. } => {
                    has_side_effect = true;
                }
                MirRValue::BinaryOp(crate::ast::BinaryOp::Eq, left, right, _) => {
                    if is_state_test(left, right, &task_value_defs) {
                        state_tests += 1;
                    }
                }
                _ => {}
            }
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
        "talqor_task_new"
            | "talqor_timer_new"
            | "talqor_io_read_line_async"
            | "talqor_intrinsic_task_ready_value"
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
}
