use std::collections::{BTreeMap, BTreeSet};

use crate::hir::TyKind;
use crate::mir::{LocalId, MirFunction, MirOperand, MirRValue, MirStmt, MirTerminator};

use super::effect::{classify_runtime_call, RuntimeEffect};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum EscapeReason {
    Returned,
    StoredToContainer,
    StoredToObjectField,
    CapturedClosure,
    TaskSpilled,
    RuntimeCallbackArg,
    UnknownCallArg,
}

impl EscapeReason {
    pub const fn label(self) -> &'static str {
        match self {
            Self::Returned => "returned",
            Self::StoredToContainer => "stored_to_container",
            Self::StoredToObjectField => "stored_to_object_field",
            Self::CapturedClosure => "captured_closure",
            Self::TaskSpilled => "task_spilled",
            Self::RuntimeCallbackArg => "runtime_callback_arg",
            Self::UnknownCallArg => "unknown_call_arg",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EscapeClass {
    NonEscaping,
    Returned,
    StoredToContainer,
    StoredToObjectField,
    CapturedClosure,
    TaskSpilled,
    RuntimeCallbackArg,
    UnknownCallArg,
}

impl EscapeClass {
    pub const fn label(self) -> &'static str {
        match self {
            Self::NonEscaping => "non_escaping",
            Self::Returned => "returned",
            Self::StoredToContainer => "stored_to_container",
            Self::StoredToObjectField => "stored_to_object_field",
            Self::CapturedClosure => "captured_closure",
            Self::TaskSpilled => "task_spilled",
            Self::RuntimeCallbackArg => "runtime_callback_arg",
            Self::UnknownCallArg => "unknown_call_arg",
        }
    }
}

#[derive(Debug, Clone, Copy, Default)]
pub struct EscapeCounts {
    pub non_escaping: usize,
    pub returned: usize,
    pub stored_to_container: usize,
    pub stored_to_object_field: usize,
    pub captured_closure: usize,
    pub task_spilled: usize,
    pub runtime_callback_args: usize,
    pub unknown_call_args: usize,
}

#[derive(Debug, Clone)]
pub struct EscapeDiagnostic {
    pub local: LocalId,
    pub class: EscapeClass,
    pub reason: String,
}

#[derive(Debug, Clone, Default)]
pub struct EscapeAnalysis {
    pub pointer_locals: BTreeSet<LocalId>,
    pub aliases: BTreeMap<LocalId, LocalId>,
    pub reasons: BTreeMap<LocalId, BTreeSet<EscapeReason>>,
    pub counts: EscapeCounts,
    pub diagnostics: Vec<EscapeDiagnostic>,
}

impl EscapeAnalysis {
    pub fn canonical_local(&self, local: LocalId) -> LocalId {
        let mut current = local;
        let mut seen = BTreeSet::new();
        while let Some(next) = self.aliases.get(&current).copied() {
            if !seen.insert(current) {
                break;
            }
            current = next;
        }
        current
    }

    pub fn class_for(&self, local: LocalId) -> EscapeClass {
        let root = self.canonical_local(local);
        let Some(reasons) = self.reasons.get(&root) else {
            return EscapeClass::NonEscaping;
        };
        if reasons.contains(&EscapeReason::Returned) {
            EscapeClass::Returned
        } else if reasons.contains(&EscapeReason::StoredToContainer) {
            EscapeClass::StoredToContainer
        } else if reasons.contains(&EscapeReason::StoredToObjectField) {
            EscapeClass::StoredToObjectField
        } else if reasons.contains(&EscapeReason::CapturedClosure) {
            EscapeClass::CapturedClosure
        } else if reasons.contains(&EscapeReason::TaskSpilled) {
            EscapeClass::TaskSpilled
        } else if reasons.contains(&EscapeReason::RuntimeCallbackArg) {
            EscapeClass::RuntimeCallbackArg
        } else if reasons.contains(&EscapeReason::UnknownCallArg) {
            EscapeClass::UnknownCallArg
        } else {
            EscapeClass::NonEscaping
        }
    }

    pub fn is_non_escaping(&self, local: LocalId) -> bool {
        self.class_for(local) == EscapeClass::NonEscaping
    }

    pub fn has_aliases(&self, root: LocalId) -> bool {
        self.aliases
            .keys()
            .any(|alias| self.canonical_local(*alias) == root)
    }
}

pub fn analyze_escape_v2(func: &MirFunction) -> EscapeAnalysis {
    let mut analysis = EscapeAnalysis::default();
    analysis.pointer_locals = func
        .locals
        .iter()
        .filter_map(|local| local.ty.is_pointer().then_some(local.id))
        .collect();

    if analysis.pointer_locals.is_empty() {
        return analysis;
    }

    collect_pointer_aliases(func, &mut analysis);

    for block in &func.blocks {
        for stmt in &block.stmts {
            let MirStmt::Assign(_, rvalue) = stmt;
            note_rvalue_escapes(rvalue, func, &mut analysis);
        }
        if let Some(term) = &block.terminator {
            note_terminator_escapes(term, func, &mut analysis);
        }
    }

    finalize_escape_analysis(&mut analysis);
    analysis
}

fn collect_pointer_aliases(func: &MirFunction, analysis: &mut EscapeAnalysis) {
    for block in &func.blocks {
        for stmt in &block.stmts {
            let MirStmt::Assign(dst, rvalue) = stmt;
            let MirRValue::Use(MirOperand::Local(src)) = rvalue else {
                continue;
            };
            if analysis.pointer_locals.contains(dst) && analysis.pointer_locals.contains(src) {
                analysis.aliases.insert(*dst, *src);
            }
        }
    }
}

fn note_rvalue_escapes(rvalue: &MirRValue, func: &MirFunction, analysis: &mut EscapeAnalysis) {
    match rvalue {
        MirRValue::Call { args, .. } => {
            mark_pointer_operands(args, func, analysis, EscapeReason::UnknownCallArg);
        }
        MirRValue::ClosureCall { closure, args, .. } => {
            mark_pointer_operand(closure, func, analysis, EscapeReason::CapturedClosure);
            mark_pointer_operands(args, func, analysis, EscapeReason::CapturedClosure);
        }
        MirRValue::RuntimeCall {
            func: callee, args, ..
        } => note_runtime_call_escapes(callee, args, func, analysis),
        _ => {}
    }
}

fn note_terminator_escapes(
    term: &MirTerminator,
    func: &MirFunction,
    analysis: &mut EscapeAnalysis,
) {
    if let MirTerminator::Return(operand) = term {
        mark_pointer_operand(operand, func, analysis, EscapeReason::Returned);
    }
}

fn note_runtime_call_escapes(
    callee: &str,
    args: &[MirOperand],
    func: &MirFunction,
    analysis: &mut EscapeAnalysis,
) {
    match callee {
        "talqor_list_push"
        | "talqor_intrinsic_list_push_reserved"
        | "talqor_list_set"
        | "talqor_tuple_set"
        | "talqor_dict_set" => {
            if let Some(value) = args.last() {
                mark_pointer_operand(value, func, analysis, EscapeReason::StoredToContainer);
            }
        }
        "talqor_obj_set" => {
            if let Some(value) = args.get(2) {
                mark_pointer_operand(value, func, analysis, EscapeReason::StoredToObjectField);
            }
        }
        "talqor_closure_set_env" => {
            if let Some(value) = args.get(2) {
                mark_pointer_operand(value, func, analysis, EscapeReason::CapturedClosure);
            }
        }
        "talqor_task_set_awaiting"
        | "talqor_task_set_result_i64"
        | "talqor_task_set_result_f64"
        | "talqor_task_set_local_i64"
        | "talqor_task_set_local_f64" => {
            for arg in args.iter().skip(1) {
                mark_pointer_operand(arg, func, analysis, EscapeReason::TaskSpilled);
            }
        }
        _ if runtime_call_borrows_args(callee)
            || runtime_call_allocates_without_arg_escape(callee) => {}
        _ => match classify_runtime_call(callee) {
            RuntimeEffect::Pure | RuntimeEffect::ReadOnly | RuntimeEffect::AllocOnly => {}
            RuntimeEffect::Impure | RuntimeEffect::MayRaise | RuntimeEffect::RetainRelease => {
                mark_pointer_operands(args, func, analysis, EscapeReason::RuntimeCallbackArg);
            }
        },
    }
}

fn runtime_call_borrows_args(callee: &str) -> bool {
    matches!(
        callee,
        "talqor_arc_retain"
            | "talqor_arc_release"
            | "talqor_obj_get"
            | "talqor_obj_get_f64"
            | "talqor_obj_set_f64"
            | "talqor_obj_set_tag"
            | "talqor_tuple_get_tag"
            | "talqor_tuple_get_data"
            | "talqor_tuple_get_data_f64"
            | "talqor_tuple_set_f64"
            | "talqor_tuple_len"
            | "talqor_closure_get_func"
            | "talqor_closure_get_env"
            | "talqor_closure_set_env"
            | "talqor_closure_set_env_tag"
            | "talqor_list_len"
            | "talqor_list_get_tag"
            | "talqor_list_get_data"
            | "talqor_list_get_data_f64"
            | "talqor_vec_len"
            | "talqor_vec_get"
            | "talqor_iter_from_list"
            | "talqor_iter_has_next"
            | "talqor_iter_next_tag"
            | "talqor_iter_next_data"
            | "talqor_intrinsic_list_len_known"
            | "talqor_intrinsic_list_iter_next_fast"
            | "talqor_intrinsic_vector_len_known"
            | "talqor_intrinsic_vector_get_unchecked_guarded"
            | "talqor_intrinsic_vector_load_unchecked"
    )
}

fn runtime_call_allocates_without_arg_escape(callee: &str) -> bool {
    matches!(
        callee,
        "talqor_obj_new"
            | "talqor_struct_new"
            | "talqor_tuple_new"
            | "talqor_list_new"
            | "talqor_list_with_capacity"
            | "talqor_vec_new"
            | "talqor_vec_with_capacity"
            | "talqor_iter_from_range"
            | "talqor_task_new"
            | "talqor_intrinsic_string_builder_new"
            | "talqor_intrinsic_task_ready_value"
    )
}

fn mark_pointer_operands(
    operands: &[MirOperand],
    func: &MirFunction,
    analysis: &mut EscapeAnalysis,
    reason: EscapeReason,
) {
    for operand in operands {
        mark_pointer_operand(operand, func, analysis, reason);
    }
}

fn mark_pointer_operand(
    operand: &MirOperand,
    func: &MirFunction,
    analysis: &mut EscapeAnalysis,
    reason: EscapeReason,
) {
    let MirOperand::Local(local) = operand else {
        return;
    };
    if !matches!(local_ty(func, *local), Some(ty) if ty.is_pointer()) {
        return;
    }
    let root = analysis.canonical_local(*local);
    analysis.reasons.entry(root).or_default().insert(reason);
}

fn local_ty(func: &MirFunction, local: LocalId) -> Option<TyKind> {
    func.locals.get(local as usize).map(|info| info.ty)
}

fn finalize_escape_analysis(analysis: &mut EscapeAnalysis) {
    let mut counts = EscapeCounts::default();
    let mut diagnostics = Vec::new();
    for local in &analysis.pointer_locals {
        if analysis.aliases.contains_key(local) {
            continue;
        }
        let class = analysis.class_for(*local);
        match class {
            EscapeClass::NonEscaping => counts.non_escaping += 1,
            EscapeClass::Returned => counts.returned += 1,
            EscapeClass::StoredToContainer => counts.stored_to_container += 1,
            EscapeClass::StoredToObjectField => counts.stored_to_object_field += 1,
            EscapeClass::CapturedClosure => counts.captured_closure += 1,
            EscapeClass::TaskSpilled => counts.task_spilled += 1,
            EscapeClass::RuntimeCallbackArg => counts.runtime_callback_args += 1,
            EscapeClass::UnknownCallArg => counts.unknown_call_args += 1,
        }
        let reason = analysis
            .reasons
            .get(local)
            .and_then(|reasons| reasons.iter().next().copied())
            .map(EscapeReason::label)
            .unwrap_or("no escaping use observed")
            .to_string();
        diagnostics.push(EscapeDiagnostic {
            local: *local,
            class,
            reason,
        });
    }
    analysis.counts = counts;
    analysis.diagnostics = diagnostics;
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::mir::{MirBlock, MirFuncSig, MirLocal};

    use super::*;

    fn function(stmts: Vec<MirStmt>, term: MirTerminator, locals: Vec<MirLocal>) -> MirFunction {
        MirFunction {
            name: "escape".to_string(),
            sig: MirFuncSig {
                params: vec![],
                return_ty: TyKind::Int64,
            },
            locals,
            blocks: vec![MirBlock {
                id: 0,
                stmts,
                terminator: Some(term),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        }
    }

    #[test]
    fn classifies_returned_and_non_escaping_pointer_locals() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "obj".to_string(),
                ty: TyKind::Object,
            },
            MirLocal {
                id: 1,
                name: "list".to_string(),
                ty: TyKind::List,
            },
        ];
        let func = function(
            vec![MirStmt::Assign(
                0,
                MirRValue::RuntimeCall {
                    func: "talqor_obj_new".to_string(),
                    args: vec![MirOperand::ConstInt(0), MirOperand::ConstInt(1)],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Object,
                },
            )],
            MirTerminator::Return(MirOperand::Local(1)),
            locals,
        );

        let escape = analyze_escape_v2(&func);
        assert_eq!(escape.class_for(0), EscapeClass::NonEscaping);
        assert_eq!(escape.class_for(1), EscapeClass::Returned);
    }

    #[test]
    fn classifies_values_stored_into_containers() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "list".to_string(),
                ty: TyKind::List,
            },
            MirLocal {
                id: 1,
                name: "value".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 2,
                name: "dummy".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let func = function(
            vec![MirStmt::Assign(
                2,
                MirRValue::RuntimeCall {
                    func: "talqor_list_push".to_string(),
                    args: vec![
                        MirOperand::Local(0),
                        MirOperand::ConstInt(crate::runtime::TAG_STRING),
                        MirOperand::Local(1),
                    ],
                    arg_types: vec![TyKind::List, TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            )],
            MirTerminator::ReturnVoid,
            locals,
        );

        let escape = analyze_escape_v2(&func);
        assert_eq!(escape.class_for(0), EscapeClass::NonEscaping);
        assert_eq!(escape.class_for(1), EscapeClass::StoredToContainer);
    }
}
