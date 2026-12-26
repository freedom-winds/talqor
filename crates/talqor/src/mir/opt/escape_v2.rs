use std::collections::{BTreeMap, BTreeSet};

use crate::hir::TyKind;
use crate::mir::{
    LocalId, MirFunction, MirOperand, MirRValue, MirStmt, MirTerminator, MirTypeLayout,
};

use super::call_summary::{ArgSet, CallSummary, ReturnAlias};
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
    analyze_escape_v2_with_context(func, None, None)
}

/// Escape analysis consulting optional interprocedural `CallSummary` facts and
/// `type_layouts` (skipping headerless value `struct`s and tracking `TyKind::Any`
/// locals explicitly per ADR 0014 §1.2).
pub fn analyze_escape_v2_with_context(
    func: &MirFunction,
    type_layouts: Option<&BTreeMap<String, MirTypeLayout>>,
    call_summaries: Option<&BTreeMap<String, CallSummary>>,
) -> EscapeAnalysis {
    let mut analysis = EscapeAnalysis::default();
    if !func
        .locals
        .iter()
        .any(|local| is_tracked_escape_ty(&local.ty, type_layouts))
    {
        return analysis;
    }

    collect_pointer_aliases(func, type_layouts, call_summaries, &mut analysis);
    if analysis.pointer_locals.is_empty() {
        return analysis;
    }

    for block in &func.blocks {
        for stmt in &block.stmts {
            let MirStmt::Assign(_, rvalue) = stmt;
            note_rvalue_escapes(rvalue, call_summaries, &mut analysis);
        }
        if let Some(term) = &block.terminator {
            note_terminator_escapes(term, &mut analysis);
        }
    }

    finalize_escape_analysis(&mut analysis);
    analysis
}

fn is_tracked_escape_ty(
    ty: &TyKind,
    type_layouts: Option<&BTreeMap<String, MirTypeLayout>>,
) -> bool {
    if *ty == TyKind::Any {
        return true;
    }
    if !ty.is_pointer() {
        return false;
    }
    if let (Some(layouts), TyKind::Class(name)) = (type_layouts, ty) {
        if layouts.get(name).is_some_and(|layout| layout.is_structure) {
            return false;
        }
    }
    true
}

fn find_alias_root(parents: &mut BTreeMap<LocalId, LocalId>, local: LocalId) -> LocalId {
    let parent = *parents.entry(local).or_insert(local);
    if parent == local {
        return local;
    }
    let root = find_alias_root(parents, parent);
    parents.insert(local, root);
    root
}

fn union_alias_locals(parents: &mut BTreeMap<LocalId, LocalId>, a: LocalId, b: LocalId) {
    let root_a = find_alias_root(parents, a);
    let root_b = find_alias_root(parents, b);
    if root_a != root_b {
        let min_root = root_a.min(root_b);
        let max_root = root_a.max(root_b);
        parents.insert(max_root, min_root);
    }
}

fn collect_pointer_aliases(
    func: &MirFunction,
    type_layouts: Option<&BTreeMap<String, MirTypeLayout>>,
    call_summaries: Option<&BTreeMap<String, CallSummary>>,
    analysis: &mut EscapeAnalysis,
) {
    let mut parents = BTreeMap::<LocalId, LocalId>::new();
    for local in &func.locals {
        parents.insert(local.id, local.id);
    }
    for block in &func.blocks {
        for stmt in &block.stmts {
            let MirStmt::Assign(dst, rvalue) = stmt;
            match rvalue {
                MirRValue::Use(MirOperand::Local(src)) => {
                    union_alias_locals(&mut parents, *dst, *src);
                }
                MirRValue::Call { func: callee, args, .. } => {
                    if let Some(summary) = call_summaries.and_then(|map| map.get(callee)) {
                        match summary.returns_alias_of {
                            ReturnAlias::Known(Some(idx)) => {
                                if let Some(MirOperand::Local(src)) = args.get(idx) {
                                    if matches!(local_ty(func, *dst), Some(ty) if is_tracked_escape_ty(ty, type_layouts)) {
                                        union_alias_locals(&mut parents, *dst, *src);
                                    }
                                }
                            }
                            ReturnAlias::Unknown => {
                                if matches!(local_ty(func, *dst), Some(ty) if is_tracked_escape_ty(ty, type_layouts)) {
                                    for arg in args {
                                        if let MirOperand::Local(src) = arg {
                                            if matches!(local_ty(func, *src), Some(ty) if is_tracked_escape_ty(ty, type_layouts)) {
                                                union_alias_locals(&mut parents, *dst, *src);
                                            }
                                        }
                                    }
                                }
                            }
                            ReturnAlias::Known(None) => {}
                        }
                    }
                }
                _ => {}
            }
        }
    }

    let all_locals = parents.keys().copied().collect::<Vec<_>>();
    let mut components = BTreeMap::<LocalId, BTreeSet<LocalId>>::new();
    for local in all_locals {
        let root = find_alias_root(&mut parents, local);
        components.entry(root).or_default().insert(local);
    }

    for (root, members) in components {
        let has_pointer = members
            .iter()
            .any(|id| matches!(local_ty(func, *id), Some(ty) if is_tracked_escape_ty(ty, type_layouts)));
        if !has_pointer {
            continue;
        }
        let canonical = *members.iter().next().unwrap_or(&root);
        for member in members {
            analysis.pointer_locals.insert(member);
            if member != canonical {
                analysis.aliases.insert(member, canonical);
            }
        }
    }
}

fn note_rvalue_escapes(
    rvalue: &MirRValue,
    call_summaries: Option<&BTreeMap<String, CallSummary>>,
    analysis: &mut EscapeAnalysis,
) {
    match rvalue {
        MirRValue::Call { func, args, .. } => {
            if let Some(summary) = call_summaries.and_then(|map| map.get(func)) {
                match &summary.escapes_args {
                    ArgSet::Known(indices) => {
                        for &idx in indices {
                            if let Some(arg) = args.get(idx) {
                                mark_pointer_operand(arg, analysis, EscapeReason::UnknownCallArg);
                            }
                        }
                    }
                    ArgSet::Unknown => {
                        mark_pointer_operands(args, analysis, EscapeReason::UnknownCallArg);
                    }
                }
            } else {
                mark_pointer_operands(args, analysis, EscapeReason::UnknownCallArg);
            }
        }
        MirRValue::ClosureCall { closure, args, .. } => {
            mark_pointer_operand(closure, analysis, EscapeReason::CapturedClosure);
            mark_pointer_operands(args, analysis, EscapeReason::CapturedClosure);
        }
        MirRValue::VirtualCall { receiver, args, .. } => {
            mark_pointer_operand(receiver, analysis, EscapeReason::UnknownCallArg);
            mark_pointer_operands(args, analysis, EscapeReason::UnknownCallArg);
        }
        MirRValue::RuntimeCall {
            func: callee, args, ..
        } => note_runtime_call_escapes(callee, args, analysis),
        _ => {}
    }
}

fn note_terminator_escapes(term: &MirTerminator, analysis: &mut EscapeAnalysis) {
    if let MirTerminator::Return(operand) = term {
        mark_pointer_operand(operand, analysis, EscapeReason::Returned);
    }
}

fn note_runtime_call_escapes(callee: &str, args: &[MirOperand], analysis: &mut EscapeAnalysis) {
    match callee {
        "talqor_append"
        | "talqor_list_push"
        | "talqor_intrinsic_list_push_reserved"
        | "talqor_list_set"
        | "talqor_list_set_f64"
        | "talqor_tuple_set" => {
            if let Some(value) = args.last() {
                mark_pointer_operand(value, analysis, EscapeReason::StoredToContainer);
            }
        }
        "talqor_dict_set" => {
            for arg in args.iter().skip(1) {
                mark_pointer_operand(arg, analysis, EscapeReason::StoredToContainer);
            }
        }
        "talqor_weak_store" => {
            for arg in args.iter().skip(1) {
                mark_pointer_operand(arg, analysis, EscapeReason::StoredToContainer);
            }
        }
        "talqor_obj_set" | "talqor_intrinsic_mem_store_i64" | "talqor_obj_store_weak" => {
            if let Some(value) = args.get(2) {
                mark_pointer_operand(value, analysis, EscapeReason::StoredToObjectField);
            }
        }
        "talqor_weak_downgrade" => {
            if let Some(target) = args.first() {
                mark_pointer_operand(target, analysis, EscapeReason::StoredToContainer);
            }
        }
        "talqor_intrinsic_obj_store_ptr" => {
            if let Some(value) = args.get(3) {
                mark_pointer_operand(value, analysis, EscapeReason::StoredToObjectField);
            }
        }
        "talqor_intrinsic_typed_list_store_ptr" => {
            if let Some(value) = args.get(3) {
                mark_pointer_operand(value, analysis, EscapeReason::StoredToContainer);
            }
        }
        "talqor_typed_list_push_ptr" => {
            if let Some(value) = args.get(2) {
                mark_pointer_operand(value, analysis, EscapeReason::StoredToContainer);
            }
        }
        "talqor_typed_list_fill_i64" => {
            let should_mark = match args.first() {
                Some(MirOperand::ConstInt(tag)) => crate::runtime::is_arc_tag(*tag),
                _ => true,
            };
            if should_mark {
                if let Some(value) = args.get(1) {
                    mark_pointer_operand(value, analysis, EscapeReason::StoredToContainer);
                }
            }
        }
        "talqor_list_fill_dynamic" => {
            if let Some(value) = args.get(1) {
                mark_pointer_operand(value, analysis, EscapeReason::StoredToContainer);
            }
        }
        "talqor_module_const_set" => {
            if let Some(value) = args.get(2) {
                mark_pointer_operand(value, analysis, EscapeReason::StoredToContainer);
            }
        }
        "talqor_closure_set_env" => {
            if let Some(value) = args.get(2) {
                mark_pointer_operand(value, analysis, EscapeReason::CapturedClosure);
            }
        }
        "talqor_task_set_local_ptr" => {
            if let Some(value) = args.get(3) {
                mark_pointer_operand(value, analysis, EscapeReason::TaskSpilled);
            }
        }
        "talqor_task_set_awaiting"
        | "talqor_task_set_result_i64"
        | "talqor_task_set_result_f64"
        | "talqor_task_set_local_i64"
        | "talqor_task_set_local_f64" => {
            for arg in args.iter().skip(1) {
                mark_pointer_operand(arg, analysis, EscapeReason::TaskSpilled);
            }
        }
        _ if runtime_call_borrows_args(callee)
            || runtime_call_allocates_without_arg_escape(callee) => {}
        _ => match classify_runtime_call(callee) {
            RuntimeEffect::Pure | RuntimeEffect::ReadOnly | RuntimeEffect::AllocOnly => {}
            RuntimeEffect::Impure | RuntimeEffect::MayRaise | RuntimeEffect::RetainRelease => {
                mark_pointer_operands(args, analysis, EscapeReason::RuntimeCallbackArg);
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
            | "talqor_list_push_f64"
            | "talqor_list_set_f64"
            | "talqor_dict_len"
            | "talqor_dict_get_tag"
            | "talqor_dict_get_data"
            | "talqor_dict_get_data_f64"
            | "talqor_dict_set_f64"
            | "talqor_vec_len"
            | "talqor_vec_get"
            | "talqor_vec_set"
            | "talqor_vec_push"
            | "talqor_iter_from_list"
            | "talqor_iter_has_next"
            | "talqor_iter_next_tag"
            | "talqor_iter_next_data"
            | "talqor_intrinsic_list_len_known"
            | "talqor_intrinsic_list_iter_next_fast"
            | "talqor_intrinsic_buffer_i64_push_unchecked"
            | "talqor_intrinsic_buffer_f64_push_unchecked"
            | "talqor_intrinsic_buffer_bool_push_unchecked"
            | "talqor_intrinsic_buffer_i64_clear"
            | "talqor_intrinsic_vector_len_known"
            | "talqor_intrinsic_vector_get_unchecked_guarded"
            | "talqor_intrinsic_vector_load_unchecked"
            | "talqor_intrinsic_mem_load_i64"
            | "talqor_intrinsic_mem_load_f64"
            | "talqor_intrinsic_obj_load_ptr"
            | "talqor_intrinsic_mem_store_f64"
            | "talqor_intrinsic_struct_box"
            | "talqor_intrinsic_struct_unbox"
            | "talqor_intrinsic_typed_list_load_i64"
            | "talqor_intrinsic_typed_list_load_f64"
            | "talqor_intrinsic_typed_list_load_ptr"
            | "talqor_intrinsic_typed_list_store_i64"
            | "talqor_intrinsic_typed_list_store_f64"
            | "talqor_typed_list_push_i64"
            | "talqor_typed_list_push_f64"
            | "talqor_list_clone_to_dynamic"
            | "talqor_list_clone_to_typed"
            | "talqor_list_cast_from_tagged"
            | "talqor_str_byte_len"
            | "talqor_str_byte_at"
            | "talqor_str_byte_slice"
            | "talqor_str_byte_slice_checked"
            | "talqor_str_char_at"
            | "talqor_module_const_get"
            | "talqor_module_const_get_tag"
            | "talqor_set_any_arg_tag"
            | "talqor_take_any_arg_tag"
            | "talqor_set_any_ret_tag"
            | "talqor_take_any_ret_tag"
            | "talqor_weak_load"
            | "talqor_obj_load_weak"
            | "talqor_gc_collect"
            | "talqor_gc_collect_if_pending"
            | "talqor_sscc_oracle_bind"
            | "talqor_sscc_oracle_snapshot"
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
            | "talqor_typed_list_with_capacity"
            | "talqor_typed_list_fill_f64"
            | "talqor_vec_new"
            | "talqor_vec_with_capacity"
            | "talqor_iter_from_range"
            | "talqor_task_new"
            | "talqor_intrinsic_string_builder_new"
            | "talqor_intrinsic_obj_alloc_fixed"
            | "talqor_intrinsic_struct_stack_alloc"
    )
}

fn mark_pointer_operands(
    operands: &[MirOperand],
    analysis: &mut EscapeAnalysis,
    reason: EscapeReason,
) {
    for operand in operands {
        mark_pointer_operand(operand, analysis, reason);
    }
}

fn mark_pointer_operand(
    operand: &MirOperand,
    analysis: &mut EscapeAnalysis,
    reason: EscapeReason,
) {
    let MirOperand::Local(local) = operand else {
        return;
    };
    if !analysis.pointer_locals.contains(local) {
        return;
    }
    let root = analysis.canonical_local(*local);
    analysis.reasons.entry(root).or_default().insert(reason);
}

fn local_ty(func: &MirFunction, local: LocalId) -> Option<&TyKind> {
    func.locals.get(local as usize).map(|info| &info.ty)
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
                ty: TyKind::untyped_list(),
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
                ty: TyKind::untyped_list(),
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
                    arg_types: vec![TyKind::untyped_list(), TyKind::Int64, TyKind::Int64],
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

    #[test]
    fn vec_set_and_dict_numeric_accessors_borrow_containers() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "vec".to_string(),
                ty: TyKind::Vector,
            },
            MirLocal {
                id: 1,
                name: "dict".to_string(),
                ty: TyKind::Dict,
            },
            MirLocal {
                id: 2,
                name: "key".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 3,
                name: "out".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 4,
                name: "fout".to_string(),
                ty: TyKind::Float64,
            },
        ];
        let func = function(
            vec![
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_vec_set".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            MirOperand::ConstFloat(1.5),
                        ],
                        arg_types: vec![TyKind::Vector, TyKind::Int64, TyKind::Float64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_dict_set_f64".to_string(),
                        args: vec![
                            MirOperand::Local(1),
                            MirOperand::Local(2),
                            MirOperand::ConstFloat(2.5),
                        ],
                        arg_types: vec![TyKind::Dict, TyKind::String, TyKind::Float64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_dict_len".to_string(),
                        args: vec![MirOperand::Local(1)],
                        arg_types: vec![TyKind::Dict],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_dict_get_tag".to_string(),
                        args: vec![MirOperand::Local(1), MirOperand::Local(2)],
                        arg_types: vec![TyKind::Dict, TyKind::String],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_dict_get_data".to_string(),
                        args: vec![MirOperand::Local(1), MirOperand::Local(2)],
                        arg_types: vec![TyKind::Dict, TyKind::String],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    4,
                    MirRValue::RuntimeCall {
                        func: "talqor_dict_get_data_f64".to_string(),
                        args: vec![MirOperand::Local(1), MirOperand::Local(2)],
                        arg_types: vec![TyKind::Dict, TyKind::String],
                        ret_ty: TyKind::Float64,
                    },
                ),
            ],
            MirTerminator::Return(MirOperand::ConstInt(0)),
            locals,
        );

        let escape = analyze_escape_v2(&func);
        assert_eq!(escape.class_for(0), EscapeClass::NonEscaping);
        assert_eq!(escape.class_for(1), EscapeClass::NonEscaping);
    }

    #[test]
    fn tracks_untyped_int64_copies_multi_defs_and_two_cycles_symmetrically() {
        let locals = vec![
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
                name: "merged".to_string(),
                ty: TyKind::untyped_list(),
            },
            MirLocal {
                id: 3,
                name: "raw_i64".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 4,
                name: "cycle_x".to_string(),
                ty: TyKind::Vector,
            },
            MirLocal {
                id: 5,
                name: "cycle_y".to_string(),
                ty: TyKind::Vector,
            },
            MirLocal {
                id: 6,
                name: "sink".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let func = function(
            vec![
                // Multi-def: merged = a; merged = b
                MirStmt::Assign(2, MirRValue::Use(MirOperand::Local(0))),
                MirStmt::Assign(2, MirRValue::Use(MirOperand::Local(1))),
                // Untyped i64 copy: raw_i64 = merged, then leaked to Call
                MirStmt::Assign(3, MirRValue::Use(MirOperand::Local(2))),
                MirStmt::Assign(
                    6,
                    MirRValue::Call {
                        func: "leak".to_string(),
                        args: vec![MirOperand::Local(3)],
                        ret_ty: TyKind::Int64,
                    },
                ),
                // 2-cycle: cycle_x = cycle_y; cycle_y = cycle_x
                MirStmt::Assign(4, MirRValue::Use(MirOperand::Local(5))),
                MirStmt::Assign(5, MirRValue::Use(MirOperand::Local(4))),
            ],
            MirTerminator::Return(MirOperand::ConstInt(0)),
            locals,
        );

        let escape = analyze_escape_v2(&func);
        assert!(escape.pointer_locals.contains(&3));
        assert_eq!(escape.canonical_local(0), 0);
        assert_eq!(escape.canonical_local(1), 0);
        assert_eq!(escape.canonical_local(2), 0);
        assert_eq!(escape.canonical_local(3), 0);
        assert_eq!(escape.class_for(0), EscapeClass::UnknownCallArg);
        assert_eq!(escape.class_for(1), EscapeClass::UnknownCallArg);
        assert_eq!(escape.class_for(3), EscapeClass::UnknownCallArg);

        assert_eq!(escape.canonical_local(4), 4);
        assert_eq!(escape.canonical_local(5), 4);
        assert_eq!(escape.class_for(4), EscapeClass::NonEscaping);
        assert_eq!(escape.counts.unknown_call_args, 1);
        assert_eq!(escape.counts.non_escaping, 1);
    }

    #[test]
    fn list_set_f64_and_nominal_class_borrow_without_escaping() {
        let class_ty = TyKind::Class("Point".to_string());
        let list_f64_ty = TyKind::list_of(TyKind::Float64);
        let locals = vec![
            MirLocal {
                id: 0,
                name: "xs".to_string(),
                ty: list_f64_ty.clone(),
            },
            MirLocal {
                id: 1,
                name: "pt".to_string(),
                ty: class_ty.clone(),
            },
            MirLocal {
                id: 2,
                name: "sink".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let func = function(
            vec![
                MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_list_set_f64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            MirOperand::ConstFloat(3.25),
                        ],
                        arg_types: vec![list_f64_ty, TyKind::Int64, TyKind::Float64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_obj_get".to_string(),
                        args: vec![MirOperand::Local(1), MirOperand::ConstInt(0)],
                        arg_types: vec![class_ty, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
            ],
            MirTerminator::Return(MirOperand::ConstInt(0)),
            locals,
        );

        let escape = analyze_escape_v2(&func);
        assert_eq!(escape.class_for(0), EscapeClass::NonEscaping);
        assert_eq!(escape.class_for(1), EscapeClass::NonEscaping);
    }

    #[test]
    fn fixed_layout_intrinsics_borrow_receiver_and_escape_only_stored_pointers() {
        let node_ty = TyKind::Class("Node".to_string());
        let locals = vec![
            MirLocal {
                id: 0,
                name: "receiver".to_string(),
                ty: node_ty.clone(),
            },
            MirLocal {
                id: 1,
                name: "stored_ptr".to_string(),
                ty: node_ty.clone(),
            },
            MirLocal {
                id: 2,
                name: "stored_i64_ptr".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 3,
                name: "task_spilled".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 4,
                name: "task".to_string(),
                ty: TyKind::Task,
            },
            MirLocal {
                id: 5,
                name: "sink".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 6,
                name: "fsink".to_string(),
                ty: TyKind::Float64,
            },
        ];
        let func = function(
            vec![
                MirStmt::Assign(
                    0,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_obj_alloc_fixed".to_string(),
                        args: vec![MirOperand::ConstInt(1), MirOperand::ConstInt(32)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_obj_store_ptr".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(16),
                            MirOperand::ConstInt(24),
                            MirOperand::Local(1),
                            MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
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
                MirStmt::Assign(
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_store_i64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(32),
                            MirOperand::Local(2),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_store_f64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(40),
                            MirOperand::ConstFloat(1.0),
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
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_load_i64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(32),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    6,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_load_f64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(40),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Float64,
                    },
                ),
                MirStmt::Assign(
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_obj_load_ptr".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(16),
                            MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_set_local_ptr".to_string(),
                        args: vec![
                            MirOperand::Local(4),
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(crate::runtime::TAG_STRING),
                            MirOperand::Local(3),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
            ],
            MirTerminator::Return(MirOperand::ConstInt(0)),
            locals,
        );

        let escape = analyze_escape_v2(&func);
        assert_eq!(escape.class_for(0), EscapeClass::NonEscaping);
        assert_eq!(escape.class_for(1), EscapeClass::StoredToObjectField);
        assert_eq!(escape.class_for(2), EscapeClass::StoredToObjectField);
        assert_eq!(escape.class_for(3), EscapeClass::TaskSpilled);
        assert_eq!(escape.class_for(4), EscapeClass::NonEscaping);
    }

    #[test]
    fn typed_list_calls_borrow_containers_and_escape_only_stored_elements() {
        let node_ty = TyKind::Class("Node".to_string());
        let list_node_ty = TyKind::list_of(node_ty.clone());
        let locals = vec![
            MirLocal {
                id: 0,
                name: "xs".to_string(),
                ty: list_node_ty,
            },
            MirLocal {
                id: 1,
                name: "pushed_node".to_string(),
                ty: node_ty.clone(),
            },
            MirLocal {
                id: 2,
                name: "stored_node".to_string(),
                ty: node_ty.clone(),
            },
            MirLocal {
                id: 3,
                name: "filled_node".to_string(),
                ty: node_ty.clone(),
            },
            MirLocal {
                id: 4,
                name: "dyn_filled_node".to_string(),
                ty: node_ty,
            },
            MirLocal {
                id: 5,
                name: "sink".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 6,
                name: "fsink".to_string(),
                ty: TyKind::Float64,
            },
        ];
        let func = function(
            vec![
                MirStmt::Assign(
                    0,
                    MirRValue::RuntimeCall {
                        func: "talqor_typed_list_with_capacity".to_string(),
                        args: vec![
                            MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                            MirOperand::ConstInt(4),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_typed_list_push_ptr".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                            MirOperand::Local(1),
                            MirOperand::ConstInt(1),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_typed_list_store_ptr".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                            MirOperand::Local(2),
                            MirOperand::ConstInt(1),
                            MirOperand::ConstInt(1),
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
                MirStmt::Assign(
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_typed_list_fill_i64".to_string(),
                        args: vec![
                            MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                            MirOperand::Local(3),
                            MirOperand::ConstInt(2),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_list_fill_dynamic".to_string(),
                        args: vec![
                            MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                            MirOperand::Local(4),
                            MirOperand::ConstInt(2),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_typed_list_load_ptr".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_list_clone_to_dynamic".to_string(),
                        args: vec![MirOperand::Local(0)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    6,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_typed_list_load_f64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Float64,
                    },
                ),
            ],
            MirTerminator::Return(MirOperand::ConstInt(0)),
            locals,
        );

        let escape = analyze_escape_v2(&func);
        assert_eq!(escape.class_for(0), EscapeClass::NonEscaping);
        assert_eq!(escape.class_for(1), EscapeClass::StoredToContainer);
        assert_eq!(escape.class_for(2), EscapeClass::StoredToContainer);
        assert_eq!(escape.class_for(3), EscapeClass::StoredToContainer);
        assert_eq!(escape.class_for(4), EscapeClass::StoredToContainer);
    }

    #[test]
    fn string_byte_ops_do_not_escape_input_and_module_const_set_escapes_value() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "src".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 1,
                name: "sliced".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 2,
                name: "ch".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 3,
                name: "const_val".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 4,
                name: "loaded_const".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 5,
                name: "sink".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let func = function(
            vec![
                MirStmt::Assign(
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_str_byte_len".to_string(),
                        args: vec![MirOperand::Local(0)],
                        arg_types: vec![TyKind::String],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_str_byte_at".to_string(),
                        args: vec![MirOperand::Local(0), MirOperand::ConstInt(0)],
                        arg_types: vec![TyKind::String, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_str_byte_slice".to_string(),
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
                    1,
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
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_set_any_arg_tag".to_string(),
                        args: vec![
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(crate::runtime::TAG_STRING),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_take_any_arg_tag".to_string(),
                        args: vec![MirOperand::ConstInt(0)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_set_any_ret_tag".to_string(),
                        args: vec![MirOperand::ConstInt(crate::runtime::TAG_STRING)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_take_any_ret_tag".to_string(),
                        args: vec![],
                        arg_types: vec![],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_str_char_at".to_string(),
                        args: vec![MirOperand::Local(0), MirOperand::ConstInt(0)],
                        arg_types: vec![TyKind::String, TyKind::Int64],
                        ret_ty: TyKind::String,
                    },
                ),
                MirStmt::Assign(
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_module_const_set".to_string(),
                        args: vec![
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(crate::runtime::TAG_STRING),
                            MirOperand::Local(3),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    4,
                    MirRValue::RuntimeCall {
                        func: "talqor_module_const_get".to_string(),
                        args: vec![MirOperand::ConstInt(0)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::String,
                    },
                ),
                MirStmt::Assign(
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_module_const_get_tag".to_string(),
                        args: vec![MirOperand::ConstInt(0)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
            ],
            MirTerminator::Return(MirOperand::ConstInt(0)),
            locals,
        );

        let escape = analyze_escape_v2(&func);
        assert_eq!(escape.class_for(0), EscapeClass::NonEscaping);
        assert_eq!(escape.class_for(1), EscapeClass::NonEscaping);
        assert_eq!(escape.class_for(2), EscapeClass::NonEscaping);
        assert_eq!(escape.class_for(3), EscapeClass::StoredToContainer);
        assert_eq!(escape.class_for(4), EscapeClass::NonEscaping);
    }

    #[test]
    fn weak_helpers_escape_downgraded_targets_while_borrowing_receivers_and_weak_handles() {
        let node_ty = TyKind::Class("Node".to_string());
        let weak_node_ty = TyKind::nullable(node_ty.clone());
        let locals = vec![
            MirLocal {
                id: 0,
                name: "receiver".to_string(),
                ty: node_ty.clone(),
            },
            MirLocal {
                id: 1,
                name: "downgraded_target".to_string(),
                ty: node_ty.clone(),
            },
            MirLocal {
                id: 2,
                name: "stored_weak_target".to_string(),
                ty: node_ty,
            },
            MirLocal {
                id: 3,
                name: "weak_cb".to_string(),
                ty: weak_node_ty.clone(),
            },
            MirLocal {
                id: 4,
                name: "upgraded".to_string(),
                ty: weak_node_ty,
            },
            MirLocal {
                id: 5,
                name: "sink".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let func = function(
            vec![
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_weak_downgrade".to_string(),
                        args: vec![MirOperand::Local(1)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    4,
                    MirRValue::RuntimeCall {
                        func: "talqor_weak_load".to_string(),
                        args: vec![MirOperand::Local(3)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_obj_store_weak".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(24),
                            MirOperand::Local(2),
                            MirOperand::ConstInt(1),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    4,
                    MirRValue::RuntimeCall {
                        func: "talqor_obj_load_weak".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(24),
                            MirOperand::ConstInt(1),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_gc_collect".to_string(),
                        args: vec![],
                        arg_types: vec![],
                        ret_ty: TyKind::Int64,
                    },
                ),
            ],
            MirTerminator::Return(MirOperand::ConstInt(0)),
            locals,
        );

        let escape = analyze_escape_v2(&func);
        assert!(escape.is_non_escaping(0));
        assert!(!escape.is_non_escaping(1));
        assert_eq!(escape.class_for(1), EscapeClass::StoredToContainer);
        assert!(!escape.is_non_escaping(2));
        assert_eq!(escape.class_for(2), EscapeClass::StoredToObjectField);
        assert!(escape.is_non_escaping(3));
        assert!(escape.is_non_escaping(4));
    }

    #[test]
    fn escape_v2_tracks_any_skips_value_structs_and_consults_call_summary() {
        let mut layouts = BTreeMap::new();
        layouts.insert(
            "Point".to_string(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Point".to_string(),
                type_id: 1,
                is_structure: true,
                header_bytes: 0,
                num_slots: 1,
                byte_size: 8,
                flags: crate::runtime::META_IS_STRUCTURE | crate::runtime::META_NO_ARC_SLOTS,
                slot_tags: vec![crate::runtime::TAG_INT],
                fields: vec![],
            },
        );
        let mut summaries = BTreeMap::new();
        summaries.insert(
            "read_only_helper".to_string(),
            CallSummary {
                effects: super::super::call_summary::EffectSummary {
                    reads: true,
                    ..Default::default()
                },
                returns_fresh: false,
                returns_alias_of: super::super::call_summary::ReturnAlias::known_none(),
                escapes_args: ArgSet::empty(),
            },
        );
        let func = function(
            vec![
                MirStmt::Assign(
                    3,
                    MirRValue::Call {
                        func: "read_only_helper".to_string(),
                        args: vec![MirOperand::Local(0)],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::Call {
                        func: "unknown_sink".to_string(),
                        args: vec![MirOperand::Local(1)],
                        ret_ty: TyKind::Int64,
                    },
                ),
            ],
            MirTerminator::Return(MirOperand::ConstInt(0)),
            vec![
                MirLocal {
                    id: 0,
                    name: "s".to_string(),
                    ty: TyKind::String,
                },
                MirLocal {
                    id: 1,
                    name: "dyn_val".to_string(),
                    ty: TyKind::Any,
                },
                MirLocal {
                    id: 2,
                    name: "pt".to_string(),
                    ty: TyKind::Class("Point".to_string()),
                },
                MirLocal {
                    id: 3,
                    name: "tmp".to_string(),
                    ty: TyKind::Int64,
                },
            ],
        );
        let escape = analyze_escape_v2_with_context(&func, Some(&layouts), Some(&summaries));
        assert!(escape.is_non_escaping(0));
        assert!(!escape.is_non_escaping(1));
        assert!(!escape.pointer_locals.contains(&2));

        // `returns_alias_of: Known(Some(0))` unions `dst` with `arg0` even when `escapes_args` is empty.
        summaries.insert(
            "identity_borrowed".to_string(),
            CallSummary {
                effects: super::super::call_summary::EffectSummary::default(),
                returns_fresh: false,
                returns_alias_of: ReturnAlias::known_parameter(0),
                escapes_args: ArgSet::empty(),
            },
        );
        let alias_fn = function(
            vec![MirStmt::Assign(
                1,
                MirRValue::Call {
                    func: "identity_borrowed".to_string(),
                    args: vec![MirOperand::Local(0)],
                    ret_ty: TyKind::String,
                },
            )],
            MirTerminator::Return(MirOperand::Local(1)),
            vec![
                MirLocal {
                    id: 0,
                    name: "src".to_string(),
                    ty: TyKind::String,
                },
                MirLocal {
                    id: 1,
                    name: "ret".to_string(),
                    ty: TyKind::String,
                },
            ],
        );
        let alias_escape = analyze_escape_v2_with_context(&alias_fn, Some(&layouts), Some(&summaries));
        assert_eq!(alias_escape.class_for(0), EscapeClass::Returned);
    }
}
