use std::collections::BTreeMap;

use crate::hir::TyKind;
use crate::mir::{LocalId, MirFunction, MirOperand, MirRValue, MirStmt};

use super::effect::{classify_runtime_call, RuntimeEffect};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum RuntimeShape {
    KnownList { element_tag: Option<i64> },
    FixedVector,
    String,
    StringBuilderCandidate,
    ShortLivedObject,
    Iterator,
    Task,
    Unknown,
}

impl RuntimeShape {
    pub const fn label(&self) -> &'static str {
        match self {
            Self::KnownList { .. } => "known_list",
            Self::FixedVector => "fixed_vector",
            Self::String => "string",
            Self::StringBuilderCandidate => "string_builder_candidate",
            Self::ShortLivedObject => "short_lived_object",
            Self::Iterator => "iterator",
            Self::Task => "task",
            Self::Unknown => "unknown",
        }
    }

    pub const fn is_known(&self) -> bool {
        !matches!(self, Self::Unknown)
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ShapeCounts {
    pub known_lists: usize,
    pub fixed_vectors: usize,
    pub strings: usize,
    pub string_builder_candidates: usize,
    pub short_lived_objects: usize,
    pub iterators: usize,
    pub tasks: usize,
    pub unknown: usize,
    pub invalidations: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShapeDiagnostic {
    pub local: LocalId,
    pub shape: RuntimeShape,
    pub reason: String,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ShapeAnalysis {
    pub local_shapes: BTreeMap<LocalId, RuntimeShape>,
    pub diagnostics: Vec<ShapeDiagnostic>,
    pub counts: ShapeCounts,
    baseline_shapes: BTreeMap<LocalId, RuntimeShape>,
}

pub fn analyze_shapes(func: &MirFunction) -> ShapeAnalysis {
    let mut analysis = initial_shape_analysis(func);

    for block in &func.blocks {
        for stmt in &block.stmts {
            apply_shape_statement(&mut analysis, stmt);
        }
    }

    analysis.counts = count_shapes(&analysis.local_shapes, analysis.counts.invalidations);
    analysis
}

pub fn initial_shape_analysis(func: &MirFunction) -> ShapeAnalysis {
    let mut analysis = ShapeAnalysis::default();

    for local in &func.locals {
        if let Some(baseline) = baseline_container_shape(&local.ty) {
            analysis.baseline_shapes.insert(local.id, baseline);
        }
        if let Some(shape) = shape_from_ty(&local.ty) {
            record_shape(
                &mut analysis,
                local.id,
                shape,
                format!("local type {:?}", local.ty),
            );
        }
    }

    analysis
}

pub fn apply_shape_statement(analysis: &mut ShapeAnalysis, stmt: &MirStmt) {
    let MirStmt::Assign(dst, rvalue) = stmt;
    if let Some(shape) = infer_rvalue_shape(rvalue, analysis) {
        record_shape(
            analysis,
            *dst,
            shape,
            shape_reason_for_rvalue(rvalue).to_string(),
        );
    }

    if let MirRValue::RuntimeCall { func, .. } = rvalue {
        if is_shape_barrier_runtime_call(func) {
            invalidate_known_shapes(
                analysis,
                format!("invalidated by shape barrier runtime call {}", func),
            );
        }
    } else if matches!(
        rvalue,
        MirRValue::Call { .. } | MirRValue::VirtualCall { .. } | MirRValue::ClosureCall { .. }
    ) {
        invalidate_known_shapes(
            analysis,
            "invalidated by unknown direct/closure call".to_string(),
        );
    }
}

pub fn operand_shape<'a>(
    analysis: &'a ShapeAnalysis,
    operand: &MirOperand,
) -> Option<&'a RuntimeShape> {
    match operand {
        MirOperand::Local(local) => analysis.local_shapes.get(local),
        MirOperand::ConstInt(_) | MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => None,
    }
}

pub fn operand_has_shape(
    analysis: &ShapeAnalysis,
    operand: &MirOperand,
    expected: impl std::borrow::Borrow<TyKind>,
) -> bool {
    operand_has_shape_ref(analysis, operand, expected.borrow())
}

fn operand_has_shape_ref(
    analysis: &ShapeAnalysis,
    operand: &MirOperand,
    expected: &TyKind,
) -> bool {
    match expected {
        TyKind::List(_) => matches!(
            operand_shape(analysis, operand),
            Some(RuntimeShape::KnownList { .. })
        ),
        TyKind::Vector => matches!(
            operand_shape(analysis, operand),
            Some(RuntimeShape::FixedVector)
        ),
        TyKind::String => matches!(
            operand_shape(analysis, operand),
            Some(RuntimeShape::String | RuntimeShape::StringBuilderCandidate)
        ),
        TyKind::Object | TyKind::Class(_) | TyKind::Enum(_) => matches!(
            operand_shape(analysis, operand),
            Some(RuntimeShape::ShortLivedObject)
        ),
        TyKind::Iterator => matches!(
            operand_shape(analysis, operand),
            Some(RuntimeShape::Iterator)
        ),
        TyKind::Task => matches!(operand_shape(analysis, operand), Some(RuntimeShape::Task)),
        TyKind::Nullable(_) | TyKind::Any => true,
        _ => true,
    }
}

fn baseline_container_shape(ty: &TyKind) -> Option<RuntimeShape> {
    match ty {
        TyKind::List(_) => Some(RuntimeShape::KnownList { element_tag: None }),
        TyKind::Vector => Some(RuntimeShape::FixedVector),
        TyKind::Iterator => Some(RuntimeShape::Iterator),
        TyKind::Task => Some(RuntimeShape::Task),
        TyKind::Nullable(_) | TyKind::Any => None,
        _ => None,
    }
}

fn shape_from_ty(ty: &TyKind) -> Option<RuntimeShape> {
    match ty {
        TyKind::List(_) => Some(RuntimeShape::KnownList { element_tag: None }),
        TyKind::Vector => Some(RuntimeShape::FixedVector),
        TyKind::String => Some(RuntimeShape::String),
        TyKind::Iterator => Some(RuntimeShape::Iterator),
        TyKind::Task => Some(RuntimeShape::Task),
        TyKind::Nullable(_) | TyKind::Any => None,
        _ => None,
    }
}

fn infer_rvalue_shape(rvalue: &MirRValue, analysis: &ShapeAnalysis) -> Option<RuntimeShape> {
    match rvalue {
        MirRValue::Use(MirOperand::Local(local)) => analysis.local_shapes.get(local).cloned(),
        MirRValue::Use(_) => None,
        MirRValue::StringLit(_)
        | MirRValue::ImmortalStringLit(_)
        | MirRValue::StrFromInt(_)
        | MirRValue::StrFromFloat(_)
        | MirRValue::StrConcat(_, _) => Some(RuntimeShape::String),
        MirRValue::StringBuilderAppendLiteral { .. } => Some(RuntimeShape::StringBuilderCandidate),
        MirRValue::RuntimeCall { func, args, .. } => runtime_call_shape(func, args),
        MirRValue::Call { .. }
        | MirRValue::VirtualCall { .. }
        | MirRValue::ClosureCall { .. }
        | MirRValue::FuncAddr(_)
        | MirRValue::BinaryOp(_, _, _, _)
        | MirRValue::UnaryOp(_, _, _)
        | MirRValue::PrintInt(_)
        | MirRValue::PrintFloat(_)
        | MirRValue::PrintBool(_)
        | MirRValue::PrintStr(_)
        | MirRValue::PowInt(_, _)
        | MirRValue::PowFloat(_, _) => None,
    }
}

fn runtime_call_shape(func: &str, _args: &[MirOperand]) -> Option<RuntimeShape> {
    match func {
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
        | "talqor_intrinsic_buffer_i64_new"
        | "talqor_intrinsic_buffer_f64_new"
        | "talqor_intrinsic_buffer_bool_new"
        | "talqor_intrinsic_buffer_i64_clear" => {
            Some(RuntimeShape::KnownList { element_tag: None })
        }
        "talqor_vec_new"
        | "talqor_vec_with_capacity"
        | "talqor_vec_from_list"
        | "talqor_vec_add"
        | "talqor_vec_sub"
        | "talqor_vec_scale" => Some(RuntimeShape::FixedVector),
        "talqor_str_from_int"
        | "talqor_str_from_float"
        | "talqor_str_from_bool"
        | "talqor_str_concat"
        | "talqor_str_lit"
        | "talqor_str_upper"
        | "talqor_str_lower"
        | "talqor_str_trim"
        | "talqor_str_replace"
        | "talqor_str_byte_slice"
        | "talqor_str_byte_slice_checked"
        | "talqor_str_char_at" => Some(RuntimeShape::String),
        "talqor_intrinsic_string_builder_new"
        | "talqor_intrinsic_string_builder_append_literal"
        | "talqor_intrinsic_string_builder_append_value"
        | "talqor_intrinsic_string_builder_append_int"
        | "talqor_intrinsic_string_builder_append_float"
        | "talqor_intrinsic_string_builder_append_bool" => {
            Some(RuntimeShape::StringBuilderCandidate)
        }
        "talqor_intrinsic_string_builder_finish" => Some(RuntimeShape::String),
        "talqor_obj_new"
        | "talqor_struct_new"
        | "talqor_intrinsic_obj_alloc_fixed"
        | "talqor_intrinsic_struct_stack_alloc"
        | "talqor_intrinsic_struct_box" => Some(RuntimeShape::ShortLivedObject),
        "talqor_iter_from_list" | "talqor_iter_from_range" | "talqor_iter_end" => {
            Some(RuntimeShape::Iterator)
        }
        "talqor_task_new" | "talqor_timer_new" | "talqor_io_read_line_async" => {
            Some(RuntimeShape::Task)
        }
        _ => None,
    }
}

fn shape_reason_for_rvalue(rvalue: &MirRValue) -> &'static str {
    match rvalue {
        MirRValue::Use(_) => "propagated through assignment",
        MirRValue::StringLit(_) | MirRValue::ImmortalStringLit(_) => "string literal",
        MirRValue::StrFromInt(_) | MirRValue::StrFromFloat(_) | MirRValue::StrConcat(_, _) => {
            "string operation"
        }
        MirRValue::StringBuilderAppendLiteral { .. } => "string builder literal append",
        MirRValue::RuntimeCall { .. } => "runtime shape summary",
        _ => "no shape summary",
    }
}

fn record_shape(analysis: &mut ShapeAnalysis, local: LocalId, shape: RuntimeShape, reason: String) {
    match analysis.local_shapes.get(&local).cloned() {
        Some(RuntimeShape::String) if shape == RuntimeShape::StringBuilderCandidate => {
            analysis.local_shapes.insert(local, shape.clone());
            analysis.diagnostics.push(ShapeDiagnostic {
                local,
                shape,
                reason,
            });
        }
        Some(RuntimeShape::StringBuilderCandidate) if shape == RuntimeShape::String => {
            analysis.local_shapes.insert(local, shape.clone());
            analysis.diagnostics.push(ShapeDiagnostic {
                local,
                shape,
                reason,
            });
        }
        Some(existing) if existing != shape && existing.is_known() && shape.is_known() => {
            analysis.local_shapes.insert(local, RuntimeShape::Unknown);
            analysis.counts.invalidations += 1;
            analysis.diagnostics.push(ShapeDiagnostic {
                local,
                shape: RuntimeShape::Unknown,
                reason: format!(
                    "invalidated conflicting shapes {} vs {} ({})",
                    existing.label(),
                    shape.label(),
                    reason
                ),
            });
        }
        Some(existing) if existing == shape => {}
        _ => {
            analysis.local_shapes.insert(local, shape.clone());
            analysis.diagnostics.push(ShapeDiagnostic {
                local,
                shape,
                reason,
            });
        }
    }
}

fn invalidate_known_shapes(analysis: &mut ShapeAnalysis, reason: String) {
    let locals = analysis
        .local_shapes
        .iter()
        .filter_map(|(local, shape)| shape.is_known().then_some((*local, shape.clone())))
        .collect::<Vec<_>>();

    for (local, current_shape) in locals {
        if let Some(baseline) = analysis.baseline_shapes.get(&local).cloned() {
            if current_shape.label() == baseline.label() {
                if current_shape != baseline {
                    analysis.local_shapes.insert(local, baseline.clone());
                    analysis.counts.invalidations += 1;
                    analysis.diagnostics.push(ShapeDiagnostic {
                        local,
                        shape: baseline,
                        reason: reason.clone(),
                    });
                }
                continue;
            }
        }
        analysis.local_shapes.insert(local, RuntimeShape::Unknown);
        analysis.counts.invalidations += 1;
        analysis.diagnostics.push(ShapeDiagnostic {
            local,
            shape: RuntimeShape::Unknown,
            reason: reason.clone(),
        });
    }
}

fn is_shape_barrier_runtime_call(func: &str) -> bool {
    if func.starts_with("talqor_py_") || func.starts_with("talqor_io_") {
        return true;
    }
    if func.starts_with("talqor_list_")
        || func.starts_with("talqor_typed_list_")
        || func.starts_with("talqor_vec_")
        || func.starts_with("talqor_str_")
        || func.starts_with("talqor_iter_")
        || func.starts_with("talqor_module_const_")
        || func.starts_with("talqor_set_any_")
        || func.starts_with("talqor_take_any_")
        || func.starts_with("talqor_weak_")
        || func == "talqor_obj_load_weak"
        || func == "talqor_obj_store_weak"
        || func == "talqor_gc_collect"
        || func == "talqor_gc_collect_if_pending"
        || func == "talqor_sscc_oracle_bind"
        || func == "talqor_sscc_oracle_snapshot"
        || func == "talqor_append"
        || func == "talqor_len"
    {
        return false;
    }
    classify_runtime_call(func) == RuntimeEffect::Impure
        && !func.starts_with("talqor_print_")
        && !func.starts_with("talqor_write_")
        && !func.starts_with("talqor_task_")
        && !func.starts_with("talqor_timer_")
        && !func.starts_with("talqor_intrinsic_")
}

fn count_shapes(
    local_shapes: &BTreeMap<LocalId, RuntimeShape>,
    invalidations: usize,
) -> ShapeCounts {
    let mut counts = ShapeCounts {
        invalidations,
        ..ShapeCounts::default()
    };
    for shape in local_shapes.values() {
        match shape {
            RuntimeShape::KnownList { .. } => counts.known_lists += 1,
            RuntimeShape::FixedVector => counts.fixed_vectors += 1,
            RuntimeShape::String => counts.strings += 1,
            RuntimeShape::StringBuilderCandidate => counts.string_builder_candidates += 1,
            RuntimeShape::ShortLivedObject => counts.short_lived_objects += 1,
            RuntimeShape::Iterator => counts.iterators += 1,
            RuntimeShape::Task => counts.tasks += 1,
            RuntimeShape::Unknown => counts.unknown += 1,
        }
    }
    counts
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::hir::TyKind;
    use crate::mir::{MirBlock, MirFuncSig, MirFunction, MirLocal, MirTerminator};

    use super::*;

    fn shape_test_function(stmts: Vec<MirStmt>) -> MirFunction {
        MirFunction {
            name: "shape_test".to_string(),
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
                    name: "ys".to_string(),
                    ty: TyKind::Vector,
                },
                MirLocal {
                    id: 2,
                    name: "s".to_string(),
                    ty: TyKind::String,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts,
                terminator: Some(MirTerminator::ReturnVoid),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        }
    }

    #[test]
    fn classifies_runtime_container_shapes() {
        let func = shape_test_function(vec![
            MirStmt::Assign(
                0,
                MirRValue::RuntimeCall {
                    func: "talqor_list_with_capacity".to_string(),
                    args: vec![MirOperand::ConstInt(4)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::untyped_list(),
                },
            ),
            MirStmt::Assign(
                1,
                MirRValue::RuntimeCall {
                    func: "talqor_vec_with_capacity".to_string(),
                    args: vec![MirOperand::ConstInt(4)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Vector,
                },
            ),
            MirStmt::Assign(2, MirRValue::StringLit("talqor".to_string())),
        ]);
        let shapes = analyze_shapes(&func);
        assert!(matches!(
            shapes.local_shapes.get(&0),
            Some(RuntimeShape::KnownList { .. })
        ));
        assert_eq!(
            shapes.local_shapes.get(&1),
            Some(&RuntimeShape::FixedVector)
        );
        assert_eq!(shapes.local_shapes.get(&2), Some(&RuntimeShape::String));
    }

    #[test]
    fn invalidates_conflicting_assignments() {
        let func = shape_test_function(vec![
            MirStmt::Assign(2, MirRValue::StringLit("x".to_string())),
            MirStmt::Assign(
                2,
                MirRValue::RuntimeCall {
                    func: "talqor_vec_new".to_string(),
                    args: vec![],
                    arg_types: vec![],
                    ret_ty: TyKind::Vector,
                },
            ),
        ]);
        let shapes = analyze_shapes(&func);
        assert_eq!(shapes.local_shapes.get(&2), Some(&RuntimeShape::Unknown));
        assert_eq!(shapes.counts.invalidations, 1);
    }

    #[test]
    fn call_barrier_preserves_static_container_baselines_and_drops_transient_shapes() {
        let mut func = MirFunction {
            name: "shape_barrier".to_string(),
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
                    name: "vec".to_string(),
                    ty: TyKind::Vector,
                },
                MirLocal {
                    id: 2,
                    name: "iter".to_string(),
                    ty: TyKind::Iterator,
                },
                MirLocal {
                    id: 3,
                    name: "task".to_string(),
                    ty: TyKind::Task,
                },
                MirLocal {
                    id: 4,
                    name: "builder".to_string(),
                    ty: TyKind::String,
                },
                MirLocal {
                    id: 5,
                    name: "obj".to_string(),
                    ty: TyKind::Object,
                },
                MirLocal {
                    id: 6,
                    name: "untyped_list".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 7,
                    name: "call_res".to_string(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_string_builder_new".to_string(),
                            args: vec![MirOperand::ConstInt(16)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::String,
                        },
                    ),
                    MirStmt::Assign(
                        5,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_new".to_string(),
                            args: vec![MirOperand::ConstInt(0), MirOperand::ConstInt(1)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Object,
                        },
                    ),
                    MirStmt::Assign(
                        6,
                        MirRValue::RuntimeCall {
                            func: "talqor_list_new".to_string(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::untyped_list(),
                        },
                    ),
                ],
                terminator: Some(MirTerminator::ReturnVoid),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };

        let mut shapes = initial_shape_analysis(&func);
        shapes.local_shapes.insert(
            0,
            RuntimeShape::KnownList {
                element_tag: Some(crate::runtime::TAG_INT),
            },
        );
        for stmt in &func.blocks[0].stmts {
            apply_shape_statement(&mut shapes, stmt);
        }
        let call_stmt = MirStmt::Assign(
            7,
            MirRValue::Call {
                func: "helper".to_string(),
                args: vec![],
                ret_ty: TyKind::Int64,
            },
        );
        func.blocks[0].stmts.push(call_stmt.clone());
        apply_shape_statement(&mut shapes, &call_stmt);

        assert_eq!(
            shapes.local_shapes.get(&0),
            Some(&RuntimeShape::KnownList { element_tag: None })
        );
        assert_eq!(
            shapes.local_shapes.get(&1),
            Some(&RuntimeShape::FixedVector)
        );
        assert_eq!(shapes.local_shapes.get(&2), Some(&RuntimeShape::Iterator));
        assert_eq!(shapes.local_shapes.get(&3), Some(&RuntimeShape::Task));
        assert_eq!(shapes.local_shapes.get(&4), Some(&RuntimeShape::Unknown));
        assert_eq!(shapes.local_shapes.get(&5), Some(&RuntimeShape::Unknown));
        assert_eq!(shapes.local_shapes.get(&6), Some(&RuntimeShape::Unknown));
    }

    #[test]
    fn buffer_new_and_clear_intrinsics_produce_known_list_shape() {
        for callee in [
            "talqor_intrinsic_buffer_i64_new",
            "talqor_intrinsic_buffer_f64_new",
            "talqor_intrinsic_buffer_bool_new",
            "talqor_intrinsic_buffer_i64_clear",
        ] {
            let func = shape_test_function(vec![MirStmt::Assign(
                0,
                MirRValue::RuntimeCall {
                    func: callee.to_string(),
                    args: vec![MirOperand::ConstInt(8)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::untyped_list(),
                },
            )]);
            let shapes = analyze_shapes(&func);
            assert_eq!(
                shapes.local_shapes.get(&0),
                Some(&RuntimeShape::KnownList { element_tag: None })
            );
        }
    }

    #[test]
    fn fixed_object_and_struct_alloc_intrinsics_produce_short_lived_object_shape() {
        for (callee, args, arg_types) in [
            (
                "talqor_intrinsic_obj_alloc_fixed",
                vec![MirOperand::ConstInt(1), MirOperand::ConstInt(16)],
                vec![TyKind::Int64, TyKind::Int64],
            ),
            (
                "talqor_intrinsic_struct_stack_alloc",
                vec![
                    MirOperand::ConstInt(1),
                    MirOperand::ConstInt(16),
                    MirOperand::ConstInt(8),
                ],
                vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
            ),
            (
                "talqor_intrinsic_struct_box",
                vec![MirOperand::ConstInt(0), MirOperand::ConstInt(1)],
                vec![TyKind::Int64, TyKind::Int64],
            ),
        ] {
            let func = MirFunction {
                name: "alloc_shape".to_string(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Void,
                },
                locals: vec![MirLocal {
                    id: 0,
                    name: "obj".to_string(),
                    ty: TyKind::Class("Point".to_string()),
                }],
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: vec![MirStmt::Assign(
                        0,
                        MirRValue::RuntimeCall {
                            func: callee.to_string(),
                            args,
                            arg_types,
                            ret_ty: TyKind::Int64,
                        },
                    )],
                    terminator: Some(MirTerminator::ReturnVoid),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            };
            let shapes = analyze_shapes(&func);
            assert_eq!(
                shapes.local_shapes.get(&0),
                Some(&RuntimeShape::ShortLivedObject)
            );
        }
    }

    #[test]
    fn typed_list_constructors_produce_known_list_and_pushes_do_not_act_as_shape_barriers() {
        for callee in [
            "talqor_typed_list_with_capacity",
            "talqor_typed_list_fill_i64",
            "talqor_typed_list_fill_f64",
            "talqor_list_fill_dynamic",
            "talqor_list_clone_to_dynamic",
            "talqor_list_clone_to_typed",
            "talqor_list_cast_from_tagged",
        ] {
            let func = MirFunction {
                name: "typed_list_shape".to_string(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Void,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "xs".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 1,
                        name: "obj".to_string(),
                        ty: TyKind::Object,
                    },
                    MirLocal {
                        id: 2,
                        name: "sink".to_string(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign(
                            0,
                            MirRValue::RuntimeCall {
                                func: callee.to_string(),
                                args: vec![MirOperand::ConstInt(0), MirOperand::ConstInt(4)],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            1,
                            MirRValue::RuntimeCall {
                                func: "talqor_obj_new".to_string(),
                                args: vec![MirOperand::ConstInt(0), MirOperand::ConstInt(1)],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Object,
                            },
                        ),
                        MirStmt::Assign(
                            2,
                            MirRValue::RuntimeCall {
                                func: "talqor_typed_list_push_i64".to_string(),
                                args: vec![MirOperand::Local(0), MirOperand::ConstInt(42)],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                    ],
                    terminator: Some(MirTerminator::ReturnVoid),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            };
            let shapes = analyze_shapes(&func);
            assert_eq!(
                shapes.local_shapes.get(&0),
                Some(&RuntimeShape::KnownList { element_tag: None })
            );
            assert_eq!(
                shapes.local_shapes.get(&1),
                Some(&RuntimeShape::ShortLivedObject),
                "talqor_typed_list_push_* must not wipe transient object shape facts"
            );
        }
    }

    #[test]
    fn string_byte_slice_and_char_at_produce_string_shape_and_module_consts_preserve_shapes() {
        let func = MirFunction {
            name: "str_and_module_const_shapes".to_string(),
            sig: MirFuncSig {
                params: vec![],
                return_ty: TyKind::Void,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "src".to_string(),
                    ty: TyKind::String,
                },
                MirLocal {
                    id: 1,
                    name: "sliced".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 2,
                    name: "ch".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 3,
                    name: "obj".to_string(),
                    ty: TyKind::Object,
                },
                MirLocal {
                    id: 4,
                    name: "sink".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 5,
                    name: "checked_sliced".to_string(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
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
                        5,
                        MirRValue::RuntimeCall {
                            func: "talqor_str_byte_slice_checked".to_string(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(1),
                            ],
                            arg_types: vec![TyKind::String, TyKind::Int64, TyKind::Int64],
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
                        3,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_new".to_string(),
                            args: vec![MirOperand::ConstInt(0), MirOperand::ConstInt(1)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Object,
                        },
                    ),
                    MirStmt::Assign(
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_module_const_set".to_string(),
                            args: vec![
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(crate::runtime::TAG_INT),
                                MirOperand::ConstInt(42),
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
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        4,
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
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_take_any_arg_tag".to_string(),
                            args: vec![MirOperand::ConstInt(0)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_set_any_ret_tag".to_string(),
                            args: vec![MirOperand::ConstInt(crate::runtime::TAG_INT)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_take_any_ret_tag".to_string(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                ],
                terminator: Some(MirTerminator::ReturnVoid),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };
        let shapes = analyze_shapes(&func);
        assert_eq!(shapes.local_shapes.get(&1), Some(&RuntimeShape::String));
        assert_eq!(shapes.local_shapes.get(&5), Some(&RuntimeShape::String));
        assert_eq!(shapes.local_shapes.get(&2), Some(&RuntimeShape::String));
        assert_eq!(
            shapes.local_shapes.get(&3),
            Some(&RuntimeShape::ShortLivedObject)
        );
    }

    #[test]
    fn weak_reference_and_gc_collect_calls_do_not_invalidate_known_shapes() {
        let func = MirFunction {
            name: "weak_and_gc_shapes".to_string(),
            sig: MirFuncSig {
                params: vec![],
                return_ty: TyKind::Void,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "obj".to_string(),
                    ty: TyKind::Class("Node".to_string()),
                },
                MirLocal {
                    id: 1,
                    name: "w".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 2,
                    name: "loaded".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 3,
                    name: "sink".to_string(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(
                        0,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_obj_alloc_fixed".to_string(),
                            args: vec![MirOperand::ConstInt(1), MirOperand::ConstInt(2)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        1,
                        MirRValue::RuntimeCall {
                            func: "talqor_weak_downgrade".to_string(),
                            args: vec![MirOperand::Local(0)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        2,
                        MirRValue::RuntimeCall {
                            func: "talqor_weak_load".to_string(),
                            args: vec![MirOperand::Local(1)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        3,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_store_weak".to_string(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt(24),
                                MirOperand::Local(0),
                                MirOperand::ConstInt(1),
                            ],
                            arg_types: vec![
                                TyKind::Int64,
                                TyKind::Int64,
                                TyKind::Int64,
                                TyKind::Int64,
                            ],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        2,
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
                        3,
                        MirRValue::RuntimeCall {
                            func: "talqor_gc_collect".to_string(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                ],
                terminator: Some(MirTerminator::ReturnVoid),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };

        let shapes = analyze_shapes(&func);
        assert_eq!(
            shapes.local_shapes.get(&0),
            Some(&RuntimeShape::ShortLivedObject)
        );
        assert_eq!(shapes.counts.invalidations, 0);
    }

    #[test]
    fn typed_class_and_float_list_locals_preserve_known_list_shape_across_calls() {
        let func = MirFunction {
            name: "typed_list_baselines".to_string(),
            sig: MirFuncSig {
                params: vec![
                    TyKind::list_of(TyKind::Class("Body".to_string())),
                    TyKind::list_of(TyKind::Float64),
                ],
                return_ty: TyKind::Void,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "bodies".to_string(),
                    ty: TyKind::list_of(TyKind::Class("Body".to_string())),
                },
                MirLocal {
                    id: 1,
                    name: "masses".to_string(),
                    ty: TyKind::list_of(TyKind::Float64),
                },
                MirLocal {
                    id: 2,
                    name: "nullable_bodies".to_string(),
                    ty: TyKind::nullable(TyKind::list_of(TyKind::Class("Body".to_string()))),
                },
                MirLocal {
                    id: 3,
                    name: "sink".to_string(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![MirStmt::Assign(
                    3,
                    MirRValue::Call {
                        func: "step".to_string(),
                        args: vec![],
                        ret_ty: TyKind::Int64,
                    },
                )],
                terminator: Some(MirTerminator::ReturnVoid),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };

        let shapes = analyze_shapes(&func);
        assert!(operand_has_shape(
            &shapes,
            &MirOperand::Local(0),
            TyKind::untyped_list()
        ));
        assert!(operand_has_shape(
            &shapes,
            &MirOperand::Local(1),
            TyKind::untyped_list()
        ));
        assert!(!operand_has_shape(
            &shapes,
            &MirOperand::Local(2),
            TyKind::untyped_list()
        ));
    }
}
