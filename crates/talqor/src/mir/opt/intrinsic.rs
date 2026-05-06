use crate::hir::TyKind;
use crate::mir::{MirModule, MirRValue, MirStmt};

use super::effect::RuntimeEffect;
use super::pass::{MirPass, PassContext, PassResult};
use super::shape::{analyze_shapes, operand_has_shape};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum MirRuntimeIntrinsic {
    ListLenKnown,
    ListPushReserved,
    ListIterNextFast,
    ListBorrowedSliceHit,
    ListGetDataFusedI64,
    ListPipelineFusionHit,
    VectorLenKnown,
    VectorBorrowedSliceHit,
    VectorGetUncheckedGuarded,
    StringBuilderNew,
    StringBuilderAppendLiteral,
    StringBuilderAppendValue,
    StringBuilderAppendInt,
    StringBuilderAppendFloat,
    StringBuilderAppendBool,
    StringBuilderFinish,
    TaskReadyValue,
    TaskAwaitReadyFast,
    TaskElisionHit,
    JsonLiteralSpecializationHit,
}

impl MirRuntimeIntrinsic {
    pub const ALL: &'static [Self] = &[
        Self::ListLenKnown,
        Self::ListPushReserved,
        Self::ListIterNextFast,
        Self::ListBorrowedSliceHit,
        Self::ListGetDataFusedI64,
        Self::ListPipelineFusionHit,
        Self::VectorLenKnown,
        Self::VectorBorrowedSliceHit,
        Self::VectorGetUncheckedGuarded,
        Self::StringBuilderNew,
        Self::StringBuilderAppendLiteral,
        Self::StringBuilderAppendValue,
        Self::StringBuilderAppendInt,
        Self::StringBuilderAppendFloat,
        Self::StringBuilderAppendBool,
        Self::StringBuilderFinish,
        Self::TaskReadyValue,
        Self::TaskAwaitReadyFast,
        Self::TaskElisionHit,
        Self::JsonLiteralSpecializationHit,
    ];

    pub const fn name(self) -> &'static str {
        match self {
            Self::ListLenKnown => "list_len_known",
            Self::ListPushReserved => "list_push_reserved",
            Self::ListIterNextFast => "list_iter_next_fast",
            Self::ListBorrowedSliceHit => "list_borrowed_slice_hit",
            Self::ListGetDataFusedI64 => "list_get_data_fused_i64",
            Self::ListPipelineFusionHit => "list_pipeline_fusion_hit",
            Self::VectorLenKnown => "vector_len_known",
            Self::VectorBorrowedSliceHit => "vector_borrowed_slice_hit",
            Self::VectorGetUncheckedGuarded => "vector_get_unchecked_guarded",
            Self::StringBuilderNew => "string_builder_new",
            Self::StringBuilderAppendLiteral => "string_builder_append_literal",
            Self::StringBuilderAppendValue => "string_builder_append_value",
            Self::StringBuilderAppendInt => "string_builder_append_int",
            Self::StringBuilderAppendFloat => "string_builder_append_float",
            Self::StringBuilderAppendBool => "string_builder_append_bool",
            Self::StringBuilderFinish => "string_builder_finish",
            Self::TaskReadyValue => "task_ready_value",
            Self::TaskAwaitReadyFast => "task_await_ready_fast",
            Self::TaskElisionHit => "task_elision_hit",
            Self::JsonLiteralSpecializationHit => "json_literal_specialization_hit",
        }
    }

    pub const fn runtime_name(self) -> &'static str {
        match self {
            Self::ListLenKnown => "talqor_intrinsic_list_len_known",
            Self::ListPushReserved => "talqor_intrinsic_list_push_reserved",
            Self::ListIterNextFast => "talqor_intrinsic_list_iter_next_fast",
            Self::ListBorrowedSliceHit => "talqor_intrinsic_list_borrowed_slice_hit",
            Self::ListGetDataFusedI64 => "talqor_intrinsic_list_get_data_fused_i64",
            Self::ListPipelineFusionHit => "talqor_intrinsic_list_pipeline_fusion_hit",
            Self::VectorLenKnown => "talqor_intrinsic_vector_len_known",
            Self::VectorBorrowedSliceHit => "talqor_intrinsic_vector_borrowed_slice_hit",
            Self::VectorGetUncheckedGuarded => "talqor_intrinsic_vector_get_unchecked_guarded",
            Self::StringBuilderNew => "talqor_intrinsic_string_builder_new",
            Self::StringBuilderAppendLiteral => "talqor_intrinsic_string_builder_append_literal",
            Self::StringBuilderAppendValue => "talqor_intrinsic_string_builder_append_value",
            Self::StringBuilderAppendInt => "talqor_intrinsic_string_builder_append_int",
            Self::StringBuilderAppendFloat => "talqor_intrinsic_string_builder_append_float",
            Self::StringBuilderAppendBool => "talqor_intrinsic_string_builder_append_bool",
            Self::StringBuilderFinish => "talqor_intrinsic_string_builder_finish",
            Self::TaskReadyValue => "talqor_intrinsic_task_ready_value",
            Self::TaskAwaitReadyFast => "talqor_intrinsic_task_await_ready_fast",
            Self::TaskElisionHit => "talqor_intrinsic_task_elision_hit",
            Self::JsonLiteralSpecializationHit => {
                "talqor_intrinsic_json_literal_specialization_hit"
            }
        }
    }

    pub const fn fallback_runtime_name(self) -> &'static str {
        match self {
            Self::ListLenKnown => "talqor_list_len",
            Self::ListPushReserved => "talqor_list_push",
            Self::ListIterNextFast => "talqor_iter_next_data",
            Self::ListBorrowedSliceHit => "talqor_list_len",
            Self::ListGetDataFusedI64 => "talqor_list_get_data",
            Self::ListPipelineFusionHit => "talqor_list_len",
            Self::VectorLenKnown => "talqor_vec_len",
            Self::VectorBorrowedSliceHit => "talqor_vec_len",
            Self::VectorGetUncheckedGuarded => "talqor_vec_get",
            Self::StringBuilderNew => "talqor_str_lit",
            Self::StringBuilderAppendLiteral => "talqor_str_concat",
            Self::StringBuilderAppendValue => "talqor_str_concat",
            Self::StringBuilderAppendInt => "talqor_str_from_int",
            Self::StringBuilderAppendFloat => "talqor_str_from_float",
            Self::StringBuilderAppendBool => "talqor_str_from_bool",
            Self::StringBuilderFinish => "talqor_str_lit",
            Self::TaskReadyValue => "talqor_task_new",
            Self::TaskAwaitReadyFast => "talqor_task_await_result",
            Self::TaskElisionHit => "talqor_task_run",
            Self::JsonLiteralSpecializationHit => "talqor_json_dumps_dict",
        }
    }

    pub fn arg_types(self) -> &'static [TyKind] {
        match self {
            Self::ListLenKnown => &[TyKind::List],
            Self::ListPushReserved => &[TyKind::List, TyKind::Int64, TyKind::Int64],
            Self::ListIterNextFast => &[TyKind::Iterator],
            Self::ListBorrowedSliceHit => &[TyKind::List],
            Self::ListGetDataFusedI64 => &[TyKind::List, TyKind::Int64],
            Self::ListPipelineFusionHit => &[TyKind::Int64],
            Self::VectorLenKnown => &[TyKind::Vector],
            Self::VectorBorrowedSliceHit => &[TyKind::Vector],
            Self::VectorGetUncheckedGuarded => &[TyKind::Vector, TyKind::Int64],
            Self::StringBuilderNew => &[TyKind::Int64],
            Self::StringBuilderAppendLiteral => &[TyKind::String, TyKind::Int64, TyKind::Int64],
            Self::StringBuilderAppendValue => &[TyKind::String, TyKind::String],
            Self::StringBuilderAppendInt => &[TyKind::String, TyKind::Int64],
            Self::StringBuilderAppendFloat => &[TyKind::String, TyKind::Float64],
            Self::StringBuilderAppendBool => &[TyKind::String, TyKind::Bool],
            Self::StringBuilderFinish => &[TyKind::String],
            Self::TaskReadyValue => &[TyKind::Int64, TyKind::Int64],
            Self::TaskAwaitReadyFast => &[TyKind::Task, TyKind::Task],
            Self::TaskElisionHit => &[TyKind::Int64],
            Self::JsonLiteralSpecializationHit => &[TyKind::Int64],
        }
    }

    pub const fn ret_ty(self) -> TyKind {
        match self {
            Self::ListLenKnown => TyKind::Int64,
            Self::ListPushReserved => TyKind::Void,
            Self::ListIterNextFast => TyKind::Int64,
            Self::ListBorrowedSliceHit => TyKind::Int64,
            Self::ListGetDataFusedI64 => TyKind::Int64,
            Self::ListPipelineFusionHit => TyKind::Int64,
            Self::VectorLenKnown => TyKind::Int64,
            Self::VectorBorrowedSliceHit => TyKind::Int64,
            Self::VectorGetUncheckedGuarded => TyKind::Float64,
            Self::StringBuilderNew => TyKind::String,
            Self::StringBuilderAppendLiteral => TyKind::String,
            Self::StringBuilderAppendValue => TyKind::String,
            Self::StringBuilderAppendInt => TyKind::String,
            Self::StringBuilderAppendFloat => TyKind::String,
            Self::StringBuilderAppendBool => TyKind::String,
            Self::StringBuilderFinish => TyKind::String,
            Self::TaskReadyValue => TyKind::Task,
            Self::TaskAwaitReadyFast => TyKind::Int64,
            Self::TaskElisionHit => TyKind::Int64,
            Self::JsonLiteralSpecializationHit => TyKind::Int64,
        }
    }

    pub const fn effect(self) -> RuntimeEffect {
        match self {
            Self::ListLenKnown
            | Self::VectorLenKnown
            | Self::ListGetDataFusedI64
            | Self::VectorGetUncheckedGuarded
            | Self::StringBuilderFinish => RuntimeEffect::ReadOnly,
            Self::ListPushReserved
            | Self::ListIterNextFast
            | Self::ListBorrowedSliceHit
            | Self::ListPipelineFusionHit
            | Self::VectorBorrowedSliceHit
            | Self::StringBuilderAppendLiteral
            | Self::StringBuilderAppendValue
            | Self::StringBuilderAppendInt
            | Self::StringBuilderAppendFloat
            | Self::StringBuilderAppendBool
            | Self::TaskAwaitReadyFast
            | Self::TaskElisionHit
            | Self::JsonLiteralSpecializationHit => RuntimeEffect::Impure,
            Self::StringBuilderNew | Self::TaskReadyValue => RuntimeEffect::AllocOnly,
        }
    }

    pub fn from_runtime_name(name: &str) -> Option<Self> {
        Self::ALL
            .iter()
            .copied()
            .find(|intrinsic| intrinsic.runtime_name() == name)
    }

    pub fn from_generic_runtime_name(name: &str) -> Option<Self> {
        match name {
            "talqor_list_len" => Some(Self::ListLenKnown),
            "talqor_iter_next_data" => Some(Self::ListIterNextFast),
            "talqor_vec_len" => Some(Self::VectorLenKnown),
            _ => None,
        }
    }
}

pub fn is_intrinsic_runtime_call(name: &str) -> bool {
    MirRuntimeIntrinsic::from_runtime_name(name).is_some()
}

#[derive(Debug, Default)]
pub struct RuntimeIntrinsicRecognitionPass;

impl MirPass for RuntimeIntrinsicRecognitionPass {
    fn name(&self) -> &'static str {
        "runtime-intrinsic-recognition"
    }

    fn run(&self, module: &mut MirModule, ctx: &mut PassContext) -> PassResult {
        if !ctx.enable_runtime_intrinsics {
            return PassResult::unchanged();
        }

        let mut changed = false;
        for func in &mut module.functions {
            let shapes = analyze_shapes(func);
            for block in &mut func.blocks {
                for stmt in &mut block.stmts {
                    let MirStmt::Assign(_, rvalue) = stmt;
                    let MirRValue::RuntimeCall {
                        func,
                        args,
                        arg_types,
                        ret_ty,
                    } = rvalue
                    else {
                        continue;
                    };
                    if canonicalize_tagged_len(func, args, arg_types, ret_ty, &shapes) {
                        changed = true;
                        continue;
                    }
                    let Some(intrinsic) = MirRuntimeIntrinsic::from_generic_runtime_name(func)
                    else {
                        continue;
                    };
                    if intrinsic_args_are_valid(intrinsic, args, &shapes) {
                        *func = intrinsic.runtime_name().to_string();
                        *arg_types = intrinsic.arg_types().to_vec();
                        *ret_ty = intrinsic.ret_ty();
                        changed = true;
                    }
                }
            }
        }

        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

fn canonicalize_tagged_len(
    func: &mut String,
    args: &mut Vec<crate::mir::MirOperand>,
    arg_types: &mut Vec<TyKind>,
    ret_ty: &mut TyKind,
    shapes: &super::shape::ShapeAnalysis,
) -> bool {
    if func != "talqor_len" {
        return false;
    }
    let [crate::mir::MirOperand::ConstInt(tag), value] = args.as_slice() else {
        return false;
    };
    let intrinsic = match *tag {
        crate::runtime::TAG_LIST => MirRuntimeIntrinsic::ListLenKnown,
        crate::runtime::TAG_VECTOR => MirRuntimeIntrinsic::VectorLenKnown,
        _ => return false,
    };
    let expected_ty = intrinsic.arg_types()[0];
    if !operand_has_shape(shapes, value, expected_ty) {
        return false;
    }
    *func = intrinsic.runtime_name().to_string();
    *args = vec![value.clone()];
    *arg_types = intrinsic.arg_types().to_vec();
    *ret_ty = intrinsic.ret_ty();
    true
}

fn intrinsic_args_are_valid(
    intrinsic: MirRuntimeIntrinsic,
    args: &[crate::mir::MirOperand],
    shapes: &super::shape::ShapeAnalysis,
) -> bool {
    let expected = intrinsic.arg_types();
    args.len() == expected.len()
        && args
            .iter()
            .zip(expected.iter())
            .all(|(arg, ty)| operand_has_shape(shapes, arg, *ty))
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::mir::{MirBlock, MirFuncSig, MirFunction, MirLocal, MirOperand, MirTerminator};

    use super::*;

    #[test]
    fn intrinsic_runtime_names_round_trip() {
        for intrinsic in MirRuntimeIntrinsic::ALL {
            assert_eq!(
                MirRuntimeIntrinsic::from_runtime_name(intrinsic.runtime_name()),
                Some(*intrinsic)
            );
            assert!(!intrinsic.name().is_empty());
        }
    }

    #[test]
    fn vector_get_signature_is_backend_neutral() {
        let intrinsic = MirRuntimeIntrinsic::VectorGetUncheckedGuarded;
        assert_eq!(intrinsic.arg_types(), &[TyKind::Vector, TyKind::Int64]);
        assert_eq!(intrinsic.ret_ty(), TyKind::Float64);
        assert_eq!(intrinsic.effect(), RuntimeEffect::ReadOnly);
    }

    #[test]
    fn recognition_rewrites_known_vector_len() {
        let mut module = MirModule {
            externs: vec![],
            functions: vec![MirFunction {
                name: "main".to_string(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Void,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "xs".to_string(),
                        ty: TyKind::Vector,
                    },
                    MirLocal {
                        id: 1,
                        name: "value".to_string(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: vec![MirStmt::Assign(
                        1,
                        MirRValue::RuntimeCall {
                            func: "talqor_vec_len".to_string(),
                            args: vec![MirOperand::Local(0)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    )],
                    terminator: Some(MirTerminator::ReturnVoid),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
        };
        let mut ctx = PassContext::new(super::super::OptLevel::O1);
        let pass = RuntimeIntrinsicRecognitionPass;
        assert!(pass.run(&mut module, &mut ctx).changed);
        let MirStmt::Assign(
            _,
            MirRValue::RuntimeCall {
                func, arg_types, ..
            },
        ) = &module.functions[0].blocks[0].stmts[0]
        else {
            panic!("expected runtime intrinsic call");
        };
        assert_eq!(func, MirRuntimeIntrinsic::VectorLenKnown.runtime_name());
        assert_eq!(arg_types, &[TyKind::Vector]);
    }
}
