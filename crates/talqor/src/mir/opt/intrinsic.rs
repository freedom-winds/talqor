use crate::hir::TyKind;
use crate::mir::{MirModule, MirRValue, MirStmt};

use super::effect::RuntimeEffect;
use super::pass::{CompileTimeDiagnostic, MirPass, PassContext, PassResult};
use super::shape::{apply_shape_statement, initial_shape_analysis, operand_has_shape};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum MirRuntimeIntrinsic {
    ListLenKnown,
    ListPushReserved,
    ListIterNextFast,
    ListGetDataFusedI64,
    BufferI64New,
    BufferI64PushUnchecked,
    BufferI64LoadUnchecked,
    BufferI64Clear,
    BufferF64New,
    BufferF64PushUnchecked,
    BufferF64LoadUnchecked,
    BufferBoolNew,
    BufferBoolPushUnchecked,
    BufferBoolLoadUnchecked,
    ListPipelineFusionHit,
    VectorLenKnown,
    VectorGetUncheckedGuarded,
    VectorLoadUnchecked,
    StringBuilderNew,
    StringBuilderAppendLiteral,
    StringBuilderAppendValue,
    StringBuilderAppendInt,
    StringBuilderAppendDecoratedInt,
    StringBuilderAppendFloat,
    StringBuilderAppendBool,
    StringBuilderLen,
    StringBuilderClear,
    StringBuilderFinish,
    TaskElisionHit,
    JsonLiteralSpecializationHit,
    ObjAllocFixed,
    StructStackAlloc,
    MemLoadI64,
    MemLoadF64,
    MemStoreI64,
    MemStoreF64,
    ObjLoadPtr,
    ObjStorePtr,
    StructBox,
    StructUnbox,
    PtrOffset,
    TypedListLoadI64,
    TypedListLoadF64,
    TypedListLoadPtr,
    TypedListStoreI64,
    TypedListStoreF64,
    TypedListStorePtr,
}

impl MirRuntimeIntrinsic {
    pub const ALL: &'static [Self] = &[
        Self::ListLenKnown,
        Self::ListPushReserved,
        Self::ListIterNextFast,
        Self::ListGetDataFusedI64,
        Self::BufferI64New,
        Self::BufferI64PushUnchecked,
        Self::BufferI64LoadUnchecked,
        Self::BufferI64Clear,
        Self::BufferF64New,
        Self::BufferF64PushUnchecked,
        Self::BufferF64LoadUnchecked,
        Self::BufferBoolNew,
        Self::BufferBoolPushUnchecked,
        Self::BufferBoolLoadUnchecked,
        Self::ListPipelineFusionHit,
        Self::VectorLenKnown,
        Self::VectorGetUncheckedGuarded,
        Self::VectorLoadUnchecked,
        Self::StringBuilderNew,
        Self::StringBuilderAppendLiteral,
        Self::StringBuilderAppendValue,
        Self::StringBuilderAppendInt,
        Self::StringBuilderAppendDecoratedInt,
        Self::StringBuilderAppendFloat,
        Self::StringBuilderAppendBool,
        Self::StringBuilderLen,
        Self::StringBuilderClear,
        Self::StringBuilderFinish,
        Self::TaskElisionHit,
        Self::JsonLiteralSpecializationHit,
        Self::ObjAllocFixed,
        Self::StructStackAlloc,
        Self::MemLoadI64,
        Self::MemLoadF64,
        Self::MemStoreI64,
        Self::MemStoreF64,
        Self::ObjLoadPtr,
        Self::ObjStorePtr,
        Self::StructBox,
        Self::StructUnbox,
        Self::PtrOffset,
        Self::TypedListLoadI64,
        Self::TypedListLoadF64,
        Self::TypedListLoadPtr,
        Self::TypedListStoreI64,
        Self::TypedListStoreF64,
        Self::TypedListStorePtr,
    ];

    pub const fn name(self) -> &'static str {
        match self {
            Self::ListLenKnown => "list_len_known",
            Self::ListPushReserved => "list_push_reserved",
            Self::ListIterNextFast => "list_iter_next_fast",
            Self::ListGetDataFusedI64 => "list_get_data_fused_i64",
            Self::BufferI64New => "buffer_i64_new",
            Self::BufferI64PushUnchecked => "buffer_i64_push_unchecked",
            Self::BufferI64LoadUnchecked => "buffer_i64_load_unchecked",
            Self::BufferI64Clear => "buffer_i64_clear",
            Self::BufferF64New => "buffer_f64_new",
            Self::BufferF64PushUnchecked => "buffer_f64_push_unchecked",
            Self::BufferF64LoadUnchecked => "buffer_f64_load_unchecked",
            Self::BufferBoolNew => "buffer_bool_new",
            Self::BufferBoolPushUnchecked => "buffer_bool_push_unchecked",
            Self::BufferBoolLoadUnchecked => "buffer_bool_load_unchecked",
            Self::ListPipelineFusionHit => "list_pipeline_fusion_hit",
            Self::VectorLenKnown => "vector_len_known",
            Self::VectorGetUncheckedGuarded => "vector_get_unchecked_guarded",
            Self::VectorLoadUnchecked => "vector_load_unchecked",
            Self::StringBuilderNew => "string_builder_new",
            Self::StringBuilderAppendLiteral => "string_builder_append_literal",
            Self::StringBuilderAppendValue => "string_builder_append_value",
            Self::StringBuilderAppendInt => "string_builder_append_int",
            Self::StringBuilderAppendDecoratedInt => "string_builder_append_decorated_int",
            Self::StringBuilderAppendFloat => "string_builder_append_float",
            Self::StringBuilderAppendBool => "string_builder_append_bool",
            Self::StringBuilderLen => "string_builder_len",
            Self::StringBuilderClear => "string_builder_clear",
            Self::StringBuilderFinish => "string_builder_finish",
            Self::TaskElisionHit => "task_elision_hit",
            Self::JsonLiteralSpecializationHit => "json_literal_specialization_hit",
            Self::ObjAllocFixed => "obj_alloc_fixed",
            Self::StructStackAlloc => "struct_stack_alloc",
            Self::MemLoadI64 => "mem_load_i64",
            Self::MemLoadF64 => "mem_load_f64",
            Self::MemStoreI64 => "mem_store_i64",
            Self::MemStoreF64 => "mem_store_f64",
            Self::ObjLoadPtr => "obj_load_ptr",
            Self::ObjStorePtr => "obj_store_ptr",
            Self::StructBox => "struct_box",
            Self::StructUnbox => "struct_unbox",
            Self::PtrOffset => "ptr_offset",
            Self::TypedListLoadI64 => "typed_list_load_i64",
            Self::TypedListLoadF64 => "typed_list_load_f64",
            Self::TypedListLoadPtr => "typed_list_load_ptr",
            Self::TypedListStoreI64 => "typed_list_store_i64",
            Self::TypedListStoreF64 => "typed_list_store_f64",
            Self::TypedListStorePtr => "typed_list_store_ptr",
        }
    }

    pub const fn runtime_name(self) -> &'static str {
        match self {
            Self::ListLenKnown => "talqor_intrinsic_list_len_known",
            Self::ListPushReserved => "talqor_intrinsic_list_push_reserved",
            Self::ListIterNextFast => "talqor_intrinsic_list_iter_next_fast",
            Self::ListGetDataFusedI64 => "talqor_intrinsic_list_get_data_fused_i64",
            Self::BufferI64New => "talqor_intrinsic_buffer_i64_new",
            Self::BufferI64PushUnchecked => "talqor_intrinsic_buffer_i64_push_unchecked",
            Self::BufferI64LoadUnchecked => "talqor_intrinsic_buffer_i64_load_unchecked",
            Self::BufferI64Clear => "talqor_intrinsic_buffer_i64_clear",
            Self::BufferF64New => "talqor_intrinsic_buffer_f64_new",
            Self::BufferF64PushUnchecked => "talqor_intrinsic_buffer_f64_push_unchecked",
            Self::BufferF64LoadUnchecked => "talqor_intrinsic_buffer_f64_load_unchecked",
            Self::BufferBoolNew => "talqor_intrinsic_buffer_bool_new",
            Self::BufferBoolPushUnchecked => "talqor_intrinsic_buffer_bool_push_unchecked",
            Self::BufferBoolLoadUnchecked => "talqor_intrinsic_buffer_bool_load_unchecked",
            Self::ListPipelineFusionHit => "talqor_intrinsic_list_pipeline_fusion_hit",
            Self::VectorLenKnown => "talqor_intrinsic_vector_len_known",
            Self::VectorGetUncheckedGuarded => "talqor_intrinsic_vector_get_unchecked_guarded",
            Self::VectorLoadUnchecked => "talqor_intrinsic_vector_load_unchecked",
            Self::StringBuilderNew => "talqor_intrinsic_string_builder_new",
            Self::StringBuilderAppendLiteral => "talqor_intrinsic_string_builder_append_literal",
            Self::StringBuilderAppendValue => "talqor_intrinsic_string_builder_append_value",
            Self::StringBuilderAppendInt => "talqor_intrinsic_string_builder_append_int",
            Self::StringBuilderAppendDecoratedInt => {
                "talqor_intrinsic_string_builder_append_decorated_int"
            }
            Self::StringBuilderAppendFloat => "talqor_intrinsic_string_builder_append_float",
            Self::StringBuilderAppendBool => "talqor_intrinsic_string_builder_append_bool",
            Self::StringBuilderLen => "talqor_intrinsic_string_builder_len",
            Self::StringBuilderClear => "talqor_intrinsic_string_builder_clear",
            Self::StringBuilderFinish => "talqor_intrinsic_string_builder_finish",
            Self::TaskElisionHit => "talqor_intrinsic_task_elision_hit",
            Self::JsonLiteralSpecializationHit => {
                "talqor_intrinsic_json_literal_specialization_hit"
            }
            Self::ObjAllocFixed => "talqor_intrinsic_obj_alloc_fixed",
            Self::StructStackAlloc => "talqor_intrinsic_struct_stack_alloc",
            Self::MemLoadI64 => "talqor_intrinsic_mem_load_i64",
            Self::MemLoadF64 => "talqor_intrinsic_mem_load_f64",
            Self::MemStoreI64 => "talqor_intrinsic_mem_store_i64",
            Self::MemStoreF64 => "talqor_intrinsic_mem_store_f64",
            Self::ObjLoadPtr => "talqor_intrinsic_obj_load_ptr",
            Self::ObjStorePtr => "talqor_intrinsic_obj_store_ptr",
            Self::StructBox => "talqor_intrinsic_struct_box",
            Self::StructUnbox => "talqor_intrinsic_struct_unbox",
            Self::PtrOffset => "talqor_intrinsic_ptr_offset",
            Self::TypedListLoadI64 => "talqor_intrinsic_typed_list_load_i64",
            Self::TypedListLoadF64 => "talqor_intrinsic_typed_list_load_f64",
            Self::TypedListLoadPtr => "talqor_intrinsic_typed_list_load_ptr",
            Self::TypedListStoreI64 => "talqor_intrinsic_typed_list_store_i64",
            Self::TypedListStoreF64 => "talqor_intrinsic_typed_list_store_f64",
            Self::TypedListStorePtr => "talqor_intrinsic_typed_list_store_ptr",
        }
    }

    pub const fn fallback_runtime_name(self) -> &'static str {
        match self {
            Self::ListLenKnown => "talqor_list_len",
            Self::ListPushReserved => "talqor_list_push",
            Self::ListIterNextFast => "talqor_iter_next_data",
            Self::ListGetDataFusedI64 => "talqor_list_get_data",
            Self::BufferI64New => "talqor_list_with_capacity",
            Self::BufferI64PushUnchecked => "talqor_list_push",
            Self::BufferI64LoadUnchecked => "talqor_list_get_data",
            Self::BufferI64Clear => "talqor_intrinsic_buffer_i64_clear",
            Self::BufferF64New => "talqor_list_with_capacity",
            Self::BufferF64PushUnchecked => "talqor_list_push_f64",
            Self::BufferF64LoadUnchecked => "talqor_list_get_data_f64",
            Self::BufferBoolNew => "talqor_list_with_capacity",
            Self::BufferBoolPushUnchecked => "talqor_list_push",
            Self::BufferBoolLoadUnchecked => "talqor_list_get_data",
            Self::ListPipelineFusionHit => "talqor_list_len",
            Self::VectorLenKnown => "talqor_vec_len",
            Self::VectorGetUncheckedGuarded => "talqor_vec_get",
            Self::VectorLoadUnchecked => "talqor_vec_get",
            Self::StringBuilderNew => "talqor_str_lit",
            Self::StringBuilderAppendLiteral => "talqor_str_concat",
            Self::StringBuilderAppendValue => "talqor_str_concat",
            Self::StringBuilderAppendInt => "talqor_str_from_int",
            Self::StringBuilderAppendDecoratedInt => "talqor_str_from_int",
            Self::StringBuilderAppendFloat => "talqor_str_from_float",
            Self::StringBuilderAppendBool => "talqor_str_from_bool",
            Self::StringBuilderLen => "talqor_str_len",
            Self::StringBuilderClear => "talqor_intrinsic_string_builder_clear",
            Self::StringBuilderFinish => "talqor_str_lit",
            Self::TaskElisionHit => "talqor_task_run",
            Self::JsonLiteralSpecializationHit => "talqor_json_dumps_dict",
            Self::ObjAllocFixed => "talqor_intrinsic_obj_alloc_fixed",
            Self::StructStackAlloc => "talqor_intrinsic_struct_stack_alloc",
            Self::MemLoadI64 => "talqor_intrinsic_mem_load_i64",
            Self::MemLoadF64 => "talqor_intrinsic_mem_load_f64",
            Self::MemStoreI64 => "talqor_intrinsic_mem_store_i64",
            Self::MemStoreF64 => "talqor_intrinsic_mem_store_f64",
            Self::ObjLoadPtr => "talqor_intrinsic_obj_load_ptr",
            Self::ObjStorePtr => "talqor_intrinsic_obj_store_ptr",
            Self::StructBox => "talqor_intrinsic_struct_box",
            Self::StructUnbox => "talqor_intrinsic_struct_unbox",
            Self::PtrOffset => "talqor_intrinsic_ptr_offset",
            Self::TypedListLoadI64 => "talqor_intrinsic_typed_list_load_i64",
            Self::TypedListLoadF64 => "talqor_intrinsic_typed_list_load_f64",
            Self::TypedListLoadPtr => "talqor_intrinsic_typed_list_load_ptr",
            Self::TypedListStoreI64 => "talqor_intrinsic_typed_list_store_i64",
            Self::TypedListStoreF64 => "talqor_intrinsic_typed_list_store_f64",
            Self::TypedListStorePtr => "talqor_intrinsic_typed_list_store_ptr",
        }
    }

    pub fn arg_types(self) -> Vec<TyKind> {
        match self {
            Self::ListLenKnown => vec![TyKind::untyped_list()],
            Self::ListPushReserved => vec![TyKind::untyped_list(), TyKind::Int64, TyKind::Int64],
            Self::ListIterNextFast => vec![TyKind::Iterator],
            Self::ListGetDataFusedI64 => vec![TyKind::untyped_list(), TyKind::Int64],
            Self::BufferI64New => vec![TyKind::Int64],
            Self::BufferI64PushUnchecked => vec![TyKind::untyped_list(), TyKind::Int64],
            Self::BufferI64LoadUnchecked => vec![TyKind::untyped_list(), TyKind::Int64],
            Self::BufferI64Clear => vec![TyKind::untyped_list()],
            Self::BufferF64New => vec![TyKind::Int64],
            Self::BufferF64PushUnchecked => vec![TyKind::untyped_list(), TyKind::Float64],
            Self::BufferF64LoadUnchecked => vec![TyKind::untyped_list(), TyKind::Int64],
            Self::BufferBoolNew => vec![TyKind::Int64],
            Self::BufferBoolPushUnchecked => vec![TyKind::untyped_list(), TyKind::Bool],
            Self::BufferBoolLoadUnchecked => vec![TyKind::untyped_list(), TyKind::Int64],
            Self::ListPipelineFusionHit => vec![TyKind::Int64],
            Self::VectorLenKnown => vec![TyKind::Vector],
            Self::VectorGetUncheckedGuarded => vec![TyKind::Vector, TyKind::Int64],
            Self::VectorLoadUnchecked => vec![TyKind::Vector, TyKind::Int64],
            Self::StringBuilderNew => vec![TyKind::Int64],
            Self::StringBuilderAppendLiteral => vec![TyKind::String, TyKind::Int64, TyKind::Int64],
            Self::StringBuilderAppendValue => vec![TyKind::String, TyKind::String],
            Self::StringBuilderAppendInt => vec![TyKind::String, TyKind::Int64],
            Self::StringBuilderAppendDecoratedInt => vec![
                TyKind::String,
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64,
            ],
            Self::StringBuilderAppendFloat => vec![TyKind::String, TyKind::Float64],
            Self::StringBuilderAppendBool => vec![TyKind::String, TyKind::Bool],
            Self::StringBuilderLen => vec![TyKind::String],
            Self::StringBuilderClear => vec![TyKind::String],
            Self::StringBuilderFinish => vec![TyKind::String],
            Self::TaskElisionHit => vec![TyKind::Int64],
            Self::JsonLiteralSpecializationHit => vec![TyKind::Int64],
            Self::ObjAllocFixed => vec![TyKind::Int64, TyKind::Int64],
            Self::StructStackAlloc => vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
            Self::MemLoadI64 => vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
            Self::MemLoadF64 => vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
            Self::MemStoreI64 => {
                vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64]
            }
            Self::MemStoreF64 => {
                vec![TyKind::Int64, TyKind::Int64, TyKind::Float64, TyKind::Int64]
            }
            Self::ObjLoadPtr => {
                vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64]
            }
            Self::ObjStorePtr => vec![
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64,
            ],
            Self::StructBox => vec![TyKind::Int64, TyKind::Int64],
            Self::StructUnbox => vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
            Self::PtrOffset => vec![TyKind::Int64, TyKind::Int64],
            Self::TypedListLoadI64 => vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
            Self::TypedListLoadF64 => vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
            Self::TypedListLoadPtr => {
                vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64]
            }
            Self::TypedListStoreI64 => {
                vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64]
            }
            Self::TypedListStoreF64 => {
                vec![TyKind::Int64, TyKind::Int64, TyKind::Float64, TyKind::Int64]
            }
            Self::TypedListStorePtr => vec![
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64,
            ],
        }
    }

    pub fn ret_ty(self) -> TyKind {
        match self {
            Self::ListLenKnown => TyKind::Int64,
            Self::ListPushReserved => TyKind::Void,
            Self::ListIterNextFast => TyKind::Int64,
            Self::ListGetDataFusedI64 => TyKind::Int64,
            Self::BufferI64New => TyKind::untyped_list(),
            Self::BufferI64PushUnchecked => TyKind::Void,
            Self::BufferI64LoadUnchecked => TyKind::Int64,
            Self::BufferI64Clear => TyKind::untyped_list(),
            Self::BufferF64New => TyKind::untyped_list(),
            Self::BufferF64PushUnchecked => TyKind::Void,
            Self::BufferF64LoadUnchecked => TyKind::Float64,
            Self::BufferBoolNew => TyKind::untyped_list(),
            Self::BufferBoolPushUnchecked => TyKind::Void,
            Self::BufferBoolLoadUnchecked => TyKind::Bool,
            Self::ListPipelineFusionHit => TyKind::Int64,
            Self::VectorLenKnown => TyKind::Int64,
            Self::VectorGetUncheckedGuarded => TyKind::Float64,
            Self::VectorLoadUnchecked => TyKind::Float64,
            Self::StringBuilderNew => TyKind::String,
            Self::StringBuilderAppendLiteral => TyKind::String,
            Self::StringBuilderAppendValue => TyKind::String,
            Self::StringBuilderAppendInt => TyKind::String,
            Self::StringBuilderAppendDecoratedInt => TyKind::String,
            Self::StringBuilderAppendFloat => TyKind::String,
            Self::StringBuilderAppendBool => TyKind::String,
            Self::StringBuilderLen => TyKind::Int64,
            Self::StringBuilderClear => TyKind::String,
            Self::StringBuilderFinish => TyKind::String,
            Self::TaskElisionHit => TyKind::Int64,
            Self::JsonLiteralSpecializationHit => TyKind::Int64,
            Self::ObjAllocFixed => TyKind::Int64,
            Self::StructStackAlloc => TyKind::Int64,
            Self::MemLoadI64 => TyKind::Int64,
            Self::MemLoadF64 => TyKind::Float64,
            Self::MemStoreI64 => TyKind::Void,
            Self::MemStoreF64 => TyKind::Void,
            Self::ObjLoadPtr => TyKind::Int64,
            Self::ObjStorePtr => TyKind::Void,
            Self::StructBox => TyKind::Int64,
            Self::StructUnbox => TyKind::Void,
            Self::PtrOffset => TyKind::Int64,
            Self::TypedListLoadI64 => TyKind::Int64,
            Self::TypedListLoadF64 => TyKind::Float64,
            Self::TypedListLoadPtr => TyKind::Int64,
            Self::TypedListStoreI64 => TyKind::Void,
            Self::TypedListStoreF64 => TyKind::Void,
            Self::TypedListStorePtr => TyKind::Void,
        }
    }

    pub const fn effect(self) -> RuntimeEffect {
        match self {
            Self::PtrOffset => RuntimeEffect::Pure,
            Self::ListLenKnown
            | Self::VectorLenKnown
            | Self::ListGetDataFusedI64
            | Self::BufferI64LoadUnchecked
            | Self::BufferF64LoadUnchecked
            | Self::BufferBoolLoadUnchecked
            | Self::VectorGetUncheckedGuarded
            | Self::VectorLoadUnchecked
            | Self::StringBuilderLen
            | Self::StringBuilderFinish
            | Self::MemLoadI64
            | Self::MemLoadF64
            | Self::ObjLoadPtr
            | Self::TypedListLoadI64
            | Self::TypedListLoadF64
            | Self::TypedListLoadPtr => RuntimeEffect::ReadOnly,
            Self::ListPushReserved
            | Self::BufferI64PushUnchecked
            | Self::BufferF64PushUnchecked
            | Self::BufferBoolPushUnchecked
            | Self::BufferI64Clear
            | Self::ListIterNextFast
            | Self::ListPipelineFusionHit
            | Self::StringBuilderAppendLiteral
            | Self::StringBuilderAppendValue
            | Self::StringBuilderAppendInt
            | Self::StringBuilderAppendDecoratedInt
            | Self::StringBuilderAppendFloat
            | Self::StringBuilderAppendBool
            | Self::StringBuilderClear
            | Self::TaskElisionHit
            | Self::JsonLiteralSpecializationHit
            | Self::MemStoreI64
            | Self::MemStoreF64
            | Self::ObjStorePtr
            | Self::StructUnbox
            | Self::TypedListStoreI64
            | Self::TypedListStoreF64
            | Self::TypedListStorePtr => RuntimeEffect::Impure,
            Self::StringBuilderNew
            | Self::BufferI64New
            | Self::BufferF64New
            | Self::BufferBoolNew
            | Self::ObjAllocFixed
            | Self::StructStackAlloc
            | Self::StructBox => RuntimeEffect::AllocOnly,
        }
    }

    /// True when this intrinsic exists only to report an optimizer decision.
    /// Diagnostic markers must be consumed by `DiagnosticMarkerLoweringPass`
    /// before MIR reaches a backend.
    pub const fn is_diagnostic_marker(self) -> bool {
        matches!(
            self,
            Self::ListPipelineFusionHit
                | Self::TaskElisionHit
                | Self::JsonLiteralSpecializationHit
        )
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
pub struct DiagnosticMarkerLoweringPass;

impl MirPass for DiagnosticMarkerLoweringPass {
    fn name(&self) -> &'static str {
        "diagnostic-marker-lowering"
    }

    fn run(&self, module: &mut MirModule, ctx: &mut PassContext) -> PassResult {
        let mut changed = false;
        for function in &mut module.functions {
            for block in &mut function.blocks {
                let mut executable = Vec::with_capacity(block.stmts.len());
                for stmt in std::mem::take(&mut block.stmts) {
                    let MirStmt::Assign(dst, rvalue) = &stmt;
                    let MirRValue::RuntimeCall { func, .. } = rvalue else {
                        executable.push(stmt);
                        continue;
                    };
                    let Some(intrinsic) = MirRuntimeIntrinsic::from_runtime_name(func) else {
                        executable.push(stmt);
                        continue;
                    };
                    if !intrinsic.is_diagnostic_marker() {
                        executable.push(stmt);
                        continue;
                    }

                    ctx.record_compile_time_diagnostic(CompileTimeDiagnostic {
                        function: function.name.clone(),
                        marker: func.clone(),
                        block: block.id,
                        local: Some(*dst),
                    });
                    changed = true;
                }
                block.stmts = executable;
            }
        }

        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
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
            let base_shapes = initial_shape_analysis(func);
            for block in &mut func.blocks {
                let mut shapes = base_shapes.clone();
                for stmt in &mut block.stmts {
                    if let MirStmt::Assign(
                        _,
                        MirRValue::RuntimeCall {
                            func,
                            args,
                            arg_types,
                            ret_ty,
                        },
                    ) = stmt
                    {
                        if canonicalize_tagged_len(func, args, arg_types, ret_ty, &shapes) {
                            changed = true;
                        } else if let Some(intrinsic) =
                            MirRuntimeIntrinsic::from_generic_runtime_name(func)
                        {
                            if intrinsic_args_are_valid(intrinsic, args, &shapes) {
                                *func = intrinsic.runtime_name().to_string();
                                *arg_types = intrinsic.arg_types();
                                *ret_ty = intrinsic.ret_ty();
                                changed = true;
                            }
                        }
                    }
                    apply_shape_statement(&mut shapes, stmt);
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
    let expected_args = intrinsic.arg_types();
    if !operand_has_shape(shapes, value, &expected_args[0]) {
        return false;
    }
    *func = intrinsic.runtime_name().to_string();
    *args = vec![value.clone()];
    *arg_types = expected_args;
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
            .all(|(arg, ty)| operand_has_shape(shapes, arg, ty))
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
    fn vector_load_signatures_are_backend_neutral() {
        for intrinsic in [
            MirRuntimeIntrinsic::VectorGetUncheckedGuarded,
            MirRuntimeIntrinsic::VectorLoadUnchecked,
        ] {
            assert_eq!(intrinsic.arg_types(), vec![TyKind::Vector, TyKind::Int64]);
            assert_eq!(intrinsic.ret_ty(), TyKind::Float64);
            assert_eq!(intrinsic.effect(), RuntimeEffect::ReadOnly);
        }
    }

    #[test]
    fn diagnostic_markers_are_compile_time_only() {
        let marker = MirRuntimeIntrinsic::TaskElisionHit;
        let mut module = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
                name: "main".to_string(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Void,
                },
                locals: vec![MirLocal {
                    id: 0,
                    name: "hit".to_string(),
                    ty: TyKind::Int64,
                }],
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: vec![MirStmt::Assign(
                        0,
                        MirRValue::RuntimeCall {
                            func: marker.runtime_name().to_string(),
                            args: vec![MirOperand::ConstInt(0)],
                            arg_types: marker.arg_types(),
                            ret_ty: marker.ret_ty(),
                        },
                    )],
                    terminator: Some(MirTerminator::ReturnVoid),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
        };
        let mut ctx = PassContext::new(super::super::OptLevel::O2);

        assert!(
            DiagnosticMarkerLoweringPass
                .run(&mut module, &mut ctx)
                .changed
        );
        assert!(module.functions[0].blocks[0].stmts.is_empty());
        assert_eq!(ctx.compile_time_diagnostics().len(), 1);
        assert_eq!(
            ctx.compile_time_diagnostics()[0].marker,
            marker.runtime_name()
        );
        assert!(
            !DiagnosticMarkerLoweringPass
                .run(&mut module, &mut ctx)
                .changed
        );
        assert_eq!(ctx.compile_time_diagnostics().len(), 1);
    }

    #[test]
    fn recognition_rewrites_known_vector_len() {
        let mut module = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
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

    #[test]
    fn fixed_layout_object_and_struct_intrinsics_match_contract() {
        assert_eq!(
            MirRuntimeIntrinsic::ObjAllocFixed.runtime_name(),
            "talqor_intrinsic_obj_alloc_fixed"
        );
        assert_eq!(
            MirRuntimeIntrinsic::ObjAllocFixed.arg_types(),
            vec![TyKind::Int64, TyKind::Int64]
        );
        assert_eq!(MirRuntimeIntrinsic::ObjAllocFixed.ret_ty(), TyKind::Int64);
        assert_eq!(
            MirRuntimeIntrinsic::ObjAllocFixed.effect(),
            RuntimeEffect::AllocOnly
        );

        assert_eq!(
            MirRuntimeIntrinsic::StructStackAlloc.arg_types(),
            vec![TyKind::Int64, TyKind::Int64, TyKind::Int64]
        );
        assert_eq!(
            MirRuntimeIntrinsic::StructStackAlloc.effect(),
            RuntimeEffect::AllocOnly
        );

        assert_eq!(
            MirRuntimeIntrinsic::MemLoadI64.effect(),
            RuntimeEffect::ReadOnly
        );
        assert_eq!(MirRuntimeIntrinsic::MemLoadF64.ret_ty(), TyKind::Float64);
        assert_eq!(
            MirRuntimeIntrinsic::MemStoreF64.arg_types(),
            vec![TyKind::Int64, TyKind::Int64, TyKind::Float64, TyKind::Int64]
        );
        assert_eq!(MirRuntimeIntrinsic::MemStoreF64.ret_ty(), TyKind::Void);
        assert_eq!(MirRuntimeIntrinsic::ObjStorePtr.arg_types().len(), 6);
        assert_eq!(
            MirRuntimeIntrinsic::StructBox.effect(),
            RuntimeEffect::AllocOnly
        );
        assert_eq!(
            MirRuntimeIntrinsic::StructUnbox.effect(),
            RuntimeEffect::Impure
        );
        assert_eq!(MirRuntimeIntrinsic::PtrOffset.name(), "ptr_offset");
        assert_eq!(
            MirRuntimeIntrinsic::PtrOffset.runtime_name(),
            "talqor_intrinsic_ptr_offset"
        );
        assert_eq!(
            MirRuntimeIntrinsic::PtrOffset.fallback_runtime_name(),
            "talqor_intrinsic_ptr_offset"
        );
        assert_eq!(
            MirRuntimeIntrinsic::PtrOffset.arg_types(),
            vec![TyKind::Int64, TyKind::Int64]
        );
        assert_eq!(MirRuntimeIntrinsic::PtrOffset.ret_ty(), TyKind::Int64);
        assert_eq!(
            MirRuntimeIntrinsic::PtrOffset.effect(),
            RuntimeEffect::Pure
        );
    }

    #[test]
    fn typed_list_load_and_store_intrinsics_match_contract() {
        assert_eq!(
            MirRuntimeIntrinsic::TypedListLoadI64.name(),
            "typed_list_load_i64"
        );
        assert_eq!(
            MirRuntimeIntrinsic::TypedListLoadI64.runtime_name(),
            "talqor_intrinsic_typed_list_load_i64"
        );
        assert_eq!(
            MirRuntimeIntrinsic::TypedListLoadI64.arg_types(),
            vec![TyKind::Int64, TyKind::Int64, TyKind::Int64]
        );
        assert_eq!(MirRuntimeIntrinsic::TypedListLoadI64.ret_ty(), TyKind::Int64);
        assert_eq!(
            MirRuntimeIntrinsic::TypedListLoadI64.effect(),
            RuntimeEffect::ReadOnly
        );

        assert_eq!(
            MirRuntimeIntrinsic::TypedListLoadF64.name(),
            "typed_list_load_f64"
        );
        assert_eq!(
            MirRuntimeIntrinsic::TypedListLoadF64.runtime_name(),
            "talqor_intrinsic_typed_list_load_f64"
        );
        assert_eq!(
            MirRuntimeIntrinsic::TypedListLoadF64.arg_types(),
            vec![TyKind::Int64, TyKind::Int64, TyKind::Int64]
        );
        assert_eq!(
            MirRuntimeIntrinsic::TypedListLoadF64.ret_ty(),
            TyKind::Float64
        );
        assert_eq!(
            MirRuntimeIntrinsic::TypedListLoadF64.effect(),
            RuntimeEffect::ReadOnly
        );

        assert_eq!(
            MirRuntimeIntrinsic::TypedListLoadPtr.name(),
            "typed_list_load_ptr"
        );
        assert_eq!(
            MirRuntimeIntrinsic::TypedListLoadPtr.runtime_name(),
            "talqor_intrinsic_typed_list_load_ptr"
        );
        assert_eq!(
            MirRuntimeIntrinsic::TypedListLoadPtr.arg_types(),
            vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64]
        );
        assert_eq!(MirRuntimeIntrinsic::TypedListLoadPtr.ret_ty(), TyKind::Int64);
        assert_eq!(
            MirRuntimeIntrinsic::TypedListLoadPtr.effect(),
            RuntimeEffect::ReadOnly
        );

        assert_eq!(
            MirRuntimeIntrinsic::TypedListStoreI64.name(),
            "typed_list_store_i64"
        );
        assert_eq!(
            MirRuntimeIntrinsic::TypedListStoreI64.runtime_name(),
            "talqor_intrinsic_typed_list_store_i64"
        );
        assert_eq!(
            MirRuntimeIntrinsic::TypedListStoreI64.arg_types(),
            vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64]
        );
        assert_eq!(MirRuntimeIntrinsic::TypedListStoreI64.ret_ty(), TyKind::Void);
        assert_eq!(
            MirRuntimeIntrinsic::TypedListStoreI64.effect(),
            RuntimeEffect::Impure
        );

        assert_eq!(
            MirRuntimeIntrinsic::TypedListStoreF64.name(),
            "typed_list_store_f64"
        );
        assert_eq!(
            MirRuntimeIntrinsic::TypedListStoreF64.runtime_name(),
            "talqor_intrinsic_typed_list_store_f64"
        );
        assert_eq!(
            MirRuntimeIntrinsic::TypedListStoreF64.arg_types(),
            vec![TyKind::Int64, TyKind::Int64, TyKind::Float64, TyKind::Int64]
        );
        assert_eq!(MirRuntimeIntrinsic::TypedListStoreF64.ret_ty(), TyKind::Void);
        assert_eq!(
            MirRuntimeIntrinsic::TypedListStoreF64.effect(),
            RuntimeEffect::Impure
        );

        assert_eq!(
            MirRuntimeIntrinsic::TypedListStorePtr.name(),
            "typed_list_store_ptr"
        );
        assert_eq!(
            MirRuntimeIntrinsic::TypedListStorePtr.runtime_name(),
            "talqor_intrinsic_typed_list_store_ptr"
        );
        assert_eq!(
            MirRuntimeIntrinsic::TypedListStorePtr.arg_types(),
            vec![
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64,
            ]
        );
        assert_eq!(MirRuntimeIntrinsic::TypedListStorePtr.ret_ty(), TyKind::Void);
        assert_eq!(
            MirRuntimeIntrinsic::TypedListStorePtr.effect(),
            RuntimeEffect::Impure
        );
    }

    #[test]
    fn recognition_rewrites_typed_class_and_float_list_len_and_pre_barrier_temps() {
        let mut module = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
                name: "typed_list_lens".to_string(),
                sig: MirFuncSig {
                    params: vec![
                        TyKind::list_of(TyKind::Class("Body".to_string())),
                        TyKind::list_of(TyKind::Float64),
                        TyKind::nullable(TyKind::list_of(TyKind::Int64)),
                    ],
                    return_ty: TyKind::Int64,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "bodies".to_string(),
                        ty: TyKind::list_of(TyKind::Class("Body".to_string())),
                    },
                    MirLocal {
                        id: 1,
                        name: "weights".to_string(),
                        ty: TyKind::list_of(TyKind::Float64),
                    },
                    MirLocal {
                        id: 2,
                        name: "maybe_ints".to_string(),
                        ty: TyKind::nullable(TyKind::list_of(TyKind::Int64)),
                    },
                    MirLocal {
                        id: 3,
                        name: "raw_list".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 4,
                        name: "n0".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 5,
                        name: "n1".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 6,
                        name: "n2".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 7,
                        name: "n3".to_string(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign(
                            4,
                            MirRValue::RuntimeCall {
                                func: "talqor_list_len".to_string(),
                                args: vec![MirOperand::Local(0)],
                                arg_types: vec![TyKind::Int64],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            5,
                            MirRValue::RuntimeCall {
                                func: "talqor_len".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(crate::runtime::TAG_LIST),
                                    MirOperand::Local(1),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            6,
                            MirRValue::RuntimeCall {
                                func: "talqor_list_len".to_string(),
                                args: vec![MirOperand::Local(2)],
                                arg_types: vec![TyKind::Int64],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            3,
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
                            7,
                            MirRValue::RuntimeCall {
                                func: "talqor_list_len".to_string(),
                                args: vec![MirOperand::Local(3)],
                                arg_types: vec![TyKind::Int64],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            7,
                            MirRValue::Call {
                                func: "external_barrier".to_string(),
                                args: vec![],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                    ],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(4))),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
        };

        let mut ctx = PassContext::new(super::super::OptLevel::O2);
        assert!(RuntimeIntrinsicRecognitionPass.run(&mut module, &mut ctx).changed);
        super::super::verify_module(&module).expect("recognized intrinsics must verify");

        let stmts = &module.functions[0].blocks[0].stmts;
        assert!(matches!(
            &stmts[0],
            MirStmt::Assign(4, MirRValue::RuntimeCall { func, .. })
                if func == MirRuntimeIntrinsic::ListLenKnown.runtime_name()
        ));
        assert!(matches!(
            &stmts[1],
            MirStmt::Assign(5, MirRValue::RuntimeCall { func, .. })
                if func == MirRuntimeIntrinsic::ListLenKnown.runtime_name()
        ));
        assert!(matches!(
            &stmts[2],
            MirStmt::Assign(6, MirRValue::RuntimeCall { func, .. })
                if func == "talqor_list_len"
        ));
        assert!(matches!(
            &stmts[4],
            MirStmt::Assign(7, MirRValue::RuntimeCall { func, .. })
                if func == MirRuntimeIntrinsic::ListLenKnown.runtime_name()
        ));
    }
}
