//! Builtin identification and declarative stdlib intrinsic table & validation.

use super::nodes::{HirExpr, HirLowering};
use super::ty::TyKind;
use crate::ast;
use crate::common::Span;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ParamRule {
    Int64,
    Float64,
    /// Accepts `Float64`, `Int64` (widened via `FloatCastCall`), or `Any`.
    CoerceF64,
    Bool,
    String,
    /// Accepts any `TyKind::List(_)` (homogeneous or untyped) or `TyKind::Any`.
    List,
    /// Accepts mutable tensor module lists: `TyKind::List(Any | Tensor)` or `TyKind::Any`.
    TensorModuleList,
    Dict,
    Vector,
    Tensor,
    PyObject,
    /// Accepts any heap `class` object pointer (or `Any`) passed as borrowed `i64`.
    ClassPtr,
}

impl ParamRule {
    fn accepts(self, actual: &TyKind) -> bool {
        if *actual == TyKind::Any {
            return true;
        }
        match self {
            ParamRule::Int64 => *actual == TyKind::Int64,
            ParamRule::Float64 => *actual == TyKind::Float64,
            ParamRule::CoerceF64 => matches!(actual, TyKind::Float64 | TyKind::Int64),
            ParamRule::Bool => *actual == TyKind::Bool,
            ParamRule::String => *actual == TyKind::String,
            ParamRule::List => matches!(actual, TyKind::List(_)),
            ParamRule::TensorModuleList => {
                matches!(actual, TyKind::List(elem) if matches!(**elem, TyKind::Any | TyKind::Tensor))
            }
            ParamRule::Dict => *actual == TyKind::Dict,
            ParamRule::Vector => *actual == TyKind::Vector,
            ParamRule::Tensor => *actual == TyKind::Tensor,
            ParamRule::PyObject => *actual == TyKind::PyObject,
            ParamRule::ClassPtr => matches!(actual, TyKind::Class(_)),
        }
    }

    fn expected_label(self) -> &'static str {
        match self {
            ParamRule::Int64 => "int",
            ParamRule::Float64 | ParamRule::CoerceF64 => "float",
            ParamRule::Bool => "bool",
            ParamRule::String => "str",
            ParamRule::List => "list",
            ParamRule::TensorModuleList => "module list or list[tensor]",
            ParamRule::Dict => "dict",
            ParamRule::Vector => "vec",
            ParamRule::Tensor => "tensor",
            ParamRule::PyObject => "pyobject",
            ParamRule::ClassPtr => "object",
        }
    }

    fn abi_ty(self) -> TyKind {
        match self {
            ParamRule::Int64 => TyKind::Int64,
            ParamRule::Float64 | ParamRule::CoerceF64 => TyKind::Float64,
            ParamRule::Bool => TyKind::Bool,
            ParamRule::String => TyKind::String,
            ParamRule::List | ParamRule::TensorModuleList => TyKind::untyped_list(),
            ParamRule::Dict => TyKind::Dict,
            ParamRule::Vector => TyKind::Vector,
            ParamRule::Tensor => TyKind::Tensor,
            ParamRule::PyObject => TyKind::PyObject,
            ParamRule::ClassPtr => TyKind::Int64,
        }
    }

    fn coerce_expr(self, expr: HirExpr) -> HirExpr {
        match self {
            ParamRule::CoerceF64 => coerce_to_f64(expr),
            _ => expr,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RetRule {
    Void,
    None,
    Int64,
    Float64,
    Bool,
    String,
    Dict,
    Vector,
    Tensor,
    Task,
    PyObject,
    UntypedList,
    ListInt64,
    ListFloat64,
    ListString,
    ListTensor,
}

impl RetRule {
    fn to_ty(self) -> TyKind {
        match self {
            RetRule::Void => TyKind::Void,
            RetRule::None => TyKind::None,
            RetRule::Int64 => TyKind::Int64,
            RetRule::Float64 => TyKind::Float64,
            RetRule::Bool => TyKind::Bool,
            RetRule::String => TyKind::String,
            RetRule::Dict => TyKind::Dict,
            RetRule::Vector => TyKind::Vector,
            RetRule::Tensor => TyKind::Tensor,
            RetRule::Task => TyKind::Task,
            RetRule::PyObject => TyKind::PyObject,
            RetRule::UntypedList => TyKind::untyped_list(),
            RetRule::ListInt64 => TyKind::list_of(TyKind::Int64),
            RetRule::ListFloat64 => TyKind::list_of(TyKind::Float64),
            RetRule::ListString => TyKind::list_of(TyKind::String),
            RetRule::ListTensor => TyKind::list_of(TyKind::Tensor),
        }
    }
}

struct IntrinsicSpec {
    name: &'static str,
    runtime_sym: &'static str,
    params: &'static [ParamRule],
    ret: RetRule,
    python_only: bool,
}

impl IntrinsicSpec {
    const fn std(
        name: &'static str,
        runtime_sym: &'static str,
        params: &'static [ParamRule],
        ret: RetRule,
    ) -> Self {
        Self {
            name,
            runtime_sym,
            params,
            ret,
            python_only: false,
        }
    }

    const fn py(
        name: &'static str,
        runtime_sym: &'static str,
        params: &'static [ParamRule],
        ret: RetRule,
    ) -> Self {
        Self {
            name,
            runtime_sym,
            params,
            ret,
            python_only: true,
        }
    }
}

use ParamRule as P;
use RetRule as R;

const INTRINSIC_TABLE: &[IntrinsicSpec] = &[
    // --- math ---
    IntrinsicSpec::std("sqrt", "talqor_math_sqrt", &[P::CoerceF64], R::Float64),
    IntrinsicSpec::std("sin", "talqor_math_sin", &[P::CoerceF64], R::Float64),
    IntrinsicSpec::std("cos", "talqor_math_cos", &[P::CoerceF64], R::Float64),
    IntrinsicSpec::std("tan", "talqor_math_tan", &[P::CoerceF64], R::Float64),
    IntrinsicSpec::std("asin", "talqor_math_asin", &[P::CoerceF64], R::Float64),
    IntrinsicSpec::std("acos", "talqor_math_acos", &[P::CoerceF64], R::Float64),
    IntrinsicSpec::std("atan", "talqor_math_atan", &[P::CoerceF64], R::Float64),
    IntrinsicSpec::std(
        "atan2",
        "talqor_math_atan2",
        &[P::CoerceF64, P::CoerceF64],
        R::Float64,
    ),
    IntrinsicSpec::std("log", "talqor_math_log", &[P::CoerceF64], R::Float64),
    IntrinsicSpec::std("log10", "talqor_math_log10", &[P::CoerceF64], R::Float64),
    IntrinsicSpec::std("log2", "talqor_math_log2", &[P::CoerceF64], R::Float64),
    IntrinsicSpec::std("exp", "talqor_math_exp", &[P::CoerceF64], R::Float64),
    IntrinsicSpec::std("floor", "talqor_math_floor", &[P::CoerceF64], R::Float64),
    IntrinsicSpec::std("ceil", "talqor_math_ceil", &[P::CoerceF64], R::Float64),
    IntrinsicSpec::std("round", "talqor_math_round", &[P::CoerceF64], R::Float64),
    // --- string ---
    IntrinsicSpec::std("upper", "talqor_str_upper", &[P::String], R::String),
    IntrinsicSpec::std("lower", "talqor_str_lower", &[P::String], R::String),
    IntrinsicSpec::std("trim", "talqor_str_trim", &[P::String], R::String),
    IntrinsicSpec::std(
        "contains",
        "talqor_str_contains",
        &[P::String, P::String],
        R::Bool,
    ),
    IntrinsicSpec::std(
        "starts_with",
        "talqor_str_starts_with",
        &[P::String, P::String],
        R::Bool,
    ),
    IntrinsicSpec::std(
        "ends_with",
        "talqor_str_ends_with",
        &[P::String, P::String],
        R::Bool,
    ),
    IntrinsicSpec::std(
        "replace",
        "talqor_str_replace",
        &[P::String, P::String, P::String],
        R::String,
    ),
    IntrinsicSpec::std(
        "split",
        "talqor_str_split",
        &[P::String, P::String],
        R::ListString,
    ),
    IntrinsicSpec::std(
        "str_byte_len",
        "talqor_str_byte_len",
        &[P::String],
        R::Int64,
    ),
    IntrinsicSpec::std(
        "str_byte_at",
        "talqor_str_byte_at",
        &[P::String, P::Int64],
        R::Int64,
    ),
    IntrinsicSpec::std(
        "str_slice",
        "talqor_str_byte_slice_checked",
        &[P::String, P::Int64, P::Int64],
        R::String,
    ),
    IntrinsicSpec::std("byte_len", "talqor_str_byte_len", &[P::String], R::Int64),
    IntrinsicSpec::std(
        "byte_at",
        "talqor_str_byte_at",
        &[P::String, P::Int64],
        R::Int64,
    ),
    IntrinsicSpec::std(
        "byte_slice",
        "talqor_str_byte_slice_checked",
        &[P::String, P::Int64, P::Int64],
        R::String,
    ),
    // --- io ---
    IntrinsicSpec::std("read_line", "talqor_io_read_line", &[], R::String),
    IntrinsicSpec::std("read_file", "talqor_io_read_file", &[P::String], R::String),
    IntrinsicSpec::std(
        "write_file",
        "talqor_io_write_file",
        &[P::String, P::String],
        R::Bool,
    ),
    IntrinsicSpec::std(
        "file_exists",
        "talqor_io_file_exists",
        &[P::String],
        R::Bool,
    ),
    // --- json ---
    IntrinsicSpec::std(
        "loads_object",
        "talqor_json_loads_object",
        &[P::String],
        R::Dict,
    ),
    IntrinsicSpec::std(
        "loads_array",
        "talqor_json_loads_array",
        &[P::String],
        R::UntypedList,
    ),
    IntrinsicSpec::std("dumps_dict", "talqor_json_dumps_dict", &[P::Dict], R::String),
    IntrinsicSpec::std(
        "pretty_dict",
        "talqor_json_pretty_dict",
        &[P::Dict],
        R::String,
    ),
    IntrinsicSpec::std("dumps_list", "talqor_json_dumps_list", &[P::List], R::String),
    IntrinsicSpec::std(
        "pretty_list",
        "talqor_json_pretty_list",
        &[P::List],
        R::String,
    ),
    // --- sys ---
    IntrinsicSpec::std("arg_count", "talqor_sys_arg_count", &[], R::Int64),
    IntrinsicSpec::std("arg_at", "talqor_sys_arg_at", &[P::Int64], R::String),
    IntrinsicSpec::std("cwd", "talqor_sys_cwd", &[], R::String),
    IntrinsicSpec::std("env", "talqor_sys_env", &[P::String], R::String),
    // --- path ---
    IntrinsicSpec::std(
        "join",
        "talqor_path_join",
        &[P::String, P::String],
        R::String,
    ),
    IntrinsicSpec::std("basename", "talqor_path_basename", &[P::String], R::String),
    IntrinsicSpec::std("dirname", "talqor_path_dirname", &[P::String], R::String),
    IntrinsicSpec::std("stem", "talqor_path_stem", &[P::String], R::String),
    IntrinsicSpec::std(
        "extension",
        "talqor_path_extension",
        &[P::String],
        R::String,
    ),
    IntrinsicSpec::std(
        "normalize",
        "talqor_path_normalize",
        &[P::String],
        R::String,
    ),
    // --- time ---
    IntrinsicSpec::std("now_ns", "talqor_time_now_ns", &[], R::Int64),
    IntrinsicSpec::std("now_ms", "talqor_time_now_ms", &[], R::Int64),
    IntrinsicSpec::std("now_unix", "talqor_time_now_unix", &[], R::Float64),
    IntrinsicSpec::std("sleep_ms", "talqor_time_sleep_ms", &[P::Int64], R::Void),
    // --- hashlib ---
    IntrinsicSpec::std("sha1", "talqor_hash_sha1", &[P::String], R::String),
    IntrinsicSpec::std("sha256", "talqor_hash_sha256", &[P::String], R::String),
    // --- scientific vector kernels ---
    IntrinsicSpec::std(
        "vector_from_list",
        "talqor_vec_from_list",
        &[P::List],
        R::Vector,
    ),
    IntrinsicSpec::std("vector_sum", "talqor_vec_sum", &[P::Vector], R::Float64),
    IntrinsicSpec::std("vector_mean", "talqor_vec_mean", &[P::Vector], R::Float64),
    IntrinsicSpec::std("vector_std", "talqor_vec_std", &[P::Vector], R::Float64),
    IntrinsicSpec::std(
        "vector_dot",
        "talqor_vec_dot",
        &[P::Vector, P::Vector],
        R::Float64,
    ),
    IntrinsicSpec::std(
        "vector_add",
        "talqor_vec_add",
        &[P::Vector, P::Vector],
        R::Vector,
    ),
    IntrinsicSpec::std(
        "vector_sub",
        "talqor_vec_sub",
        &[P::Vector, P::Vector],
        R::Vector,
    ),
    IntrinsicSpec::std(
        "vector_scale",
        "talqor_vec_scale",
        &[P::Vector, P::CoerceF64],
        R::Vector,
    ),
    // --- tensor runtime / autograd / backend ---
    IntrinsicSpec::std(
        "tensor_from_list",
        "talqor_tensor_from_list",
        &[P::List, P::List],
        R::Tensor,
    ),
    IntrinsicSpec::std(
        "tensor_from_list_grad",
        "talqor_tensor_from_list_grad",
        &[P::List, P::List, P::Bool],
        R::Tensor,
    ),
    IntrinsicSpec::std("tensor_zeros", "talqor_tensor_zeros", &[P::List], R::Tensor),
    IntrinsicSpec::std("tensor_ones", "talqor_tensor_ones", &[P::List], R::Tensor),
    IntrinsicSpec::std(
        "tensor_randn",
        "talqor_tensor_randn",
        &[P::List, P::Int64, P::CoerceF64],
        R::Tensor,
    ),
    IntrinsicSpec::std(
        "tensor_data",
        "talqor_tensor_data",
        &[P::Tensor],
        R::ListFloat64,
    ),
    IntrinsicSpec::std(
        "tensor_shape",
        "talqor_tensor_shape",
        &[P::Tensor],
        R::ListInt64,
    ),
    IntrinsicSpec::std("tensor_rank", "talqor_tensor_rank", &[P::Tensor], R::Int64),
    IntrinsicSpec::std(
        "tensor_numel",
        "talqor_tensor_numel",
        &[P::Tensor],
        R::Int64,
    ),
    IntrinsicSpec::std(
        "tensor_item",
        "talqor_tensor_item",
        &[P::Tensor],
        R::Float64,
    ),
    IntrinsicSpec::std(
        "tensor_reshape",
        "talqor_tensor_reshape",
        &[P::Tensor, P::List],
        R::Tensor,
    ),
    IntrinsicSpec::std(
        "tensor_view",
        "talqor_tensor_view",
        &[P::Tensor, P::List],
        R::Tensor,
    ),
    IntrinsicSpec::std(
        "tensor_broadcast_to",
        "talqor_tensor_broadcast_to",
        &[P::Tensor, P::List],
        R::Tensor,
    ),
    IntrinsicSpec::std(
        "tensor_transpose",
        "talqor_tensor_transpose",
        &[P::Tensor, P::Int64, P::Int64],
        R::Tensor,
    ),
    IntrinsicSpec::std(
        "tensor_slice",
        "talqor_tensor_slice",
        &[P::Tensor, P::Int64, P::Int64],
        R::Tensor,
    ),
    IntrinsicSpec::std(
        "tensor_contiguous",
        "talqor_tensor_contiguous",
        &[P::Tensor],
        R::Tensor,
    ),
    IntrinsicSpec::std(
        "tensor_add",
        "talqor_tensor_add",
        &[P::Tensor, P::Tensor],
        R::Tensor,
    ),
    IntrinsicSpec::std(
        "tensor_sub",
        "talqor_tensor_sub",
        &[P::Tensor, P::Tensor],
        R::Tensor,
    ),
    IntrinsicSpec::std(
        "tensor_mul",
        "talqor_tensor_mul",
        &[P::Tensor, P::Tensor],
        R::Tensor,
    ),
    IntrinsicSpec::std(
        "tensor_div",
        "talqor_tensor_div",
        &[P::Tensor, P::Tensor],
        R::Tensor,
    ),
    IntrinsicSpec::std(
        "tensor_matmul",
        "talqor_tensor_matmul",
        &[P::Tensor, P::Tensor],
        R::Tensor,
    ),
    IntrinsicSpec::std(
        "tensor_conv2d_valid",
        "talqor_tensor_conv2d_valid",
        &[P::Tensor, P::Tensor],
        R::Tensor,
    ),
    IntrinsicSpec::std(
        "tensor_embedding",
        "talqor_tensor_embedding",
        &[P::Tensor, P::Tensor],
        R::Tensor,
    ),
    IntrinsicSpec::std(
        "tensor_scale",
        "talqor_tensor_scale",
        &[P::Tensor, P::CoerceF64],
        R::Tensor,
    ),
    IntrinsicSpec::std("tensor_mean", "talqor_tensor_mean", &[P::Tensor], R::Tensor),
    IntrinsicSpec::std("tensor_relu", "talqor_tensor_relu", &[P::Tensor], R::Tensor),
    IntrinsicSpec::std(
        "tensor_sigmoid",
        "talqor_tensor_sigmoid",
        &[P::Tensor],
        R::Tensor,
    ),
    IntrinsicSpec::std(
        "tensor_softmax",
        "talqor_tensor_softmax",
        &[P::Tensor],
        R::Tensor,
    ),
    IntrinsicSpec::std("tensor_gelu", "talqor_tensor_gelu", &[P::Tensor], R::Tensor),
    IntrinsicSpec::std("tensor_grad", "talqor_tensor_grad", &[P::Tensor], R::Tensor),
    IntrinsicSpec::std(
        "tensor_layernorm",
        "talqor_tensor_layernorm",
        &[P::Tensor, P::Tensor, P::Tensor, P::CoerceF64],
        R::Tensor,
    ),
    IntrinsicSpec::std(
        "tensor_rmsnorm",
        "talqor_tensor_rmsnorm",
        &[P::Tensor, P::Tensor, P::CoerceF64],
        R::Tensor,
    ),
    IntrinsicSpec::std(
        "tensor_dropout",
        "talqor_tensor_dropout",
        &[P::Tensor, P::CoerceF64, P::Int64, P::Int64],
        R::Tensor,
    ),
    IntrinsicSpec::std(
        "tensor_requires_grad",
        "talqor_tensor_requires_grad",
        &[P::Tensor],
        R::Bool,
    ),
    IntrinsicSpec::std(
        "tensor_set_requires_grad",
        "talqor_tensor_set_requires_grad",
        &[P::Tensor, P::Bool],
        R::Void,
    ),
    IntrinsicSpec::std(
        "tensor_parameter",
        "talqor_tensor_parameter",
        &[P::Tensor],
        R::Tensor,
    ),
    IntrinsicSpec::std(
        "tensor_module_new",
        "talqor_tensor_module_new",
        &[],
        R::UntypedList,
    ),
    IntrinsicSpec::std(
        "tensor_module_add_parameter",
        "talqor_tensor_module_add_parameter",
        &[P::TensorModuleList, P::Tensor],
        R::Void,
    ),
    IntrinsicSpec::std(
        "tensor_module_parameters",
        "talqor_tensor_module_parameters",
        &[P::List],
        R::ListTensor,
    ),
    IntrinsicSpec::std(
        "tensor_backward",
        "talqor_tensor_backward",
        &[P::Tensor],
        R::Void,
    ),
    IntrinsicSpec::std(
        "tensor_zero_grad",
        "talqor_tensor_zero_grad",
        &[P::Tensor],
        R::Void,
    ),
    IntrinsicSpec::std(
        "tensor_sgd_step",
        "talqor_tensor_sgd_step",
        &[P::Tensor, P::CoerceF64],
        R::Void,
    ),
    IntrinsicSpec::std(
        "tensor_momentum_step",
        "talqor_tensor_momentum_step",
        &[P::Tensor, P::Tensor, P::CoerceF64, P::CoerceF64],
        R::Void,
    ),
    IntrinsicSpec::std(
        "tensor_adam_step",
        "talqor_tensor_adam_step",
        &[
            P::Tensor,
            P::Tensor,
            P::Tensor,
            P::CoerceF64,
            P::CoerceF64,
            P::CoerceF64,
            P::CoerceF64,
            P::Int64,
        ],
        R::Void,
    ),
    IntrinsicSpec::std(
        "tensor_adamw_step",
        "talqor_tensor_adamw_step",
        &[
            P::Tensor,
            P::Tensor,
            P::Tensor,
            P::CoerceF64,
            P::CoerceF64,
            P::CoerceF64,
            P::CoerceF64,
            P::CoerceF64,
            P::Int64,
        ],
        R::Void,
    ),
    IntrinsicSpec::std(
        "tensor_mse",
        "talqor_tensor_mse",
        &[P::Tensor, P::Tensor],
        R::Tensor,
    ),
    IntrinsicSpec::std(
        "tensor_bce",
        "talqor_tensor_bce",
        &[P::Tensor, P::Tensor],
        R::Tensor,
    ),
    IntrinsicSpec::std(
        "tensor_cross_entropy",
        "talqor_tensor_cross_entropy",
        &[P::Tensor, P::Tensor],
        R::Tensor,
    ),
    IntrinsicSpec::std(
        "tensor_set_backend",
        "talqor_tensor_set_backend",
        &[P::String],
        R::Bool,
    ),
    IntrinsicSpec::std(
        "tensor_get_backend",
        "talqor_tensor_get_backend",
        &[],
        R::String,
    ),
    IntrinsicSpec::std(
        "tensor_backend_of",
        "talqor_tensor_backend_of",
        &[P::Tensor],
        R::String,
    ),
    IntrinsicSpec::std(
        "tensor_to_device",
        "talqor_tensor_to_device",
        &[P::Tensor, P::String],
        R::Tensor,
    ),
    IntrinsicSpec::std(
        "tensor_device_of",
        "talqor_tensor_device_of",
        &[P::Tensor],
        R::String,
    ),
    // --- brook web ---
    IntrinsicSpec::std("brook_new", "talqor_brook_new", &[P::String], R::Int64),
    IntrinsicSpec::std(
        "brook_text",
        "talqor_brook_text",
        &[P::Int64, P::String, P::String],
        R::Void,
    ),
    IntrinsicSpec::std(
        "brook_text_method",
        "talqor_brook_text_method",
        &[P::Int64, P::String, P::String, P::String],
        R::Void,
    ),
    IntrinsicSpec::std(
        "brook_html_method",
        "talqor_brook_html_method",
        &[P::Int64, P::String, P::String, P::String],
        R::Void,
    ),
    IntrinsicSpec::std(
        "brook_json_object",
        "talqor_brook_json_object",
        &[P::Int64, P::String, P::Dict],
        R::Void,
    ),
    IntrinsicSpec::std(
        "brook_json_object_method",
        "talqor_brook_json_object_method",
        &[P::Int64, P::String, P::String, P::Dict],
        R::Void,
    ),
    IntrinsicSpec::std(
        "brook_json_array",
        "talqor_brook_json_array",
        &[P::Int64, P::String, P::List],
        R::Void,
    ),
    IntrinsicSpec::std(
        "brook_json_array_method",
        "talqor_brook_json_array_method",
        &[P::Int64, P::String, P::String, P::List],
        R::Void,
    ),
    IntrinsicSpec::std("brook_run", "talqor_brook_run", &[P::Int64], R::Void),
    // --- async task primitives (ADR 0003 §8) ---
    IntrinsicSpec::std("timer_sleep", "talqor_timer_new", &[P::Int64], R::Task),
    IntrinsicSpec::std(
        "io_read_line_async",
        "talqor_io_read_line_async",
        &[],
        R::Task,
    ),
    // --- cycle collector (ADR 0013 §5.2) ---
    IntrinsicSpec::std("gc_collect", "talqor_gc_collect", &[], R::Int64),
    IntrinsicSpec::std(
        "gc_collect_if_pending",
        "talqor_gc_collect_if_pending",
        &[],
        R::Int64,
    ),
    // --- opt-in SSCC Shadow Graph Oracle debug hooks (Milestone 4.0c) ---
    IntrinsicSpec::std(
        "oracle_bind",
        "talqor_sscc_oracle_bind",
        &[P::ClassPtr, P::Int64],
        R::Void,
    ),
    IntrinsicSpec::std(
        "oracle_snapshot",
        "talqor_sscc_oracle_snapshot",
        &[P::Int64],
        R::Void,
    ),
    // --- python bridge (ADR 0004) ---
    IntrinsicSpec::py("py_import", "talqor_py_import", &[P::String], R::PyObject),
    IntrinsicSpec::py(
        "py_call",
        "talqor_py_call",
        &[P::PyObject, P::String, P::List],
        R::PyObject,
    ),
    IntrinsicSpec::py(
        "py_call_func",
        "talqor_py_call_func",
        &[P::PyObject, P::List],
        R::PyObject,
    ),
    IntrinsicSpec::py(
        "py_getattr",
        "talqor_py_getattr",
        &[P::PyObject, P::String],
        R::PyObject,
    ),
    IntrinsicSpec::py(
        "py_setattr",
        "talqor_py_setattr",
        &[P::PyObject, P::String, P::PyObject],
        R::None,
    ),
    IntrinsicSpec::py("py_to_int", "talqor_py_to_int", &[P::PyObject], R::Int64),
    IntrinsicSpec::py(
        "py_to_float",
        "talqor_py_to_float",
        &[P::PyObject],
        R::Float64,
    ),
    IntrinsicSpec::py("py_to_str", "talqor_py_to_str", &[P::PyObject], R::String),
    IntrinsicSpec::py("py_to_bool", "talqor_py_to_bool", &[P::PyObject], R::Bool),
    IntrinsicSpec::py(
        "py_to_list",
        "talqor_py_to_list",
        &[P::PyObject],
        R::UntypedList,
    ),
    IntrinsicSpec::py("py_to_dict", "talqor_py_to_dict", &[P::PyObject], R::Dict),
    IntrinsicSpec::py(
        "py_from_int",
        "talqor_py_from_int",
        &[P::Int64],
        R::PyObject,
    ),
    IntrinsicSpec::py(
        "py_from_float",
        "talqor_py_from_float",
        &[P::Float64],
        R::PyObject,
    ),
    IntrinsicSpec::py(
        "py_from_str",
        "talqor_py_from_str",
        &[P::String],
        R::PyObject,
    ),
    IntrinsicSpec::py(
        "py_from_bool",
        "talqor_py_from_bool",
        &[P::Bool],
        R::PyObject,
    ),
    IntrinsicSpec::py(
        "py_from_list",
        "talqor_py_from_list",
        &[P::List],
        R::PyObject,
    ),
    IntrinsicSpec::py(
        "py_from_dict",
        "talqor_py_from_dict",
        &[P::Dict],
        R::PyObject,
    ),
];

fn lookup_intrinsic(name: &str) -> Option<&'static IntrinsicSpec> {
    INTRINSIC_TABLE.iter().find(|spec| spec.name == name)
}

fn coerce_to_f64(expr: HirExpr) -> HirExpr {
    let arg_ty = expr.ty();
    if arg_ty == TyKind::Float64 {
        expr
    } else {
        HirExpr::FloatCastCall {
            arg: Box::new(expr),
            arg_ty,
        }
    }
}

pub(super) fn is_builtin(name: &str) -> bool {
    matches!(
        name,
        "print" | "str" | "len" | "range" | "type" | "int" | "float" | "append" | "run_task"
    )
}

pub(super) fn is_stdlib_intrinsic(name: &str) -> bool {
    matches!(name, "abs" | "min" | "max") || lookup_intrinsic(name).is_some()
}

pub(super) fn stdlib_intrinsic_return_ty(name: &str) -> Option<TyKind> {
    lookup_intrinsic(name).map(|spec| spec.ret.to_ty())
}

impl HirLowering {
    /// Lower a stdlib intrinsic call to `HirExpr::RuntimeIntrinsic` with fail-fast
    /// arity and argument type checking. Returns `Option::None` only when `name`
    /// is not a stdlib intrinsic.
    pub(super) fn lower_stdlib_intrinsic(
        &mut self,
        name: &str,
        args: &[ast::Argument],
        call_span: Span,
    ) -> Option<HirExpr> {
        match name {
            "abs" => {
                if args.len() != 1 {
                    self.diagnostics.error(
                        call_span,
                        format!(
                            "intrinsic '{}' expects {} argument(s), got {}",
                            name,
                            1,
                            args.len()
                        ),
                    );
                    return Some(HirExpr::NoneLit);
                }
                let prev_diag_len = self.diagnostics.diagnostics.len();
                let arg_expr = self.lower_expr(&args[0].value);
                let had_inner_err = self.diagnostics.diagnostics.len() > prev_diag_len
                    && matches!(arg_expr, HirExpr::NoneLit);
                let actual_ty = arg_expr.ty();
                return match actual_ty {
                    TyKind::Float64 => Some(HirExpr::RuntimeIntrinsic {
                        func: "talqor_math_abs_f64".to_string(),
                        args: vec![arg_expr],
                        arg_types: vec![TyKind::Float64],
                        ret_ty: TyKind::Float64,
                    }),
                    TyKind::Int64 | TyKind::Any => Some(HirExpr::RuntimeIntrinsic {
                        func: "talqor_math_abs_i64".to_string(),
                        args: vec![arg_expr],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    }),
                    other => {
                        if !had_inner_err {
                            self.diagnostics.error(
                                args[0].span,
                                format!(
                                    "intrinsic 'abs' argument 1 expects int or float, got {}",
                                    other
                                ),
                            );
                        }
                        Some(HirExpr::NoneLit)
                    }
                };
            }
            "min" | "max" => {
                if args.len() != 2 {
                    self.diagnostics.error(
                        call_span,
                        format!(
                            "intrinsic '{}' expects {} argument(s), got {}",
                            name,
                            2,
                            args.len()
                        ),
                    );
                    return Some(HirExpr::NoneLit);
                }
                let mut lowered = Vec::with_capacity(2);
                let mut has_mismatch = false;
                for (idx, arg) in args.iter().enumerate() {
                    let prev_diag_len = self.diagnostics.diagnostics.len();
                    let expr = self.lower_expr(&arg.value);
                    let had_inner_err = self.diagnostics.diagnostics.len() > prev_diag_len
                        && matches!(expr, HirExpr::NoneLit);
                    let ty = expr.ty();
                    if !matches!(ty, TyKind::Int64 | TyKind::Float64 | TyKind::Any) {
                        if !had_inner_err {
                            self.diagnostics.error(
                                arg.span,
                                format!(
                                    "intrinsic '{}' argument {} expects int or float, got {}",
                                    name,
                                    idx + 1,
                                    ty
                                ),
                            );
                        }
                        has_mismatch = true;
                    } else {
                        lowered.push(expr);
                    }
                }
                if has_mismatch {
                    return Some(HirExpr::NoneLit);
                }
                let mut iter = lowered.into_iter();
                let lhs = iter.next().unwrap();
                let rhs = iter.next().unwrap();
                let use_f64 = lhs.ty() == TyKind::Float64 || rhs.ty() == TyKind::Float64;
                return if use_f64 {
                    let a = coerce_to_f64(lhs);
                    let b = coerce_to_f64(rhs);
                    let func = if name == "min" {
                        "talqor_math_min_f64"
                    } else {
                        "talqor_math_max_f64"
                    };
                    Some(HirExpr::RuntimeIntrinsic {
                        func: func.to_string(),
                        args: vec![a, b],
                        arg_types: vec![TyKind::Float64, TyKind::Float64],
                        ret_ty: TyKind::Float64,
                    })
                } else {
                    let func = if name == "min" {
                        "talqor_math_min_i64"
                    } else {
                        "talqor_math_max_i64"
                    };
                    Some(HirExpr::RuntimeIntrinsic {
                        func: func.to_string(),
                        args: vec![lhs, rhs],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    })
                };
            }
            _ => {}
        }

        let spec = lookup_intrinsic(name)?;

        if spec.python_only && !cfg!(feature = "python") {
            self.diagnostics.error(
                call_span,
                "Python bridge requires building Talqor with '--features python'".to_string(),
            );
            return Some(HirExpr::NoneLit);
        }

        if args.len() != spec.params.len() {
            self.diagnostics.error(
                call_span,
                format!(
                    "intrinsic '{}' expects {} argument(s), got {}",
                    name,
                    spec.params.len(),
                    args.len()
                ),
            );
            return Some(HirExpr::NoneLit);
        }

        let mut lowered_args = Vec::with_capacity(args.len());
        let mut arg_types = Vec::with_capacity(args.len());
        let mut has_mismatch = false;

        for (idx, (arg, &rule)) in args.iter().zip(spec.params.iter()).enumerate() {
            let prev_diag_len = self.diagnostics.diagnostics.len();
            let expr = self.lower_expr(&arg.value);
            let had_inner_err = self.diagnostics.diagnostics.len() > prev_diag_len
                && matches!(expr, HirExpr::NoneLit);
            let actual_ty = expr.ty();
            if !rule.accepts(&actual_ty) {
                if !had_inner_err {
                    self.diagnostics.error(
                        arg.span,
                        format!(
                            "intrinsic '{}' argument {} expects {}, got {}",
                            name,
                            idx + 1,
                            rule.expected_label(),
                            actual_ty
                        ),
                    );
                }
                has_mismatch = true;
            } else {
                lowered_args.push(rule.coerce_expr(expr));
                arg_types.push(rule.abi_ty());
            }
        }

        if has_mismatch {
            return Some(HirExpr::NoneLit);
        }

        Some(HirExpr::RuntimeIntrinsic {
            func: spec.runtime_sym.to_string(),
            args: lowered_args,
            arg_types,
            ret_ty: spec.ret.to_ty(),
        })
    }
}
