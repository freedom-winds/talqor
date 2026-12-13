//! Codegen — MIR to native code via Cranelift
//!
//! Per tech route S4.6 and S5.1:
//! - Semantics are fixed at MIR; backend is only optimization + code generation
//! - JIT mode (default for `talqor run` / `talqor repl`)
//! - AOT mode (for `talqor build`) — Phase 2+
//!
//! Cranelift is the default backend. An alternative LLVM backend
//! (ADR 0002) lives in the `llvm` submodule, gated behind the `llvm`
//! cargo feature and reachable only from `talqor build --backend=llvm`.

#[cfg(feature = "llvm")]
pub mod llvm;

#[cfg(feature = "llvm")]
pub use llvm::LlvmCompiler;

use crate::ast::{BinaryOp, UnaryOp};
use crate::hir::TyKind;
use crate::mir::opt::MirRuntimeIntrinsic;
use crate::mir::*;
use crate::runtime;

use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::types;
use cranelift_codegen::ir::{
    AbiParam, Block, BlockArg, FuncRef, InstBuilder, MemFlags, StackSlotData, StackSlotKind, Type,
    Value,
};
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Variable};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{FuncId, Linkage, Module};
use cranelift_object::{ObjectBuilder, ObjectModule};

use std::collections::HashMap;
use std::path::Path;

/// The Cranelift type used for all i64/bool/string-pointer values.
const I64: Type = types::I64;
/// The Cranelift type used for f64 values.
const F64: Type = types::F64;
const TALQOR_CONTAINER_LEN_OFFSET: i32 = 8;
const TALQOR_LIST_DATA_PTR_OFFSET: i32 = 16;
const TALQOR_VECTOR_DATA_PTR_OFFSET: i32 = 16;
const TALQOR_VECTOR_ELEMENT_BYTES: i64 = 8;
const TALQOR_LIST_I64_ELEMENT_BYTES: i64 = 8;

// ---------------------------------------------------------------------------
// Generic Cranelift Compiler (shared between JIT and AOT)
// ---------------------------------------------------------------------------

struct CraneliftCompiler<M: Module> {
    module: M,
    /// Maps Talqor function name -> compiled FuncId
    compiled_funcs: HashMap<String, FuncId>,
    /// Maps runtime function name -> FuncId
    runtime_funcs: HashMap<String, FuncId>,
}

impl<M: Module> CraneliftCompiler<M> {
    fn new(module: M) -> Self {
        Self {
            module,
            compiled_funcs: HashMap::new(),
            runtime_funcs: HashMap::new(),
        }
    }

    /// Compile all functions in the MIR module.
    fn compile_module(&mut self, mir: &MirModule) -> Result<(), String> {
        let prepared = crate::mir::low::prepare_module_for_codegen(mir);
        report_low_codegen_selection(&prepared);
        let mir = &prepared.module;
        self.declare_runtime_functions()?;
        self.declare_extern_functions(&mir.externs)?;
        for func in &mir.functions {
            self.declare_user_function(func)?;
        }
        for func in &mir.functions {
            self.define_function(func)?;
        }
        Ok(())
    }

    /// Declare user-written `extern "C"` functions (ADR 0001).
    /// Stored in `runtime_funcs` so they share the existing Linkage::Import
    /// + RuntimeCall lookup path.
    fn declare_extern_functions(
        &mut self,
        externs: &[crate::hir::HirExternFunction],
    ) -> Result<(), String> {
        for ext in externs {
            let mut sig = self.module.make_signature();
            for p in &ext.params {
                sig.params.push(AbiParam::new(ty_to_cl(p)));
            }
            if ext.return_ty != TyKind::Void {
                sig.returns.push(AbiParam::new(ty_to_cl(&ext.return_ty)));
            }
            let id = self
                .module
                .declare_function(&ext.name, Linkage::Import, &sig)
                .map_err(|e| format!("declare extern {}: {}", ext.name, e))?;
            self.runtime_funcs.insert(ext.name.clone(), id);
        }
        Ok(())
    }

    // -- Function declaration --

    fn declare_runtime_functions(&mut self) -> Result<(), String> {
        // Signature patterns:
        //   (params...) -> return
        // None = void return, Some(ty) = typed return

        let rt_sigs: &[(&str, &[Type], Option<Type>)] = &[
            // --- Object operations ---
            ("talqor_obj_new", &[I64, I64], Some(I64)),
            ("talqor_struct_new", &[I64, I64], Some(I64)),
            ("talqor_obj_get", &[I64, I64], Some(I64)),
            ("talqor_obj_get_f64", &[I64, I64], Some(F64)),
            ("talqor_obj_get_tag", &[I64, I64], Some(I64)),
            ("talqor_obj_set", &[I64, I64, I64], None),
            ("talqor_obj_set_f64", &[I64, I64, F64], None),
            ("talqor_obj_set_tag", &[I64, I64, I64], None),
            ("talqor_obj_clone", &[I64], Some(I64)),
            // --- List operations ---
            ("talqor_list_new", &[], Some(I64)),
            ("talqor_list_with_capacity", &[I64], Some(I64)),
            ("talqor_list_push", &[I64, I64, I64], None),
            ("talqor_list_push_f64", &[I64, F64], None),
            ("talqor_list_len", &[I64], Some(I64)),
            ("talqor_list_get_tag", &[I64, I64], Some(I64)),
            ("talqor_list_get_data", &[I64, I64], Some(I64)),
            ("talqor_list_get_data_f64", &[I64, I64], Some(F64)),
            ("talqor_list_set", &[I64, I64, I64, I64], None),
            ("talqor_list_set_f64", &[I64, I64, F64], None),
            ("talqor_list_slice", &[I64, I64, I64], Some(I64)),
            // --- Tuple operations ---
            ("talqor_tuple_new", &[I64], Some(I64)),
            ("talqor_tuple_set", &[I64, I64, I64, I64], None),
            ("talqor_tuple_set_f64", &[I64, I64, F64], None),
            ("talqor_tuple_get_tag", &[I64, I64], Some(I64)),
            ("talqor_tuple_get_data", &[I64, I64], Some(I64)),
            ("talqor_tuple_get_data_f64", &[I64, I64], Some(F64)),
            ("talqor_tuple_len", &[I64], Some(I64)),
            // --- Dict operations ---
            ("talqor_dict_new", &[], Some(I64)),
            ("talqor_dict_set", &[I64, I64, I64, I64], None),
            ("talqor_dict_set_f64", &[I64, I64, F64], None),
            ("talqor_dict_get_tag", &[I64, I64], Some(I64)),
            ("talqor_dict_get_data", &[I64, I64], Some(I64)),
            ("talqor_dict_get_data_f64", &[I64, I64], Some(F64)),
            ("talqor_dict_len", &[I64], Some(I64)),
            // --- Vector operations ---
            ("talqor_vec_new", &[], Some(I64)),
            ("talqor_vec_with_capacity", &[I64], Some(I64)),
            ("talqor_vec_push", &[I64, F64], None),
            ("talqor_vec_get", &[I64, I64], Some(F64)),
            ("talqor_vec_set", &[I64, I64, F64], None),
            ("talqor_vec_len", &[I64], Some(I64)),
            // --- v1.4 runtime intrinsic fallbacks ---
            ("talqor_intrinsic_list_len_known", &[I64], Some(I64)),
            (
                "talqor_intrinsic_list_push_reserved",
                &[I64, I64, I64],
                None,
            ),
            ("talqor_intrinsic_list_iter_next_fast", &[I64], Some(I64)),
            (
                "talqor_intrinsic_list_get_data_fused_i64",
                &[I64, I64],
                Some(I64),
            ),
            ("talqor_intrinsic_buffer_i64_new", &[I64], Some(I64)),
            (
                "talqor_intrinsic_buffer_i64_push_unchecked",
                &[I64, I64],
                None,
            ),
            (
                "talqor_intrinsic_buffer_i64_load_unchecked",
                &[I64, I64],
                Some(I64),
            ),
            ("talqor_intrinsic_buffer_i64_clear", &[I64], Some(I64)),
            ("talqor_intrinsic_buffer_f64_new", &[I64], Some(I64)),
            (
                "talqor_intrinsic_buffer_f64_push_unchecked",
                &[I64, F64],
                None,
            ),
            (
                "talqor_intrinsic_buffer_f64_load_unchecked",
                &[I64, I64],
                Some(F64),
            ),
            ("talqor_intrinsic_buffer_bool_new", &[I64], Some(I64)),
            (
                "talqor_intrinsic_buffer_bool_push_unchecked",
                &[I64, I64],
                None,
            ),
            (
                "talqor_intrinsic_buffer_bool_load_unchecked",
                &[I64, I64],
                Some(I64),
            ),
            (
                "talqor_intrinsic_list_pipeline_fusion_hit",
                &[I64],
                Some(I64),
            ),
            ("talqor_intrinsic_vector_len_known", &[I64], Some(I64)),
            (
                "talqor_intrinsic_vector_get_unchecked_guarded",
                &[I64, I64],
                Some(F64),
            ),
            (
                "talqor_intrinsic_vector_load_unchecked",
                &[I64, I64],
                Some(F64),
            ),
            ("talqor_intrinsic_string_builder_new", &[I64], Some(I64)),
            (
                "talqor_intrinsic_string_builder_append_literal",
                &[I64, I64, I64],
                Some(I64),
            ),
            (
                "talqor_intrinsic_string_builder_append_value",
                &[I64, I64],
                Some(I64),
            ),
            (
                "talqor_intrinsic_string_builder_append_int",
                &[I64, I64],
                Some(I64),
            ),
            (
                "talqor_intrinsic_string_builder_append_decorated_int",
                &[I64, I64, I64, I64, I64, I64],
                Some(I64),
            ),
            (
                "talqor_intrinsic_string_builder_append_float",
                &[I64, F64],
                Some(I64),
            ),
            (
                "talqor_intrinsic_string_builder_append_bool",
                &[I64, I64],
                Some(I64),
            ),
            ("talqor_intrinsic_string_builder_len", &[I64], Some(I64)),
            ("talqor_intrinsic_string_builder_clear", &[I64], Some(I64)),
            ("talqor_intrinsic_string_builder_finish", &[I64], Some(I64)),
            ("talqor_intrinsic_task_elision_hit", &[I64], Some(I64)),
            (
                "talqor_intrinsic_json_literal_specialization_hit",
                &[I64],
                Some(I64),
            ),
            ("talqor_task_note_await_ready", &[], None),
            ("talqor_task_note_await_pending", &[], None),
            ("talqor_task_note_await_error", &[], None),
            // --- Closure operations ---
            ("talqor_closure_new", &[I64, I64], Some(I64)),
            ("talqor_closure_get_func", &[I64], Some(I64)),
            ("talqor_closure_get_env", &[I64, I64], Some(I64)),
            ("talqor_closure_set_env", &[I64, I64, I64], None),
            ("talqor_closure_set_env_tag", &[I64, I64, I64], None),
            // --- Iterator operations ---
            ("talqor_iter_begin", &[], None),
            ("talqor_iter_yield", &[I64, I64], None),
            ("talqor_iter_yield_f64", &[F64], None),
            ("talqor_iter_end", &[], Some(I64)),
            ("talqor_iter_from_list", &[I64], Some(I64)),
            ("talqor_iter_from_range", &[I64, I64, I64], Some(I64)),
            ("talqor_iter_has_next", &[I64], Some(I64)),
            ("talqor_iter_next_tag", &[I64], Some(I64)),
            ("talqor_iter_next_data", &[I64], Some(I64)),
            // --- Exception operations ---
            ("talqor_raise", &[I64], None),
            ("talqor_has_exception", &[], Some(I64)),
            ("talqor_get_exception", &[], Some(I64)),
            ("talqor_clear_exception", &[], None),
            ("talqor_giveup", &[I64], None),
            // --- Print operations (Phase 1 legacy — single-arg print + newline) ---
            ("talqor_print_int", &[I64], None),
            ("talqor_print_float", &[F64], None),
            ("talqor_print_bool", &[I64], None),
            ("talqor_print_str", &[I64], None),
            // --- Write operations (Phase 2 multi-arg print) ---
            ("talqor_write_int", &[I64], None),
            ("talqor_write_float", &[F64], None),
            ("talqor_write_bool", &[I64], None),
            ("talqor_write_str", &[I64], None),
            ("talqor_write_obj", &[I64], None),
            ("talqor_write_tagged", &[I64, I64], None),
            ("talqor_write_list", &[I64], None),
            ("talqor_write_tuple", &[I64], None),
            ("talqor_write_dict", &[I64], None),
            ("talqor_write_vec", &[I64], None),
            ("talqor_write_tensor", &[I64], None),
            ("talqor_write_space", &[], None),
            ("talqor_write_newline", &[], None),
            // --- String operations ---
            ("talqor_str_from_int", &[I64], Some(I64)),
            ("talqor_str_from_float", &[F64], Some(I64)),
            ("talqor_str_from_bool", &[I64], Some(I64)),
            ("talqor_str_concat", &[I64, I64], Some(I64)),
            ("talqor_str_lit", &[I64, I64], Some(I64)),
            ("talqor_str_lit_immortal", &[I64, I64], Some(I64)),
            ("talqor_str_eq", &[I64, I64], Some(I64)),
            ("talqor_str_len", &[I64], Some(I64)),
            // --- Math / builtins ---
            ("talqor_pow_int", &[I64, I64], Some(I64)),
            ("talqor_int_decimal_len", &[I64], Some(I64)),
            ("talqor_pow_float", &[F64, F64], Some(F64)),
            ("talqor_fmod", &[F64, F64], Some(F64)),
            ("talqor_range", &[I64, I64, I64], Some(I64)),
            ("talqor_len", &[I64, I64], Some(I64)),
            ("talqor_type_of", &[I64], Some(I64)),
            ("talqor_int_cast", &[I64, I64], Some(I64)),
            ("talqor_float_cast", &[I64, I64], Some(F64)),
            ("talqor_append", &[I64, I64, I64], None),
            ("talqor_arc_retain", &[I64, I64], None),
            ("talqor_arc_release", &[I64, I64], None),
            ("talqor_flush", &[], None),
            // --- Stdlib: math ---
            ("talqor_math_sqrt", &[F64], Some(F64)),
            ("talqor_math_sin", &[F64], Some(F64)),
            ("talqor_math_cos", &[F64], Some(F64)),
            ("talqor_math_tan", &[F64], Some(F64)),
            ("talqor_math_asin", &[F64], Some(F64)),
            ("talqor_math_acos", &[F64], Some(F64)),
            ("talqor_math_atan", &[F64], Some(F64)),
            ("talqor_math_atan2", &[F64, F64], Some(F64)),
            ("talqor_math_log", &[F64], Some(F64)),
            ("talqor_math_log10", &[F64], Some(F64)),
            ("talqor_math_log2", &[F64], Some(F64)),
            ("talqor_math_exp", &[F64], Some(F64)),
            ("talqor_math_floor", &[F64], Some(F64)),
            ("talqor_math_ceil", &[F64], Some(F64)),
            ("talqor_math_round", &[F64], Some(F64)),
            ("talqor_math_abs_f64", &[F64], Some(F64)),
            ("talqor_math_abs_i64", &[I64], Some(I64)),
            ("talqor_math_min_i64", &[I64, I64], Some(I64)),
            ("talqor_math_max_i64", &[I64, I64], Some(I64)),
            ("talqor_math_min_f64", &[F64, F64], Some(F64)),
            ("talqor_math_max_f64", &[F64, F64], Some(F64)),
            // --- Stdlib: string ---
            ("talqor_str_upper", &[I64], Some(I64)),
            ("talqor_str_lower", &[I64], Some(I64)),
            ("talqor_str_trim", &[I64], Some(I64)),
            ("talqor_str_contains", &[I64, I64], Some(I64)),
            ("talqor_str_starts_with", &[I64, I64], Some(I64)),
            ("talqor_str_ends_with", &[I64, I64], Some(I64)),
            ("talqor_str_replace", &[I64, I64, I64], Some(I64)),
            ("talqor_str_split", &[I64, I64], Some(I64)),
            // --- Stdlib: io ---
            ("talqor_io_read_line", &[], Some(I64)),
            ("talqor_io_read_file", &[I64], Some(I64)),
            ("talqor_io_write_file", &[I64, I64], Some(I64)),
            ("talqor_io_file_exists", &[I64], Some(I64)),
            // --- Stdlib: json / sys / path / scientific kernels / brook ---
            ("talqor_json_loads_object", &[I64], Some(I64)),
            ("talqor_json_loads_array", &[I64], Some(I64)),
            ("talqor_json_dumps_dict", &[I64], Some(I64)),
            ("talqor_json_dumps_list", &[I64], Some(I64)),
            ("talqor_json_pretty_dict", &[I64], Some(I64)),
            ("talqor_json_pretty_list", &[I64], Some(I64)),
            ("talqor_sys_arg_count", &[], Some(I64)),
            ("talqor_sys_arg_at", &[I64], Some(I64)),
            ("talqor_sys_cwd", &[], Some(I64)),
            ("talqor_sys_env", &[I64], Some(I64)),
            ("talqor_path_join", &[I64, I64], Some(I64)),
            ("talqor_path_basename", &[I64], Some(I64)),
            ("talqor_path_dirname", &[I64], Some(I64)),
            ("talqor_path_stem", &[I64], Some(I64)),
            ("talqor_path_extension", &[I64], Some(I64)),
            ("talqor_path_normalize", &[I64], Some(I64)),
            ("talqor_time_now_ms", &[], Some(I64)),
            ("talqor_time_now_unix", &[], Some(F64)),
            ("talqor_time_sleep_ms", &[I64], None),
            ("talqor_hash_sha1", &[I64], Some(I64)),
            ("talqor_hash_sha256", &[I64], Some(I64)),
            ("talqor_vec_from_list", &[I64], Some(I64)),
            ("talqor_vec_sum", &[I64], Some(F64)),
            ("talqor_vec_mean", &[I64], Some(F64)),
            ("talqor_vec_dot", &[I64, I64], Some(F64)),
            ("talqor_vec_add", &[I64, I64], Some(I64)),
            ("talqor_vec_sub", &[I64, I64], Some(I64)),
            ("talqor_vec_scale", &[I64, F64], Some(I64)),
            ("talqor_vec_std", &[I64], Some(F64)),
            // Tensor runtime / autograd / backend
            ("talqor_tensor_from_list", &[I64, I64], Some(I64)),
            ("talqor_tensor_from_list_grad", &[I64, I64, I64], Some(I64)),
            ("talqor_tensor_zeros", &[I64], Some(I64)),
            ("talqor_tensor_ones", &[I64], Some(I64)),
            ("talqor_tensor_randn", &[I64, I64, F64], Some(I64)),
            ("talqor_tensor_data", &[I64], Some(I64)),
            ("talqor_tensor_shape", &[I64], Some(I64)),
            ("talqor_tensor_rank", &[I64], Some(I64)),
            ("talqor_tensor_numel", &[I64], Some(I64)),
            ("talqor_tensor_item", &[I64], Some(F64)),
            ("talqor_tensor_reshape", &[I64, I64], Some(I64)),
            ("talqor_tensor_view", &[I64, I64], Some(I64)),
            ("talqor_tensor_transpose", &[I64, I64, I64], Some(I64)),
            ("talqor_tensor_slice", &[I64, I64, I64], Some(I64)),
            ("talqor_tensor_broadcast_to", &[I64, I64], Some(I64)),
            ("talqor_tensor_contiguous", &[I64], Some(I64)),
            ("talqor_tensor_add", &[I64, I64], Some(I64)),
            ("talqor_tensor_sub", &[I64, I64], Some(I64)),
            ("talqor_tensor_mul", &[I64, I64], Some(I64)),
            ("talqor_tensor_div", &[I64, I64], Some(I64)),
            ("talqor_tensor_scale", &[I64, F64], Some(I64)),
            ("talqor_tensor_matmul", &[I64, I64], Some(I64)),
            ("talqor_tensor_mean", &[I64], Some(I64)),
            ("talqor_tensor_relu", &[I64], Some(I64)),
            ("talqor_tensor_sigmoid", &[I64], Some(I64)),
            ("talqor_tensor_softmax", &[I64], Some(I64)),
            ("talqor_tensor_gelu", &[I64], Some(I64)),
            ("talqor_tensor_conv2d_valid", &[I64, I64], Some(I64)),
            ("talqor_tensor_embedding", &[I64, I64], Some(I64)),
            ("talqor_tensor_layernorm", &[I64, I64, I64, F64], Some(I64)),
            ("talqor_tensor_rmsnorm", &[I64, I64, F64], Some(I64)),
            ("talqor_tensor_dropout", &[I64, F64, I64, I64], Some(I64)),
            ("talqor_tensor_requires_grad", &[I64], Some(I64)),
            ("talqor_tensor_set_requires_grad", &[I64, I64], None),
            ("talqor_tensor_parameter", &[I64], Some(I64)),
            ("talqor_tensor_module_new", &[], Some(I64)),
            ("talqor_tensor_module_add_parameter", &[I64, I64], None),
            ("talqor_tensor_module_parameters", &[I64], Some(I64)),
            ("talqor_tensor_backward", &[I64], None),
            ("talqor_tensor_zero_grad", &[I64], None),
            ("talqor_tensor_grad", &[I64], Some(I64)),
            ("talqor_tensor_sgd_step", &[I64, F64], None),
            ("talqor_tensor_momentum_step", &[I64, I64, F64, F64], None),
            (
                "talqor_tensor_adam_step",
                &[I64, I64, I64, F64, F64, F64, F64, I64],
                None,
            ),
            (
                "talqor_tensor_adamw_step",
                &[I64, I64, I64, F64, F64, F64, F64, F64, I64],
                None,
            ),
            ("talqor_tensor_mse", &[I64, I64], Some(I64)),
            ("talqor_tensor_bce", &[I64, I64], Some(I64)),
            ("talqor_tensor_cross_entropy", &[I64, I64], Some(I64)),
            ("talqor_tensor_set_backend", &[I64], Some(I64)),
            ("talqor_tensor_get_backend", &[], Some(I64)),
            ("talqor_tensor_backend_of", &[I64], Some(I64)),
            ("talqor_tensor_to_device", &[I64, I64], Some(I64)),
            ("talqor_tensor_device_of", &[I64], Some(I64)),
            ("talqor_brook_new", &[I64], Some(I64)),
            ("talqor_brook_text", &[I64, I64, I64], None),
            ("talqor_brook_text_method", &[I64, I64, I64, I64], None),
            ("talqor_brook_html_method", &[I64, I64, I64, I64], None),
            ("talqor_brook_json_object", &[I64, I64, I64], None),
            (
                "talqor_brook_json_object_method",
                &[I64, I64, I64, I64],
                None,
            ),
            ("talqor_brook_json_array", &[I64, I64, I64], None),
            (
                "talqor_brook_json_array_method",
                &[I64, I64, I64, I64],
                None,
            ),
            ("talqor_brook_run", &[I64], None),
            // --- Phase 4: async task runtime (ADR 0003) ---
            ("talqor_task_new", &[I64, I64, I64], Some(I64)),
            (
                "talqor_task_new_with_ptrs",
                &[I64, I64, I64, I64],
                Some(I64),
            ),
            ("talqor_timer_new", &[I64], Some(I64)),
            ("talqor_io_read_line_async", &[], Some(I64)),
            ("talqor_task_get_state", &[I64], Some(I64)),
            ("talqor_task_set_state", &[I64, I64], None),
            ("talqor_task_set_local_i64", &[I64, I64, I64], None),
            ("talqor_task_set_local_ptr", &[I64, I64, I64, I64], None),
            ("talqor_task_get_local_ptr", &[I64, I64], Some(I64)),
            ("talqor_task_get_local_i64", &[I64, I64], Some(I64)),
            ("talqor_task_set_local_f64", &[I64, I64, F64], None),
            ("talqor_task_get_local_f64", &[I64, I64], Some(F64)),
            ("talqor_task_set_awaiting", &[I64, I64], None),
            ("talqor_task_get_awaiting", &[I64], Some(I64)),
            ("talqor_task_propagate_error", &[I64], None),
            ("talqor_task_await_result", &[I64, I64], Some(I64)),
            ("talqor_task_set_result_i64", &[I64, I64, I64], None),
            ("talqor_task_set_result_f64", &[I64, F64], None),
            ("talqor_task_get_result_i64", &[I64], Some(I64)),
            ("talqor_task_get_result_f64", &[I64], Some(F64)),
            ("talqor_task_get_status", &[I64], Some(I64)),
            ("talqor_task_poll", &[I64], Some(I64)),
            ("talqor_task_cancel", &[I64], Some(I64)),
            ("talqor_task_run", &[I64], Some(I64)),
        ];

        for (name, params, ret) in rt_sigs {
            let mut sig = self.module.make_signature();
            for &p in *params {
                sig.params.push(AbiParam::new(p));
            }
            if let Some(r) = ret {
                sig.returns.push(AbiParam::new(*r));
            }

            let id = self
                .module
                .declare_function(name, Linkage::Import, &sig)
                .map_err(|e| format!("declare {}: {}", name, e))?;
            self.runtime_funcs.insert(name.to_string(), id);
        }

        #[cfg(feature = "python")]
        {
            let py_rt_sigs: &[(&str, &[Type], Option<Type>)] = &[
                ("talqor_py_import", &[I64], Some(I64)),
                ("talqor_py_call", &[I64, I64, I64], Some(I64)),
                ("talqor_py_call_func", &[I64, I64], Some(I64)),
                ("talqor_py_getattr", &[I64, I64], Some(I64)),
                ("talqor_py_setattr", &[I64, I64, I64], Some(I64)),
                ("talqor_py_to_int", &[I64], Some(I64)),
                ("talqor_py_to_float", &[I64], Some(F64)),
                ("talqor_py_to_str", &[I64], Some(I64)),
                ("talqor_py_to_bool", &[I64], Some(I64)),
                ("talqor_py_to_list", &[I64], Some(I64)),
                ("talqor_py_to_dict", &[I64], Some(I64)),
                ("talqor_py_from_int", &[I64], Some(I64)),
                ("talqor_py_from_float", &[F64], Some(I64)),
                ("talqor_py_from_str", &[I64], Some(I64)),
                ("talqor_py_from_bool", &[I64], Some(I64)),
                ("talqor_py_from_list", &[I64], Some(I64)),
                ("talqor_py_from_dict", &[I64], Some(I64)),
            ];

            for (name, params, ret) in py_rt_sigs {
                let mut sig = self.module.make_signature();
                for &p in *params {
                    sig.params.push(AbiParam::new(p));
                }
                if let Some(r) = ret {
                    sig.returns.push(AbiParam::new(*r));
                }

                let id = self
                    .module
                    .declare_function(name, Linkage::Import, &sig)
                    .map_err(|e| format!("declare {}: {}", name, e))?;
                self.runtime_funcs.insert(name.to_string(), id);
            }
        }

        Ok(())
    }

    fn declare_user_function(&mut self, func: &MirFunction) -> Result<(), String> {
        let mut sig = self.module.make_signature();
        for p in &func.sig.params {
            sig.params.push(AbiParam::new(ty_to_cl(p)));
        }
        if func.sig.return_ty != TyKind::Void {
            sig.returns
                .push(AbiParam::new(ty_to_cl(&func.sig.return_ty)));
        }

        // __talqor_main needs Export linkage for AOT linking
        let linkage = if func.name == "__talqor_main" {
            Linkage::Export
        } else {
            Linkage::Local
        };
        let id = self
            .module
            .declare_function(&func.name, linkage, &sig)
            .map_err(|e| format!("declare {}: {}", func.name, e))?;
        self.compiled_funcs.insert(func.name.clone(), id);
        Ok(())
    }

    // -- Function compilation --

    fn define_function(&mut self, func: &MirFunction) -> Result<(), String> {
        let func_id = *self
            .compiled_funcs
            .get(&func.name)
            .ok_or_else(|| format!("undeclared function: {}", func.name))?;

        let mut ctx = self.module.make_context();

        // Build signature
        for p in &func.sig.params {
            ctx.func.signature.params.push(AbiParam::new(ty_to_cl(p)));
        }
        if func.sig.return_ty != TyKind::Void {
            ctx.func
                .signature
                .returns
                .push(AbiParam::new(ty_to_cl(&func.sig.return_ty)));
        }

        let mut fb_ctx = FunctionBuilderContext::new();
        let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);

        // Declare all Cranelift variables for MIR locals
        let mut variables: Vec<Variable> = Vec::new();
        for local in &func.locals {
            let cl_ty = ty_to_cl(&local.ty);
            let var = builder.declare_var(cl_ty);
            variables.push(var);
        }

        // Create all Cranelift blocks
        let mut cl_blocks: Vec<Block> = Vec::new();
        for _ in &func.blocks {
            cl_blocks.push(builder.create_block());
        }

        // Entry block: append params
        let entry = cl_blocks[0];
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);

        // Bind function params to variables
        let params_vals: Vec<Value> = builder.block_params(entry).to_vec();
        for (i, val) in params_vals.iter().enumerate() {
            if i < variables.len() {
                builder.def_var(variables[i], *val);
            }
        }

        // Initialize all non-param locals to zero
        for local in &func.locals {
            let idx = local.id as usize;
            if idx >= func.sig.params.len() {
                let zero = match local.ty {
                    TyKind::Float64 => builder.ins().f64const(0.0),
                    _ => builder.ins().iconst(I64, 0),
                };
                builder.def_var(variables[idx], zero);
            }
        }

        // Import function references (both user and runtime)
        let mut func_refs: HashMap<String, FuncRef> = HashMap::new();
        for (name, &fid) in &self.compiled_funcs {
            let func_ref = self.module.declare_func_in_func(fid, builder.func);
            func_refs.insert(name.clone(), func_ref);
        }
        for (name, &fid) in &self.runtime_funcs {
            let func_ref = self.module.declare_func_in_func(fid, builder.func);
            func_refs.insert(name.clone(), func_ref);
        }

        // Compile each block
        for (mir_block_idx, mir_block) in func.blocks.iter().enumerate() {
            let cl_block = cl_blocks[mir_block_idx];

            if mir_block_idx > 0 {
                builder.switch_to_block(cl_block);
            }

            // Emit statements
            let mut stmt_idx = 0;
            while stmt_idx < mir_block.stmts.len() {
                if let Some((dst, value)) = try_emit_decorated_int_append(
                    &mut builder,
                    &mir_block.stmts[stmt_idx..],
                    &variables,
                    &func_refs,
                    &func.locals,
                ) {
                    builder.def_var(variables[dst as usize], value);
                    stmt_idx += 3;
                    continue;
                }
                match &mir_block.stmts[stmt_idx] {
                    MirStmt::Assign(dst, rvalue) => {
                        let val = emit_rvalue(
                            &mut builder,
                            rvalue,
                            &variables,
                            &func_refs,
                            &func.locals,
                            &self.module,
                        );
                        builder.def_var(variables[*dst as usize], val);
                    }
                }
                stmt_idx += 1;
            }

            // Emit terminator
            if let Some(ref term) = mir_block.terminator {
                match term {
                    MirTerminator::Return(op) => {
                        let val = load_operand(&mut builder, op, &variables, &func.locals);
                        // ARC: release pointer-type locals before return (skip main, params, return value)
                        if func.name != "__talqor_main" {
                            let ret_local = if let MirOperand::Local(id) = op {
                                Some(*id)
                            } else {
                                None
                            };
                            emit_arc_cleanup(
                                &mut builder,
                                &variables,
                                &func.locals,
                                &func_refs,
                                func.sig.params.len(),
                                ret_local,
                                &func.moved_locals,
                            );
                        }
                        builder.ins().return_(&[val]);
                    }
                    MirTerminator::ReturnVoid => {
                        // ARC: release pointer-type locals before return (skip main, params)
                        if func.name != "__talqor_main" {
                            emit_arc_cleanup(
                                &mut builder,
                                &variables,
                                &func.locals,
                                &func_refs,
                                func.sig.params.len(),
                                None,
                                &func.moved_locals,
                            );
                        }
                        builder.ins().return_(&[]);
                    }
                    MirTerminator::Goto(target) => {
                        builder.ins().jump(cl_blocks[*target as usize], &[]);
                    }
                    MirTerminator::Branch {
                        cond,
                        then_block,
                        else_block,
                    } => {
                        let cond_val = load_operand(&mut builder, cond, &variables, &func.locals);
                        builder.ins().brif(
                            cond_val,
                            cl_blocks[*then_block as usize],
                            &[],
                            cl_blocks[*else_block as usize],
                            &[],
                        );
                    }
                }
            }
        }

        // Seal all blocks at once (after all branches are placed — critical for while loops)
        builder.seal_all_blocks();
        builder.finalize();

        self.module
            .define_function(func_id, &mut ctx)
            .map_err(|e| format!("define {}: {}", func.name, e))?;
        self.module.clear_context(&mut ctx);
        Ok(())
    }
}

fn report_low_codegen_selection(prepared: &crate::mir::low::LowCodegenPreparation) {
    if std::env::var_os("TALQOR_LOWMIR_DIAGNOSTICS").is_none() {
        return;
    }
    eprintln!(
        "LOWMIR_CODEGEN lowered={} fallback={}",
        prepared.lowered_functions, prepared.fallback_functions
    );
    for diagnostic in &prepared.diagnostics {
        eprintln!("LOWMIR_CODEGEN {diagnostic}");
    }
}

// ---------------------------------------------------------------------------
// JIT Compiler — wraps CraneliftCompiler<JITModule>
// ---------------------------------------------------------------------------

pub struct JitCompiler {
    inner: CraneliftCompiler<JITModule>,
}

impl JitCompiler {
    pub fn new() -> Result<Self, String> {
        let mut flag_builder = settings::builder();
        flag_builder
            .set("opt_level", "speed")
            .map_err(|e| format!("cranelift settings: {}", e))?;
        flag_builder
            .set("is_pic", "false")
            .map_err(|e| format!("cranelift settings: {}", e))?;

        let isa_builder =
            cranelift_native::builder().map_err(|e| format!("cranelift native ISA: {}", e))?;
        let isa = isa_builder
            .finish(settings::Flags::new(flag_builder))
            .map_err(|e| format!("cranelift ISA: {}", e))?;

        let mut jit_builder = JITBuilder::with_isa(isa, cranelift_module::default_libcall_names());

        // Register ALL runtime symbols for JIT resolution
        register_jit_symbols(&mut jit_builder);

        // Fallback for user-declared `extern "C"` symbols (ADR 0001).
        // Resolves unknown names via the host process's symbol table —
        // dlsym(RTLD_DEFAULT, name) on Unix, GetProcAddress on Windows.
        jit_builder.symbol_lookup_fn(Box::new(|name: &str| host_symbol_lookup(name)));

        let module = JITModule::new(jit_builder);
        Ok(Self {
            inner: CraneliftCompiler::new(module),
        })
    }

    pub fn compile_and_run(&mut self, mir: &MirModule) -> Result<(), String> {
        self.inner.compile_module(mir)?;

        self.inner
            .module
            .finalize_definitions()
            .map_err(|e| format!("finalize: {}", e))?;

        if let Some(&main_id) = self.inner.compiled_funcs.get("__talqor_main") {
            let main_ptr = self.inner.module.get_finalized_function(main_id);
            let main_fn: extern "C" fn() = unsafe { std::mem::transmute(main_ptr) };
            main_fn();
        }

        Ok(())
    }
}

/// Register all runtime function pointers for JIT symbol resolution.
fn register_jit_symbols(jit_builder: &mut JITBuilder) {
    // Object operations
    jit_builder.symbol("talqor_obj_new", runtime::talqor_obj_new as *const u8);
    jit_builder.symbol("talqor_struct_new", runtime::talqor_struct_new as *const u8);
    jit_builder.symbol("talqor_obj_get", runtime::talqor_obj_get as *const u8);
    jit_builder.symbol(
        "talqor_obj_get_f64",
        runtime::talqor_obj_get_f64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_obj_get_tag",
        runtime::talqor_obj_get_tag as *const u8,
    );
    jit_builder.symbol("talqor_obj_set", runtime::talqor_obj_set as *const u8);
    jit_builder.symbol(
        "talqor_obj_set_f64",
        runtime::talqor_obj_set_f64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_obj_set_tag",
        runtime::talqor_obj_set_tag as *const u8,
    );
    jit_builder.symbol("talqor_obj_clone", runtime::talqor_obj_clone as *const u8);

    // List operations
    jit_builder.symbol("talqor_list_new", runtime::talqor_list_new as *const u8);
    jit_builder.symbol(
        "talqor_list_with_capacity",
        runtime::talqor_list_with_capacity as *const u8,
    );
    jit_builder.symbol("talqor_list_push", runtime::talqor_list_push as *const u8);
    jit_builder.symbol(
        "talqor_list_push_f64",
        runtime::talqor_list_push_f64 as *const u8,
    );
    jit_builder.symbol("talqor_list_len", runtime::talqor_list_len as *const u8);
    jit_builder.symbol(
        "talqor_list_get_tag",
        runtime::talqor_list_get_tag as *const u8,
    );
    jit_builder.symbol(
        "talqor_list_get_data",
        runtime::talqor_list_get_data as *const u8,
    );
    jit_builder.symbol(
        "talqor_list_get_data_f64",
        runtime::talqor_list_get_data_f64 as *const u8,
    );
    jit_builder.symbol("talqor_list_set", runtime::talqor_list_set as *const u8);
    jit_builder.symbol(
        "talqor_list_set_f64",
        runtime::talqor_list_set_f64 as *const u8,
    );
    jit_builder.symbol("talqor_list_slice", runtime::talqor_list_slice as *const u8);

    // Tuple operations
    jit_builder.symbol("talqor_tuple_new", runtime::talqor_tuple_new as *const u8);
    jit_builder.symbol("talqor_tuple_set", runtime::talqor_tuple_set as *const u8);
    jit_builder.symbol(
        "talqor_tuple_set_f64",
        runtime::talqor_tuple_set_f64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_tuple_get_tag",
        runtime::talqor_tuple_get_tag as *const u8,
    );
    jit_builder.symbol(
        "talqor_tuple_get_data",
        runtime::talqor_tuple_get_data as *const u8,
    );
    jit_builder.symbol(
        "talqor_tuple_get_data_f64",
        runtime::talqor_tuple_get_data_f64 as *const u8,
    );
    jit_builder.symbol("talqor_tuple_len", runtime::talqor_tuple_len as *const u8);

    // Dict operations
    jit_builder.symbol("talqor_dict_new", runtime::talqor_dict_new as *const u8);
    jit_builder.symbol("talqor_dict_set", runtime::talqor_dict_set as *const u8);
    jit_builder.symbol(
        "talqor_dict_set_f64",
        runtime::talqor_dict_set_f64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_dict_get_tag",
        runtime::talqor_dict_get_tag as *const u8,
    );
    jit_builder.symbol(
        "talqor_dict_get_data",
        runtime::talqor_dict_get_data as *const u8,
    );
    jit_builder.symbol(
        "talqor_dict_get_data_f64",
        runtime::talqor_dict_get_data_f64 as *const u8,
    );
    jit_builder.symbol("talqor_dict_len", runtime::talqor_dict_len as *const u8);

    // Vector operations
    jit_builder.symbol("talqor_vec_new", runtime::talqor_vec_new as *const u8);
    jit_builder.symbol(
        "talqor_vec_with_capacity",
        runtime::talqor_vec_with_capacity as *const u8,
    );
    jit_builder.symbol("talqor_vec_push", runtime::talqor_vec_push as *const u8);
    jit_builder.symbol("talqor_vec_get", runtime::talqor_vec_get as *const u8);
    jit_builder.symbol("talqor_vec_set", runtime::talqor_vec_set as *const u8);
    jit_builder.symbol("talqor_vec_len", runtime::talqor_vec_len as *const u8);

    // v1.4 runtime intrinsic fallbacks
    jit_builder.symbol(
        "talqor_intrinsic_list_len_known",
        runtime::talqor_intrinsic_list_len_known as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_list_push_reserved",
        runtime::talqor_intrinsic_list_push_reserved as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_list_iter_next_fast",
        runtime::talqor_intrinsic_list_iter_next_fast as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_list_get_data_fused_i64",
        runtime::talqor_intrinsic_list_get_data_fused_i64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_buffer_i64_new",
        runtime::talqor_intrinsic_buffer_i64_new as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_buffer_i64_push_unchecked",
        runtime::talqor_intrinsic_buffer_i64_push_unchecked as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_buffer_i64_load_unchecked",
        runtime::talqor_intrinsic_buffer_i64_load_unchecked as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_buffer_i64_clear",
        runtime::talqor_intrinsic_buffer_i64_clear as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_buffer_f64_new",
        runtime::talqor_intrinsic_buffer_f64_new as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_buffer_f64_push_unchecked",
        runtime::talqor_intrinsic_buffer_f64_push_unchecked as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_buffer_f64_load_unchecked",
        runtime::talqor_intrinsic_buffer_f64_load_unchecked as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_buffer_bool_new",
        runtime::talqor_intrinsic_buffer_bool_new as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_buffer_bool_push_unchecked",
        runtime::talqor_intrinsic_buffer_bool_push_unchecked as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_buffer_bool_load_unchecked",
        runtime::talqor_intrinsic_buffer_bool_load_unchecked as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_list_pipeline_fusion_hit",
        runtime::talqor_intrinsic_list_pipeline_fusion_hit as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_vector_len_known",
        runtime::talqor_intrinsic_vector_len_known as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_vector_get_unchecked_guarded",
        runtime::talqor_intrinsic_vector_get_unchecked_guarded as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_vector_load_unchecked",
        runtime::talqor_intrinsic_vector_load_unchecked as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_string_builder_new",
        runtime::talqor_intrinsic_string_builder_new as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_string_builder_append_literal",
        runtime::talqor_intrinsic_string_builder_append_literal as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_string_builder_append_value",
        runtime::talqor_intrinsic_string_builder_append_value as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_string_builder_append_int",
        runtime::talqor_intrinsic_string_builder_append_int as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_string_builder_append_decorated_int",
        runtime::talqor_intrinsic_string_builder_append_decorated_int as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_string_builder_append_float",
        runtime::talqor_intrinsic_string_builder_append_float as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_string_builder_append_bool",
        runtime::talqor_intrinsic_string_builder_append_bool as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_string_builder_len",
        runtime::talqor_intrinsic_string_builder_len as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_string_builder_clear",
        runtime::talqor_intrinsic_string_builder_clear as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_string_builder_finish",
        runtime::talqor_intrinsic_string_builder_finish as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_task_elision_hit",
        runtime::talqor_intrinsic_task_elision_hit as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_json_literal_specialization_hit",
        runtime::talqor_intrinsic_json_literal_specialization_hit as *const u8,
    );
    jit_builder.symbol(
        "talqor_task_note_await_ready",
        runtime::talqor_task_note_await_ready as *const u8,
    );
    jit_builder.symbol(
        "talqor_task_note_await_pending",
        runtime::talqor_task_note_await_pending as *const u8,
    );
    jit_builder.symbol(
        "talqor_task_note_await_error",
        runtime::talqor_task_note_await_error as *const u8,
    );

    // Closure operations
    jit_builder.symbol(
        "talqor_closure_new",
        runtime::talqor_closure_new as *const u8,
    );
    jit_builder.symbol(
        "talqor_closure_get_func",
        runtime::talqor_closure_get_func as *const u8,
    );
    jit_builder.symbol(
        "talqor_closure_get_env",
        runtime::talqor_closure_get_env as *const u8,
    );
    jit_builder.symbol(
        "talqor_closure_set_env",
        runtime::talqor_closure_set_env as *const u8,
    );
    jit_builder.symbol(
        "talqor_closure_set_env_tag",
        runtime::talqor_closure_set_env_tag as *const u8,
    );

    // Iterator operations
    jit_builder.symbol("talqor_iter_begin", runtime::talqor_iter_begin as *const u8);
    jit_builder.symbol("talqor_iter_yield", runtime::talqor_iter_yield as *const u8);
    jit_builder.symbol(
        "talqor_iter_yield_f64",
        runtime::talqor_iter_yield_f64 as *const u8,
    );
    jit_builder.symbol("talqor_iter_end", runtime::talqor_iter_end as *const u8);
    jit_builder.symbol(
        "talqor_iter_from_list",
        runtime::talqor_iter_from_list as *const u8,
    );
    jit_builder.symbol(
        "talqor_iter_from_range",
        runtime::talqor_iter_from_range as *const u8,
    );
    jit_builder.symbol(
        "talqor_iter_has_next",
        runtime::talqor_iter_has_next as *const u8,
    );
    jit_builder.symbol(
        "talqor_iter_next_tag",
        runtime::talqor_iter_next_tag as *const u8,
    );
    jit_builder.symbol(
        "talqor_iter_next_data",
        runtime::talqor_iter_next_data as *const u8,
    );

    // Exception operations
    jit_builder.symbol("talqor_raise", runtime::talqor_raise as *const u8);
    jit_builder.symbol(
        "talqor_has_exception",
        runtime::talqor_has_exception as *const u8,
    );
    jit_builder.symbol(
        "talqor_get_exception",
        runtime::talqor_get_exception as *const u8,
    );
    jit_builder.symbol(
        "talqor_clear_exception",
        runtime::talqor_clear_exception as *const u8,
    );
    jit_builder.symbol("talqor_giveup", runtime::talqor_giveup as *const u8);

    // Print operations
    jit_builder.symbol("talqor_print_int", runtime::talqor_print_int as *const u8);
    jit_builder.symbol(
        "talqor_print_float",
        runtime::talqor_print_float as *const u8,
    );
    jit_builder.symbol("talqor_print_bool", runtime::talqor_print_bool as *const u8);
    jit_builder.symbol("talqor_print_str", runtime::talqor_print_str as *const u8);

    // Write operations
    jit_builder.symbol("talqor_write_int", runtime::talqor_write_int as *const u8);
    jit_builder.symbol(
        "talqor_write_float",
        runtime::talqor_write_float as *const u8,
    );
    jit_builder.symbol("talqor_write_bool", runtime::talqor_write_bool as *const u8);
    jit_builder.symbol("talqor_write_str", runtime::talqor_write_str as *const u8);
    jit_builder.symbol("talqor_write_obj", runtime::talqor_write_obj as *const u8);
    jit_builder.symbol(
        "talqor_write_tagged",
        runtime::talqor_write_tagged as *const u8,
    );
    jit_builder.symbol("talqor_write_list", runtime::talqor_write_list as *const u8);
    jit_builder.symbol(
        "talqor_write_tuple",
        runtime::talqor_write_tuple as *const u8,
    );
    jit_builder.symbol("talqor_write_dict", runtime::talqor_write_dict as *const u8);
    jit_builder.symbol("talqor_write_vec", runtime::talqor_write_vec as *const u8);
    jit_builder.symbol(
        "talqor_write_tensor",
        runtime::talqor_write_tensor as *const u8,
    );
    jit_builder.symbol(
        "talqor_write_space",
        runtime::talqor_write_space as *const u8,
    );
    jit_builder.symbol(
        "talqor_write_newline",
        runtime::talqor_write_newline as *const u8,
    );

    // String operations
    jit_builder.symbol(
        "talqor_str_from_int",
        runtime::talqor_str_from_int as *const u8,
    );
    jit_builder.symbol(
        "talqor_str_from_float",
        runtime::talqor_str_from_float as *const u8,
    );
    jit_builder.symbol(
        "talqor_str_from_bool",
        runtime::talqor_str_from_bool as *const u8,
    );
    jit_builder.symbol("talqor_str_concat", runtime::talqor_str_concat as *const u8);
    jit_builder.symbol("talqor_str_lit", runtime::talqor_str_lit as *const u8);
    jit_builder.symbol(
        "talqor_str_lit_immortal",
        runtime::talqor_str_lit_immortal as *const u8,
    );
    jit_builder.symbol("talqor_str_eq", runtime::talqor_str_eq as *const u8);
    jit_builder.symbol("talqor_str_len", runtime::talqor_str_len as *const u8);

    // Math / builtins
    jit_builder.symbol("talqor_pow_int", runtime::talqor_pow_int as *const u8);
    jit_builder.symbol(
        "talqor_int_decimal_len",
        runtime::talqor_int_decimal_len as *const u8,
    );
    jit_builder.symbol("talqor_pow_float", runtime::talqor_pow_float as *const u8);
    jit_builder.symbol("talqor_fmod", runtime::talqor_fmod as *const u8);
    jit_builder.symbol("talqor_range", runtime::talqor_range as *const u8);
    jit_builder.symbol("talqor_len", runtime::talqor_len as *const u8);
    jit_builder.symbol("talqor_type_of", runtime::talqor_type_of as *const u8);
    jit_builder.symbol("talqor_int_cast", runtime::talqor_int_cast as *const u8);
    jit_builder.symbol("talqor_float_cast", runtime::talqor_float_cast as *const u8);
    jit_builder.symbol("talqor_append", runtime::talqor_append as *const u8);
    jit_builder.symbol("talqor_arc_retain", runtime::talqor_arc_retain as *const u8);
    jit_builder.symbol(
        "talqor_arc_release",
        runtime::talqor_arc_release as *const u8,
    );
    jit_builder.symbol("talqor_flush", runtime::talqor_flush as *const u8);

    // Stdlib: math
    jit_builder.symbol("talqor_math_sqrt", runtime::talqor_math_sqrt as *const u8);
    jit_builder.symbol("talqor_math_sin", runtime::talqor_math_sin as *const u8);
    jit_builder.symbol("talqor_math_cos", runtime::talqor_math_cos as *const u8);
    jit_builder.symbol("talqor_math_tan", runtime::talqor_math_tan as *const u8);
    jit_builder.symbol("talqor_math_asin", runtime::talqor_math_asin as *const u8);
    jit_builder.symbol("talqor_math_acos", runtime::talqor_math_acos as *const u8);
    jit_builder.symbol("talqor_math_atan", runtime::talqor_math_atan as *const u8);
    jit_builder.symbol("talqor_math_atan2", runtime::talqor_math_atan2 as *const u8);
    jit_builder.symbol("talqor_math_log", runtime::talqor_math_log as *const u8);
    jit_builder.symbol("talqor_math_log10", runtime::talqor_math_log10 as *const u8);
    jit_builder.symbol("talqor_math_log2", runtime::talqor_math_log2 as *const u8);
    jit_builder.symbol("talqor_math_exp", runtime::talqor_math_exp as *const u8);
    jit_builder.symbol("talqor_math_floor", runtime::talqor_math_floor as *const u8);
    jit_builder.symbol("talqor_math_ceil", runtime::talqor_math_ceil as *const u8);
    jit_builder.symbol("talqor_math_round", runtime::talqor_math_round as *const u8);
    jit_builder.symbol(
        "talqor_math_abs_f64",
        runtime::talqor_math_abs_f64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_math_abs_i64",
        runtime::talqor_math_abs_i64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_math_min_i64",
        runtime::talqor_math_min_i64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_math_max_i64",
        runtime::talqor_math_max_i64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_math_min_f64",
        runtime::talqor_math_min_f64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_math_max_f64",
        runtime::talqor_math_max_f64 as *const u8,
    );

    // Stdlib: string
    jit_builder.symbol("talqor_str_upper", runtime::talqor_str_upper as *const u8);
    jit_builder.symbol("talqor_str_lower", runtime::talqor_str_lower as *const u8);
    jit_builder.symbol("talqor_str_trim", runtime::talqor_str_trim as *const u8);
    jit_builder.symbol(
        "talqor_str_contains",
        runtime::talqor_str_contains as *const u8,
    );
    jit_builder.symbol(
        "talqor_str_starts_with",
        runtime::talqor_str_starts_with as *const u8,
    );
    jit_builder.symbol(
        "talqor_str_ends_with",
        runtime::talqor_str_ends_with as *const u8,
    );
    jit_builder.symbol(
        "talqor_str_replace",
        runtime::talqor_str_replace as *const u8,
    );
    jit_builder.symbol("talqor_str_split", runtime::talqor_str_split as *const u8);

    // Stdlib: io
    jit_builder.symbol(
        "talqor_io_read_line",
        runtime::talqor_io_read_line as *const u8,
    );
    jit_builder.symbol(
        "talqor_io_read_file",
        runtime::talqor_io_read_file as *const u8,
    );
    jit_builder.symbol(
        "talqor_io_write_file",
        runtime::talqor_io_write_file as *const u8,
    );
    jit_builder.symbol(
        "talqor_io_file_exists",
        runtime::talqor_io_file_exists as *const u8,
    );

    // Stdlib: json / sys / path / scientific kernels / brook
    jit_builder.symbol(
        "talqor_json_loads_object",
        runtime::talqor_json_loads_object as *const u8,
    );
    jit_builder.symbol(
        "talqor_json_loads_array",
        runtime::talqor_json_loads_array as *const u8,
    );
    jit_builder.symbol(
        "talqor_json_dumps_dict",
        runtime::talqor_json_dumps_dict as *const u8,
    );
    jit_builder.symbol(
        "talqor_json_dumps_list",
        runtime::talqor_json_dumps_list as *const u8,
    );
    jit_builder.symbol(
        "talqor_json_pretty_dict",
        runtime::talqor_json_pretty_dict as *const u8,
    );
    jit_builder.symbol(
        "talqor_json_pretty_list",
        runtime::talqor_json_pretty_list as *const u8,
    );
    jit_builder.symbol(
        "talqor_sys_arg_count",
        runtime::talqor_sys_arg_count as *const u8,
    );
    jit_builder.symbol("talqor_sys_arg_at", runtime::talqor_sys_arg_at as *const u8);
    jit_builder.symbol("talqor_sys_cwd", runtime::talqor_sys_cwd as *const u8);
    jit_builder.symbol("talqor_sys_env", runtime::talqor_sys_env as *const u8);
    jit_builder.symbol("talqor_path_join", runtime::talqor_path_join as *const u8);
    jit_builder.symbol(
        "talqor_path_basename",
        runtime::talqor_path_basename as *const u8,
    );
    jit_builder.symbol(
        "talqor_path_dirname",
        runtime::talqor_path_dirname as *const u8,
    );
    jit_builder.symbol("talqor_path_stem", runtime::talqor_path_stem as *const u8);
    jit_builder.symbol(
        "talqor_path_extension",
        runtime::talqor_path_extension as *const u8,
    );
    jit_builder.symbol(
        "talqor_path_normalize",
        runtime::talqor_path_normalize as *const u8,
    );
    jit_builder.symbol(
        "talqor_time_now_ms",
        runtime::talqor_time_now_ms as *const u8,
    );
    jit_builder.symbol(
        "talqor_time_now_unix",
        runtime::talqor_time_now_unix as *const u8,
    );
    jit_builder.symbol(
        "talqor_time_sleep_ms",
        runtime::talqor_time_sleep_ms as *const u8,
    );
    jit_builder.symbol("talqor_hash_sha1", runtime::talqor_hash_sha1 as *const u8);
    jit_builder.symbol(
        "talqor_hash_sha256",
        runtime::talqor_hash_sha256 as *const u8,
    );
    jit_builder.symbol(
        "talqor_vec_from_list",
        runtime::talqor_vec_from_list as *const u8,
    );
    jit_builder.symbol("talqor_vec_sum", runtime::talqor_vec_sum as *const u8);
    jit_builder.symbol("talqor_vec_mean", runtime::talqor_vec_mean as *const u8);
    jit_builder.symbol("talqor_vec_dot", runtime::talqor_vec_dot as *const u8);
    jit_builder.symbol("talqor_vec_add", runtime::talqor_vec_add as *const u8);
    jit_builder.symbol("talqor_vec_sub", runtime::talqor_vec_sub as *const u8);
    jit_builder.symbol("talqor_vec_scale", runtime::talqor_vec_scale as *const u8);
    jit_builder.symbol("talqor_vec_std", runtime::talqor_vec_std as *const u8);
    jit_builder.symbol(
        "talqor_tensor_from_list",
        runtime::talqor_tensor_from_list as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_from_list_grad",
        runtime::talqor_tensor_from_list_grad as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_zeros",
        runtime::talqor_tensor_zeros as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_ones",
        runtime::talqor_tensor_ones as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_randn",
        runtime::talqor_tensor_randn as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_data",
        runtime::talqor_tensor_data as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_shape",
        runtime::talqor_tensor_shape as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_rank",
        runtime::talqor_tensor_rank as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_numel",
        runtime::talqor_tensor_numel as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_item",
        runtime::talqor_tensor_item as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_reshape",
        runtime::talqor_tensor_reshape as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_view",
        runtime::talqor_tensor_view as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_transpose",
        runtime::talqor_tensor_transpose as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_slice",
        runtime::talqor_tensor_slice as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_broadcast_to",
        runtime::talqor_tensor_broadcast_to as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_contiguous",
        runtime::talqor_tensor_contiguous as *const u8,
    );
    jit_builder.symbol("talqor_tensor_add", runtime::talqor_tensor_add as *const u8);
    jit_builder.symbol("talqor_tensor_sub", runtime::talqor_tensor_sub as *const u8);
    jit_builder.symbol("talqor_tensor_mul", runtime::talqor_tensor_mul as *const u8);
    jit_builder.symbol("talqor_tensor_div", runtime::talqor_tensor_div as *const u8);
    jit_builder.symbol(
        "talqor_tensor_scale",
        runtime::talqor_tensor_scale as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_matmul",
        runtime::talqor_tensor_matmul as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_mean",
        runtime::talqor_tensor_mean as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_relu",
        runtime::talqor_tensor_relu as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_sigmoid",
        runtime::talqor_tensor_sigmoid as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_softmax",
        runtime::talqor_tensor_softmax as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_gelu",
        runtime::talqor_tensor_gelu as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_conv2d_valid",
        runtime::talqor_tensor_conv2d_valid as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_embedding",
        runtime::talqor_tensor_embedding as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_layernorm",
        runtime::talqor_tensor_layernorm as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_rmsnorm",
        runtime::talqor_tensor_rmsnorm as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_dropout",
        runtime::talqor_tensor_dropout as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_requires_grad",
        runtime::talqor_tensor_requires_grad as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_set_requires_grad",
        runtime::talqor_tensor_set_requires_grad as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_parameter",
        runtime::talqor_tensor_parameter as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_module_new",
        runtime::talqor_tensor_module_new as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_module_add_parameter",
        runtime::talqor_tensor_module_add_parameter as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_module_parameters",
        runtime::talqor_tensor_module_parameters as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_backward",
        runtime::talqor_tensor_backward as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_zero_grad",
        runtime::talqor_tensor_zero_grad as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_grad",
        runtime::talqor_tensor_grad as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_sgd_step",
        runtime::talqor_tensor_sgd_step as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_momentum_step",
        runtime::talqor_tensor_momentum_step as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_adam_step",
        runtime::talqor_tensor_adam_step as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_adamw_step",
        runtime::talqor_tensor_adamw_step as *const u8,
    );
    jit_builder.symbol("talqor_tensor_mse", runtime::talqor_tensor_mse as *const u8);
    jit_builder.symbol("talqor_tensor_bce", runtime::talqor_tensor_bce as *const u8);
    jit_builder.symbol(
        "talqor_tensor_cross_entropy",
        runtime::talqor_tensor_cross_entropy as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_set_backend",
        runtime::talqor_tensor_set_backend as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_get_backend",
        runtime::talqor_tensor_get_backend as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_backend_of",
        runtime::talqor_tensor_backend_of as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_to_device",
        runtime::talqor_tensor_to_device as *const u8,
    );
    jit_builder.symbol(
        "talqor_tensor_device_of",
        runtime::talqor_tensor_device_of as *const u8,
    );
    jit_builder.symbol("talqor_brook_new", runtime::talqor_brook_new as *const u8);
    jit_builder.symbol("talqor_brook_text", runtime::talqor_brook_text as *const u8);
    jit_builder.symbol(
        "talqor_brook_text_method",
        runtime::talqor_brook_text_method as *const u8,
    );
    jit_builder.symbol(
        "talqor_brook_html_method",
        runtime::talqor_brook_html_method as *const u8,
    );
    jit_builder.symbol(
        "talqor_brook_json_object",
        runtime::talqor_brook_json_object as *const u8,
    );
    jit_builder.symbol(
        "talqor_brook_json_object_method",
        runtime::talqor_brook_json_object_method as *const u8,
    );
    jit_builder.symbol(
        "talqor_brook_json_array",
        runtime::talqor_brook_json_array as *const u8,
    );
    jit_builder.symbol(
        "talqor_brook_json_array_method",
        runtime::talqor_brook_json_array_method as *const u8,
    );
    jit_builder.symbol("talqor_brook_run", runtime::talqor_brook_run as *const u8);

    // Phase 4: async task runtime (ADR 0003)
    jit_builder.symbol("talqor_task_new", runtime::talqor_task_new as *const u8);
    jit_builder.symbol(
        "talqor_task_new_with_ptrs",
        runtime::talqor_task_new_with_ptrs as *const u8,
    );
    jit_builder.symbol("talqor_timer_new", runtime::talqor_timer_new as *const u8);
    jit_builder.symbol(
        "talqor_io_read_line_async",
        runtime::talqor_io_read_line_async as *const u8,
    );
    jit_builder.symbol(
        "talqor_task_get_state",
        runtime::talqor_task_get_state as *const u8,
    );
    jit_builder.symbol(
        "talqor_task_set_state",
        runtime::talqor_task_set_state as *const u8,
    );
    jit_builder.symbol(
        "talqor_task_set_local_i64",
        runtime::talqor_task_set_local_i64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_task_set_local_ptr",
        runtime::talqor_task_set_local_ptr as *const u8,
    );
    jit_builder.symbol(
        "talqor_task_get_local_ptr",
        runtime::talqor_task_get_local_ptr as *const u8,
    );
    jit_builder.symbol(
        "talqor_task_get_local_i64",
        runtime::talqor_task_get_local_i64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_task_set_local_f64",
        runtime::talqor_task_set_local_f64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_task_get_local_f64",
        runtime::talqor_task_get_local_f64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_task_set_awaiting",
        runtime::talqor_task_set_awaiting as *const u8,
    );
    jit_builder.symbol(
        "talqor_task_get_awaiting",
        runtime::talqor_task_get_awaiting as *const u8,
    );
    jit_builder.symbol(
        "talqor_task_propagate_error",
        runtime::talqor_task_propagate_error as *const u8,
    );
    jit_builder.symbol(
        "talqor_task_await_result",
        runtime::talqor_task_await_result as *const u8,
    );
    jit_builder.symbol(
        "talqor_task_set_result_i64",
        runtime::talqor_task_set_result_i64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_task_set_result_f64",
        runtime::talqor_task_set_result_f64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_task_get_result_i64",
        runtime::talqor_task_get_result_i64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_task_get_result_f64",
        runtime::talqor_task_get_result_f64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_task_get_status",
        runtime::talqor_task_get_status as *const u8,
    );
    jit_builder.symbol("talqor_task_poll", runtime::talqor_task_poll as *const u8);
    jit_builder.symbol(
        "talqor_task_cancel",
        runtime::talqor_task_cancel as *const u8,
    );
    jit_builder.symbol("talqor_task_run", runtime::talqor_task_run as *const u8);

    #[cfg(feature = "python")]
    {
        jit_builder.symbol("talqor_py_import", runtime::talqor_py_import as *const u8);
        jit_builder.symbol("talqor_py_call", runtime::talqor_py_call as *const u8);
        jit_builder.symbol(
            "talqor_py_call_func",
            runtime::talqor_py_call_func as *const u8,
        );
        jit_builder.symbol("talqor_py_getattr", runtime::talqor_py_getattr as *const u8);
        jit_builder.symbol("talqor_py_setattr", runtime::talqor_py_setattr as *const u8);
        jit_builder.symbol("talqor_py_to_int", runtime::talqor_py_to_int as *const u8);
        jit_builder.symbol(
            "talqor_py_to_float",
            runtime::talqor_py_to_float as *const u8,
        );
        jit_builder.symbol("talqor_py_to_str", runtime::talqor_py_to_str as *const u8);
        jit_builder.symbol("talqor_py_to_bool", runtime::talqor_py_to_bool as *const u8);
        jit_builder.symbol("talqor_py_to_list", runtime::talqor_py_to_list as *const u8);
        jit_builder.symbol("talqor_py_to_dict", runtime::talqor_py_to_dict as *const u8);
        jit_builder.symbol(
            "talqor_py_from_int",
            runtime::talqor_py_from_int as *const u8,
        );
        jit_builder.symbol(
            "talqor_py_from_float",
            runtime::talqor_py_from_float as *const u8,
        );
        jit_builder.symbol(
            "talqor_py_from_str",
            runtime::talqor_py_from_str as *const u8,
        );
        jit_builder.symbol(
            "talqor_py_from_bool",
            runtime::talqor_py_from_bool as *const u8,
        );
        jit_builder.symbol(
            "talqor_py_from_list",
            runtime::talqor_py_from_list as *const u8,
        );
        jit_builder.symbol(
            "talqor_py_from_dict",
            runtime::talqor_py_from_dict as *const u8,
        );
    }
}

/// Look up a symbol in the host process (ADR 0001).
/// On Unix: dlsym(RTLD_DEFAULT, name).
/// On Windows: walks loaded modules via GetProcAddress.
fn host_symbol_lookup(name: &str) -> Option<*const u8> {
    #[cfg(unix)]
    unsafe {
        use std::ffi::CString;
        extern "C" {
            fn dlsym(handle: *mut std::ffi::c_void, symbol: *const i8) -> *mut std::ffi::c_void;
        }
        const RTLD_DEFAULT: *mut std::ffi::c_void = std::ptr::null_mut();
        let cname = CString::new(name).ok()?;
        let ptr = dlsym(RTLD_DEFAULT, cname.as_ptr());
        if ptr.is_null() {
            None
        } else {
            Some(ptr as *const u8)
        }
    }
    #[cfg(windows)]
    unsafe {
        use std::ffi::CString;
        type HMODULE = *mut std::ffi::c_void;
        type FARPROC = *mut std::ffi::c_void;
        extern "system" {
            fn GetModuleHandleA(lpModuleName: *const i8) -> HMODULE;
            fn GetProcAddress(hModule: HMODULE, lpProcName: *const i8) -> FARPROC;
            fn LoadLibraryA(lpLibFileName: *const i8) -> HMODULE;
        }
        let cname = CString::new(name).ok()?;

        // 1. Main process module.
        let exe_mod = GetModuleHandleA(std::ptr::null());
        if !exe_mod.is_null() {
            let ptr = GetProcAddress(exe_mod, cname.as_ptr());
            if !ptr.is_null() {
                return Some(ptr as *const u8);
            }
        }

        // 2. C runtime — msvcrt covers libc names like abs, strlen, printf.
        for lib in &[
            b"msvcrt.dll\0".as_ptr() as *const i8,
            b"ucrtbase.dll\0".as_ptr() as *const i8,
            b"kernel32.dll\0".as_ptr() as *const i8,
        ] {
            let h = LoadLibraryA(*lib);
            if !h.is_null() {
                let ptr = GetProcAddress(h, cname.as_ptr());
                if !ptr.is_null() {
                    return Some(ptr as *const u8);
                }
            }
        }
        None
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = name;
        None
    }
}

// ---------------------------------------------------------------------------
// AOT Compiler — wraps CraneliftCompiler<ObjectModule>
// ---------------------------------------------------------------------------

pub struct AotCompiler {
    inner: CraneliftCompiler<ObjectModule>,
}

impl AotCompiler {
    pub fn new() -> Result<Self, String> {
        let mut flag_builder = settings::builder();
        flag_builder
            .set("opt_level", "speed")
            .map_err(|e| format!("cranelift settings: {}", e))?;
        flag_builder
            .set("is_pic", "false")
            .map_err(|e| format!("cranelift settings: {}", e))?;

        let isa_builder =
            cranelift_native::builder().map_err(|e| format!("cranelift native ISA: {}", e))?;
        let isa = isa_builder
            .finish(settings::Flags::new(flag_builder))
            .map_err(|e| format!("cranelift ISA: {}", e))?;

        let obj_builder = ObjectBuilder::new(
            isa,
            "talqor_module",
            cranelift_module::default_libcall_names(),
        )
        .map_err(|e| format!("object builder: {}", e))?;

        let module = ObjectModule::new(obj_builder);
        Ok(Self {
            inner: CraneliftCompiler::new(module),
        })
    }

    pub fn compile_to_object(mut self, mir: &MirModule, output_path: &Path) -> Result<(), String> {
        // Compile all MIR functions
        self.inner.compile_module(mir)?;

        // Produce the object file
        // __talqor_main is exported with Export linkage so the linker wrapper can call it
        let product = self.inner.module.finish();
        let bytes = product.emit().map_err(|e| format!("emit object: {}", e))?;

        std::fs::write(output_path, bytes)
            .map_err(|e| format!("write object file '{}': {}", output_path.display(), e))?;

        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Helpers: MIR types → Cranelift types
// ---------------------------------------------------------------------------

fn ty_to_cl(ty: &TyKind) -> Type {
    match ty {
        TyKind::Float64 => F64,
        // All pointer-sized / integer-sized types → I64
        TyKind::Int64
        | TyKind::Bool
        | TyKind::String
        | TyKind::None
        | TyKind::Void
        | TyKind::Any
        | TyKind::Object
        | TyKind::Class(_)
        | TyKind::List(_)
        | TyKind::Nullable(_)
        | TyKind::Tuple
        | TyKind::Dict
        | TyKind::Vector
        | TyKind::Closure
        | TyKind::Iterator
        | TyKind::Exception
        | TyKind::Task
        | TyKind::PyObject
        | TyKind::Tensor => I64,
    }
}

// ---------------------------------------------------------------------------
// Load a MIR operand to a Cranelift Value
// ---------------------------------------------------------------------------

fn load_operand(
    builder: &mut FunctionBuilder,
    op: &MirOperand,
    vars: &[Variable],
    _locals: &[MirLocal],
) -> Value {
    match op {
        MirOperand::ConstInt(v) => builder.ins().iconst(I64, *v),
        MirOperand::ConstFloat(v) => builder.ins().f64const(*v),
        MirOperand::ConstBool(v) => builder.ins().iconst(I64, if *v { 1 } else { 0 }),
        MirOperand::Local(id) => builder.use_var(vars[*id as usize]),
    }
}

/// Load an operand, but coerce to a specific Cranelift type if needed.
/// For RuntimeCall emission where arg_types dictate the expected type.
fn load_operand_as(
    builder: &mut FunctionBuilder,
    op: &MirOperand,
    vars: &[Variable],
    locals: &[MirLocal],
    expected: Type,
) -> Value {
    let val = load_operand(builder, op, vars, locals);
    let actual = builder.func.dfg.value_type(val);
    if actual == expected {
        val
    } else if actual == I64 && expected == F64 {
        builder.ins().bitcast(F64, MemFlags::new(), val)
    } else if actual == F64 && expected == I64 {
        builder.ins().bitcast(I64, MemFlags::new(), val)
    } else {
        val
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BackendRuntimeFastPath {
    ContainerLenLoad,
    GuardedListI64Load,
    BufferPushUnchecked(TypedBufferElement),
    BufferLoadUnchecked(TypedBufferElement),
    BufferI64Clear,
    GuardedVectorLoad,
    UncheckedVectorLoad,
    Identity,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TypedBufferElement {
    I64,
    F64,
    Bool,
}

impl TypedBufferElement {
    fn ty(self) -> TyKind {
        match self {
            Self::I64 => TyKind::Int64,
            Self::F64 => TyKind::Float64,
            Self::Bool => TyKind::Bool,
        }
    }

    const fn clif_ty(self) -> Type {
        match self {
            Self::F64 => F64,
            Self::I64 | Self::Bool => I64,
        }
    }
}

fn backend_runtime_fast_path(func: &str) -> Option<BackendRuntimeFastPath> {
    match func {
        "talqor_intrinsic_list_len_known" | "talqor_intrinsic_vector_len_known" => {
            Some(BackendRuntimeFastPath::ContainerLenLoad)
        }
        "talqor_intrinsic_list_get_data_fused_i64" => {
            Some(BackendRuntimeFastPath::GuardedListI64Load)
        }
        "talqor_intrinsic_buffer_i64_push_unchecked" => Some(
            BackendRuntimeFastPath::BufferPushUnchecked(TypedBufferElement::I64),
        ),
        "talqor_intrinsic_buffer_i64_load_unchecked" => Some(
            BackendRuntimeFastPath::BufferLoadUnchecked(TypedBufferElement::I64),
        ),
        "talqor_intrinsic_buffer_f64_push_unchecked" => Some(
            BackendRuntimeFastPath::BufferPushUnchecked(TypedBufferElement::F64),
        ),
        "talqor_intrinsic_buffer_f64_load_unchecked" => Some(
            BackendRuntimeFastPath::BufferLoadUnchecked(TypedBufferElement::F64),
        ),
        "talqor_intrinsic_buffer_bool_push_unchecked" => Some(
            BackendRuntimeFastPath::BufferPushUnchecked(TypedBufferElement::Bool),
        ),
        "talqor_intrinsic_buffer_bool_load_unchecked" => Some(
            BackendRuntimeFastPath::BufferLoadUnchecked(TypedBufferElement::Bool),
        ),
        "talqor_intrinsic_buffer_i64_clear" => Some(BackendRuntimeFastPath::BufferI64Clear),
        "talqor_intrinsic_vector_get_unchecked_guarded" => {
            Some(BackendRuntimeFastPath::GuardedVectorLoad)
        }
        "talqor_intrinsic_vector_load_unchecked" => {
            Some(BackendRuntimeFastPath::UncheckedVectorLoad)
        }
        "talqor_intrinsic_string_builder_finish" => Some(BackendRuntimeFastPath::Identity),
        _ => None,
    }
}

fn runtime_signature_is(
    args: &[MirOperand],
    arg_types: &[TyKind],
    ret_ty: &TyKind,
    expected_args: &[TyKind],
    expected_ret: &TyKind,
) -> bool {
    args.len() == expected_args.len()
        && arg_types.len() == expected_args.len()
        && arg_types
            .iter()
            .zip(expected_args.iter())
            .all(|(a, b)| a.same_runtime_rep(b))
        && ret_ty.same_runtime_rep(expected_ret)
}

fn try_emit_runtime_intrinsic_fast_path(
    builder: &mut FunctionBuilder,
    func: &str,
    args: &[MirOperand],
    arg_types: &[TyKind],
    ret_ty: &TyKind,
    vars: &[Variable],
    locals: &[MirLocal],
) -> Option<Value> {
    match backend_runtime_fast_path(func)? {
        BackendRuntimeFastPath::ContainerLenLoad => {
            let expected_arg = match func {
                "talqor_intrinsic_list_len_known" => TyKind::untyped_list(),
                "talqor_intrinsic_vector_len_known" => TyKind::Vector,
                _ => return None,
            };
            if !runtime_signature_is(args, arg_types, ret_ty, &[expected_arg], &TyKind::Int64) {
                return None;
            }
            let ptr = load_operand_as(builder, &args[0], vars, locals, I64);
            Some(emit_nullable_i64_header_load(
                builder,
                ptr,
                TALQOR_CONTAINER_LEN_OFFSET,
            ))
        }
        BackendRuntimeFastPath::GuardedListI64Load => {
            if !runtime_signature_is(
                args,
                arg_types,
                ret_ty,
                &[TyKind::untyped_list(), TyKind::Int64],
                &TyKind::Int64,
            ) {
                return None;
            }
            let ptr = load_operand_as(builder, &args[0], vars, locals, I64);
            let idx = load_operand_as(builder, &args[1], vars, locals, I64);
            Some(emit_guarded_list_i64_load(builder, ptr, idx))
        }
        BackendRuntimeFastPath::BufferPushUnchecked(element) => {
            if !runtime_signature_is(
                args,
                arg_types,
                ret_ty,
                &[TyKind::untyped_list(), element.ty()],
                &TyKind::Void,
            ) {
                return None;
            }
            let ptr = load_operand_as(builder, &args[0], vars, locals, I64);
            let mut value = load_operand_as(builder, &args[1], vars, locals, element.clif_ty());
            if element == TypedBufferElement::Bool {
                let zero = builder.ins().iconst(I64, 0);
                let truthy = builder.ins().icmp(IntCC::NotEqual, value, zero);
                value = builder.ins().uextend(I64, truthy);
            }
            emit_buffer_push_unchecked(builder, ptr, value);
            Some(builder.ins().iconst(I64, 0))
        }
        BackendRuntimeFastPath::BufferLoadUnchecked(element) => {
            if !runtime_signature_is(
                args,
                arg_types,
                ret_ty,
                &[TyKind::untyped_list(), TyKind::Int64],
                &element.ty(),
            ) {
                return None;
            }
            let ptr = load_operand_as(builder, &args[0], vars, locals, I64);
            let idx = load_operand_as(builder, &args[1], vars, locals, I64);
            let value = emit_buffer_load_unchecked(builder, ptr, idx, element.clif_ty());
            if element == TypedBufferElement::Bool {
                let zero = builder.ins().iconst(I64, 0);
                let truthy = builder.ins().icmp(IntCC::NotEqual, value, zero);
                Some(builder.ins().uextend(I64, truthy))
            } else {
                Some(value)
            }
        }
        BackendRuntimeFastPath::BufferI64Clear => {
            if !runtime_signature_is(
                args,
                arg_types,
                ret_ty,
                &[TyKind::untyped_list()],
                &TyKind::untyped_list(),
            ) {
                return None;
            }
            let ptr = load_operand_as(builder, &args[0], vars, locals, I64);
            let zero = builder.ins().iconst(I64, 0);
            builder
                .ins()
                .store(MemFlags::new(), zero, ptr, TALQOR_CONTAINER_LEN_OFFSET);
            Some(ptr)
        }
        BackendRuntimeFastPath::GuardedVectorLoad => {
            if !runtime_signature_is(
                args,
                arg_types,
                ret_ty,
                &[TyKind::Vector, TyKind::Int64],
                &TyKind::Float64,
            ) {
                return None;
            }
            let ptr = load_operand_as(builder, &args[0], vars, locals, I64);
            let idx = load_operand_as(builder, &args[1], vars, locals, I64);
            Some(emit_guarded_vector_load(builder, ptr, idx))
        }
        BackendRuntimeFastPath::UncheckedVectorLoad => {
            if !runtime_signature_is(
                args,
                arg_types,
                ret_ty,
                &[TyKind::Vector, TyKind::Int64],
                &TyKind::Float64,
            ) {
                return None;
            }
            let ptr = load_operand_as(builder, &args[0], vars, locals, I64);
            let idx = load_operand_as(builder, &args[1], vars, locals, I64);
            Some(emit_unchecked_vector_load(builder, ptr, idx))
        }
        BackendRuntimeFastPath::Identity => {
            if !runtime_signature_is(args, arg_types, ret_ty, &[TyKind::String], &TyKind::String) {
                return None;
            }
            Some(load_operand_as(builder, &args[0], vars, locals, I64))
        }
    }
}

fn emit_nullable_i64_header_load(builder: &mut FunctionBuilder, ptr: Value, offset: i32) -> Value {
    let zero = builder.ins().iconst(I64, 0);
    let null_block = builder.create_block();
    let load_block = builder.create_block();
    let done_block = builder.create_block();
    builder.append_block_param(done_block, I64);

    let is_null = builder.ins().icmp(IntCC::Equal, ptr, zero);
    builder
        .ins()
        .brif(is_null, null_block, &[], load_block, &[]);

    builder.switch_to_block(null_block);
    jump_with_value(builder, done_block, zero);

    builder.switch_to_block(load_block);
    let loaded = builder.ins().load(I64, MemFlags::new(), ptr, offset);
    jump_with_value(builder, done_block, loaded);

    builder.switch_to_block(done_block);
    builder.block_params(done_block)[0]
}

fn emit_guarded_list_i64_load(builder: &mut FunctionBuilder, ptr: Value, idx: Value) -> Value {
    let zero = builder.ins().iconst(I64, 0);

    let zero_block = builder.create_block();
    let nonnull_block = builder.create_block();
    let done_block = builder.create_block();
    builder.append_block_param(done_block, I64);

    let is_null = builder.ins().icmp(IntCC::Equal, ptr, zero);
    builder
        .ins()
        .brif(is_null, zero_block, &[], nonnull_block, &[]);

    builder.switch_to_block(zero_block);
    jump_with_value(builder, done_block, zero);

    builder.switch_to_block(nonnull_block);
    let len = builder
        .ins()
        .load(I64, MemFlags::new(), ptr, TALQOR_CONTAINER_LEN_OFFSET);

    let neg_idx_block = builder.create_block();
    let nonneg_idx_block = builder.create_block();
    let normalized_block = builder.create_block();
    builder.append_block_param(normalized_block, I64);

    let is_negative_idx = builder.ins().icmp(IntCC::SignedLessThan, idx, zero);
    builder
        .ins()
        .brif(is_negative_idx, neg_idx_block, &[], nonneg_idx_block, &[]);

    builder.switch_to_block(neg_idx_block);
    let idx_plus_len = builder.ins().iadd(idx, len);
    jump_with_value(builder, normalized_block, idx_plus_len);

    builder.switch_to_block(nonneg_idx_block);
    jump_with_value(builder, normalized_block, idx);

    builder.switch_to_block(normalized_block);
    let normalized = builder.block_params(normalized_block)[0];

    let low_ok_block = builder.create_block();
    let load_block = builder.create_block();
    let low_bad = builder.ins().icmp(IntCC::SignedLessThan, normalized, zero);
    builder
        .ins()
        .brif(low_bad, zero_block, &[], low_ok_block, &[]);

    builder.switch_to_block(low_ok_block);
    let high_bad = builder
        .ins()
        .icmp(IntCC::SignedGreaterThanOrEqual, normalized, len);
    builder
        .ins()
        .brif(high_bad, zero_block, &[], load_block, &[]);

    builder.switch_to_block(load_block);
    let data_ptr = builder
        .ins()
        .load(I64, MemFlags::new(), ptr, TALQOR_LIST_DATA_PTR_OFFSET);
    let elem_size = builder.ins().iconst(I64, TALQOR_LIST_I64_ELEMENT_BYTES);
    let byte_offset = builder.ins().imul(normalized, elem_size);
    let elem_ptr = builder.ins().iadd(data_ptr, byte_offset);
    let loaded = builder.ins().load(I64, MemFlags::new(), elem_ptr, 0);
    jump_with_value(builder, done_block, loaded);

    builder.switch_to_block(done_block);
    builder.block_params(done_block)[0]
}

fn emit_buffer_push_unchecked(builder: &mut FunctionBuilder, ptr: Value, value: Value) {
    let len = builder
        .ins()
        .load(I64, MemFlags::new(), ptr, TALQOR_CONTAINER_LEN_OFFSET);
    let data_ptr = builder
        .ins()
        .load(I64, MemFlags::new(), ptr, TALQOR_LIST_DATA_PTR_OFFSET);
    let byte_offset = builder.ins().imul_imm(len, TALQOR_LIST_I64_ELEMENT_BYTES);
    let elem_ptr = builder.ins().iadd(data_ptr, byte_offset);
    builder.ins().store(MemFlags::new(), value, elem_ptr, 0);
    let next_len = builder.ins().iadd_imm(len, 1);
    builder
        .ins()
        .store(MemFlags::new(), next_len, ptr, TALQOR_CONTAINER_LEN_OFFSET);
}

fn emit_buffer_load_unchecked(
    builder: &mut FunctionBuilder,
    ptr: Value,
    idx: Value,
    element_ty: Type,
) -> Value {
    let data_ptr = builder
        .ins()
        .load(I64, MemFlags::new(), ptr, TALQOR_LIST_DATA_PTR_OFFSET);
    let byte_offset = builder.ins().imul_imm(idx, TALQOR_LIST_I64_ELEMENT_BYTES);
    let elem_ptr = builder.ins().iadd(data_ptr, byte_offset);
    builder.ins().load(element_ty, MemFlags::new(), elem_ptr, 0)
}

fn emit_guarded_vector_load(builder: &mut FunctionBuilder, ptr: Value, idx: Value) -> Value {
    let zero_i64 = builder.ins().iconst(I64, 0);
    let zero_f64 = builder.ins().f64const(0.0);

    let zero_block = builder.create_block();
    let nonnull_block = builder.create_block();
    let done_block = builder.create_block();
    builder.append_block_param(done_block, F64);

    let is_null = builder.ins().icmp(IntCC::Equal, ptr, zero_i64);
    builder
        .ins()
        .brif(is_null, zero_block, &[], nonnull_block, &[]);

    builder.switch_to_block(zero_block);
    jump_with_value(builder, done_block, zero_f64);

    builder.switch_to_block(nonnull_block);
    let len = builder
        .ins()
        .load(I64, MemFlags::new(), ptr, TALQOR_CONTAINER_LEN_OFFSET);

    let neg_idx_block = builder.create_block();
    let nonneg_idx_block = builder.create_block();
    let normalized_block = builder.create_block();
    builder.append_block_param(normalized_block, I64);

    let is_negative_idx = builder.ins().icmp(IntCC::SignedLessThan, idx, zero_i64);
    builder
        .ins()
        .brif(is_negative_idx, neg_idx_block, &[], nonneg_idx_block, &[]);

    builder.switch_to_block(neg_idx_block);
    let idx_plus_len = builder.ins().iadd(idx, len);
    jump_with_value(builder, normalized_block, idx_plus_len);

    builder.switch_to_block(nonneg_idx_block);
    jump_with_value(builder, normalized_block, idx);

    builder.switch_to_block(normalized_block);
    let normalized = builder.block_params(normalized_block)[0];

    let low_ok_block = builder.create_block();
    let load_block = builder.create_block();
    let low_bad = builder
        .ins()
        .icmp(IntCC::SignedLessThan, normalized, zero_i64);
    builder
        .ins()
        .brif(low_bad, zero_block, &[], low_ok_block, &[]);

    builder.switch_to_block(low_ok_block);
    let high_bad = builder
        .ins()
        .icmp(IntCC::SignedGreaterThanOrEqual, normalized, len);
    builder
        .ins()
        .brif(high_bad, zero_block, &[], load_block, &[]);

    builder.switch_to_block(load_block);
    let data_ptr = builder
        .ins()
        .load(I64, MemFlags::new(), ptr, TALQOR_VECTOR_DATA_PTR_OFFSET);
    let elem_size = builder.ins().iconst(I64, TALQOR_VECTOR_ELEMENT_BYTES);
    let byte_offset = builder.ins().imul(normalized, elem_size);
    let elem_ptr = builder.ins().iadd(data_ptr, byte_offset);
    let loaded = builder.ins().load(F64, MemFlags::new(), elem_ptr, 0);
    jump_with_value(builder, done_block, loaded);

    builder.switch_to_block(done_block);
    builder.block_params(done_block)[0]
}

fn emit_unchecked_vector_load(builder: &mut FunctionBuilder, ptr: Value, idx: Value) -> Value {
    let data_ptr = builder
        .ins()
        .load(I64, MemFlags::new(), ptr, TALQOR_VECTOR_DATA_PTR_OFFSET);
    let byte_offset = builder.ins().ishl_imm(idx, 3);
    let elem_ptr = builder.ins().iadd(data_ptr, byte_offset);
    builder.ins().load(F64, MemFlags::new(), elem_ptr, 0)
}

fn jump_with_value(builder: &mut FunctionBuilder, block: Block, value: Value) {
    let args = [BlockArg::Value(value)];
    builder.ins().jump(block, &args);
}

// ---------------------------------------------------------------------------
// Emit a MIR RValue as Cranelift instructions, return the result Value
// ---------------------------------------------------------------------------

fn try_emit_decorated_int_append(
    builder: &mut FunctionBuilder,
    stmts: &[MirStmt],
    vars: &[Variable],
    func_refs: &std::collections::HashMap<String, cranelift_codegen::ir::FuncRef>,
    locals: &[MirLocal],
) -> Option<(LocalId, Value)> {
    let [MirStmt::Assign(
        first_dst,
        MirRValue::StringBuilderAppendLiteral {
            builder: MirOperand::Local(first_builder),
            text: prefix,
        },
    ), MirStmt::Assign(
        int_dst,
        MirRValue::RuntimeCall {
            func,
            args,
            arg_types,
            ret_ty,
        },
    ), MirStmt::Assign(
        final_dst,
        MirRValue::StringBuilderAppendLiteral {
            builder: MirOperand::Local(final_builder),
            text: suffix,
        },
    ), ..] = stmts
    else {
        return None;
    };
    let [MirOperand::Local(int_builder), value] = args.as_slice() else {
        return None;
    };
    if first_dst != first_builder
        || first_dst != int_dst
        || first_dst != int_builder
        || first_dst != final_dst
        || first_dst != final_builder
        || func != MirRuntimeIntrinsic::StringBuilderAppendInt.runtime_name()
        || arg_types.as_slice() != [TyKind::String, TyKind::Int64]
        || *ret_ty != TyKind::String
    {
        return None;
    }

    let (prefix_ptr, prefix_len) = emit_stack_bytes(builder, prefix.as_bytes());
    let (suffix_ptr, suffix_len) = emit_stack_bytes(builder, suffix.as_bytes());
    let builder_value = load_operand_as(
        builder,
        &MirOperand::Local(*first_builder),
        vars,
        locals,
        I64,
    );
    let int_value = load_operand_as(builder, value, vars, locals, I64);
    let func_ref = func_refs[MirRuntimeIntrinsic::StringBuilderAppendDecoratedInt.runtime_name()];
    let call = builder.ins().call(
        func_ref,
        &[
            builder_value,
            prefix_ptr,
            prefix_len,
            int_value,
            suffix_ptr,
            suffix_len,
        ],
    );
    Some((*final_dst, builder.inst_results(call)[0]))
}

fn emit_stack_bytes(builder: &mut FunctionBuilder, bytes: &[u8]) -> (Value, Value) {
    let len = builder.ins().iconst(I64, bytes.len() as i64);
    if bytes.is_empty() {
        return (builder.ins().iconst(I64, 0), len);
    }
    let slot = builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        bytes.len() as u32,
        0,
    ));
    let address = builder.ins().stack_addr(I64, slot, 0);
    for (offset, byte) in bytes.iter().copied().enumerate() {
        let value = builder.ins().iconst(types::I8, byte as i64);
        builder
            .ins()
            .store(MemFlags::new(), value, address, offset as i32);
    }
    (address, len)
}

fn emit_rvalue<M: Module>(
    builder: &mut FunctionBuilder,
    rvalue: &MirRValue,
    vars: &[Variable],
    func_refs: &HashMap<String, FuncRef>,
    locals: &[MirLocal],
    module: &M,
) -> Value {
    match rvalue {
        MirRValue::Use(op) => load_operand(builder, op, vars, locals),

        MirRValue::BinaryOp(op, left, right, _result_ty) => {
            let l = load_operand(builder, left, vars, locals);
            let r = load_operand(builder, right, vars, locals);
            emit_binary(builder, *op, l, r, mir_operand_ty(left, locals), func_refs)
        }

        MirRValue::UnaryOp(op, operand, _result_ty) => {
            let v = load_operand(builder, operand, vars, locals);
            emit_unary(builder, *op, v, mir_operand_ty(operand, locals))
        }

        MirRValue::Call { func, args, ret_ty } => {
            let func_ref = func_refs
                .get(func)
                .unwrap_or_else(|| panic!("undefined function in codegen: {}", func));
            let arg_vals: Vec<Value> = args
                .iter()
                .map(|a| load_operand(builder, a, vars, locals))
                .collect();
            let inst = builder.ins().call(*func_ref, &arg_vals);
            if *ret_ty == TyKind::Void {
                builder.ins().iconst(I64, 0)
            } else {
                builder.inst_results(inst)[0]
            }
        }

        // ---- Phase 2: RuntimeCall ----
        MirRValue::RuntimeCall {
            func,
            args,
            arg_types,
            ret_ty,
        } => {
            if let Some(value) = try_emit_runtime_intrinsic_fast_path(
                builder, func, args, arg_types, ret_ty, vars, locals,
            ) {
                return value;
            }

            let func_ref = func_refs
                .get(func.as_str())
                .unwrap_or_else(|| panic!("undefined runtime function in codegen: {}", func));

            // Load args with correct types based on arg_types
            let arg_vals: Vec<Value> = args
                .iter()
                .zip(arg_types.iter())
                .map(|(a, ty)| {
                    let expected_cl = ty_to_cl(ty);
                    load_operand_as(builder, a, vars, locals, expected_cl)
                })
                .collect();

            let inst = builder.ins().call(*func_ref, &arg_vals);

            match ret_ty {
                TyKind::Void => builder.ins().iconst(I64, 0),
                _ => builder.inst_results(inst)[0],
            }
        }

        // ---- Phase 2: FuncAddr ----
        MirRValue::FuncAddr(name) => {
            // All functions are already imported into func_refs during define_function
            let func_ref = func_refs
                .get(name.as_str())
                .unwrap_or_else(|| panic!("FuncAddr: undefined function '{}'", name));
            builder.ins().func_addr(I64, *func_ref)
        }

        // ---- Phase 2: ClosureCall ----
        MirRValue::ClosureCall {
            closure,
            args,
            arg_types,
            ret_ty,
        } => {
            // 1. Get the closure pointer
            let closure_ptr = load_operand(builder, closure, vars, locals);

            // 2. Get the function pointer from the closure
            let get_func_ref = func_refs["talqor_closure_get_func"];
            let inst = builder.ins().call(get_func_ref, &[closure_ptr]);
            let func_ptr = builder.inst_results(inst)[0];

            // 3. Build the call_indirect signature: (env_ptr: I64, params...) -> ret_ty
            let mut sig = module.make_signature();
            // First param is always the environment pointer (the closure itself)
            sig.params.push(AbiParam::new(I64));
            // Then the user's parameters
            for aty in arg_types {
                sig.params.push(AbiParam::new(ty_to_cl(aty)));
            }
            if *ret_ty != TyKind::Void {
                sig.returns.push(AbiParam::new(ty_to_cl(ret_ty)));
            }

            let sig_ref = builder.import_signature(sig);

            // 4. Build argument list: [closure_ptr, args...]
            let mut call_args: Vec<Value> = Vec::with_capacity(1 + args.len());
            call_args.push(closure_ptr);
            for (a, aty) in args.iter().zip(arg_types.iter()) {
                call_args.push(load_operand_as(builder, a, vars, locals, ty_to_cl(aty)));
            }

            // 5. call_indirect
            let inst = builder.ins().call_indirect(sig_ref, func_ptr, &call_args);

            if *ret_ty == TyKind::Void {
                builder.ins().iconst(I64, 0)
            } else {
                builder.inst_results(inst)[0]
            }
        }

        // ---- Phase 2: PowInt / PowFloat ----
        MirRValue::PowInt(left, right) => {
            let l = load_operand(builder, left, vars, locals);
            let r = load_operand(builder, right, vars, locals);
            let fref = func_refs["talqor_pow_int"];
            let inst = builder.ins().call(fref, &[l, r]);
            builder.inst_results(inst)[0]
        }

        MirRValue::PowFloat(left, right) => {
            let l = load_operand_as(builder, left, vars, locals, F64);
            let r = load_operand_as(builder, right, vars, locals, F64);
            let fref = func_refs["talqor_pow_float"];
            let inst = builder.ins().call(fref, &[l, r]);
            builder.inst_results(inst)[0]
        }

        // ---- Phase 1 legacy: Print operations ----
        MirRValue::PrintInt(op) => {
            let val = load_operand(builder, op, vars, locals);
            let fref = func_refs["talqor_print_int"];
            builder.ins().call(fref, &[val]);
            builder.ins().iconst(I64, 0)
        }

        MirRValue::PrintFloat(op) => {
            let val = load_operand_as(builder, op, vars, locals, F64);
            let fref = func_refs["talqor_print_float"];
            builder.ins().call(fref, &[val]);
            builder.ins().iconst(I64, 0)
        }

        MirRValue::PrintBool(op) => {
            let val = load_operand(builder, op, vars, locals);
            let fref = func_refs["talqor_print_bool"];
            builder.ins().call(fref, &[val]);
            builder.ins().iconst(I64, 0)
        }

        MirRValue::PrintStr(op) => {
            let val = load_operand(builder, op, vars, locals);
            let fref = func_refs["talqor_print_str"];
            builder.ins().call(fref, &[val]);
            builder.ins().iconst(I64, 0)
        }

        // ---- String operations ----
        MirRValue::StrFromInt(op) => {
            let val = load_operand(builder, op, vars, locals);
            let fref = func_refs["talqor_str_from_int"];
            let inst = builder.ins().call(fref, &[val]);
            builder.inst_results(inst)[0]
        }

        MirRValue::StrFromFloat(op) => {
            let val = load_operand_as(builder, op, vars, locals, F64);
            let fref = func_refs["talqor_str_from_float"];
            let inst = builder.ins().call(fref, &[val]);
            builder.inst_results(inst)[0]
        }

        MirRValue::StrConcat(a, b) => {
            let a_val = load_operand(builder, a, vars, locals);
            let b_val = load_operand(builder, b, vars, locals);
            let fref = func_refs["talqor_str_concat"];
            let inst = builder.ins().call(fref, &[a_val, b_val]);
            builder.inst_results(inst)[0]
        }

        MirRValue::StringLit(s) | MirRValue::ImmortalStringLit(s) => {
            // Embed the string bytes as constants, call talqor_str_lit(ptr, len)
            let bytes = s.as_bytes();
            let len = bytes.len();

            // Use a stack slot to store the literal bytes
            let slot = builder.create_sized_stack_slot(StackSlotData::new(
                StackSlotKind::ExplicitSlot,
                len as u32,
                0,
            ));
            let slot_addr = builder.ins().stack_addr(I64, slot, 0);

            // Store bytes into the stack slot
            for (i, &byte) in bytes.iter().enumerate() {
                let byte_val = builder.ins().iconst(types::I8, byte as i64);
                builder
                    .ins()
                    .store(MemFlags::new(), byte_val, slot_addr, i as i32);
            }

            let len_val = builder.ins().iconst(I64, len as i64);
            let runtime_name = if matches!(rvalue, MirRValue::ImmortalStringLit(_)) {
                "talqor_str_lit_immortal"
            } else {
                "talqor_str_lit"
            };
            let fref = func_refs[runtime_name];
            let inst = builder.ins().call(fref, &[slot_addr, len_val]);
            builder.inst_results(inst)[0]
        }

        MirRValue::StringBuilderAppendLiteral {
            builder: builder_op,
            text,
        } => {
            let builder_val = load_operand(builder, builder_op, vars, locals);
            let len = text.len();
            let ptr_val = if len == 0 {
                builder.ins().iconst(I64, 0)
            } else {
                let slot = builder.create_sized_stack_slot(StackSlotData::new(
                    StackSlotKind::ExplicitSlot,
                    len as u32,
                    0,
                ));
                let slot_addr = builder.ins().stack_addr(I64, slot, 0);
                for (i, &byte) in text.as_bytes().iter().enumerate() {
                    let byte_val = builder.ins().iconst(types::I8, byte as i64);
                    builder
                        .ins()
                        .store(MemFlags::new(), byte_val, slot_addr, i as i32);
                }
                slot_addr
            };
            let len_val = builder.ins().iconst(I64, len as i64);
            let fref = func_refs["talqor_intrinsic_string_builder_append_literal"];
            let inst = builder.ins().call(fref, &[builder_val, ptr_val, len_val]);
            builder.inst_results(inst)[0]
        }
    }
}

fn mir_operand_ty(operand: &MirOperand, locals: &[MirLocal]) -> TyKind {
    match operand {
        MirOperand::Local(local) => locals[*local as usize].ty.clone(),
        MirOperand::ConstInt(_) => TyKind::Int64,
        MirOperand::ConstFloat(_) => TyKind::Float64,
        MirOperand::ConstBool(_) => TyKind::Bool,
    }
}

// ---------------------------------------------------------------------------
// Binary operations
// ---------------------------------------------------------------------------

fn emit_binary(
    builder: &mut FunctionBuilder,
    op: BinaryOp,
    l: Value,
    r: Value,
    _ty: TyKind,
    func_refs: &HashMap<String, FuncRef>,
) -> Value {
    use BinaryOp::*;

    let l_type = builder.func.dfg.value_type(l);
    let r_type = builder.func.dfg.value_type(r);

    let is_float_op = l_type == F64 || r_type == F64;

    if is_float_op {
        // StrictEq across different types always returns false
        if op == StrictEq && l_type != r_type {
            return builder.ins().iconst(I64, 0);
        }

        // Coerce both operands to F64 if needed (int-to-float promotion)
        let lf = if l_type == I64 {
            builder.ins().fcvt_from_sint(F64, l)
        } else {
            l
        };
        let rf = if r_type == I64 {
            builder.ins().fcvt_from_sint(F64, r)
        } else {
            r
        };

        match op {
            Add => builder.ins().fadd(lf, rf),
            Sub => builder.ins().fsub(lf, rf),
            Mul => builder.ins().fmul(lf, rf),
            Div => builder.ins().fdiv(lf, rf),
            Mod => {
                let fref = func_refs["talqor_fmod"];
                let inst = builder.ins().call(fref, &[lf, rf]);
                builder.inst_results(inst)[0]
            }
            Pow => {
                // Should not reach here — MIR lowering converts Pow to PowFloat
                builder.ins().fmul(lf, rf)
            }
            Lt => {
                let cmp = builder.ins().fcmp(FloatCC::LessThan, lf, rf);
                builder.ins().uextend(I64, cmp)
            }
            Gt => {
                let cmp = builder.ins().fcmp(FloatCC::GreaterThan, lf, rf);
                builder.ins().uextend(I64, cmp)
            }
            Le => {
                let cmp = builder.ins().fcmp(FloatCC::LessThanOrEqual, lf, rf);
                builder.ins().uextend(I64, cmp)
            }
            Ge => {
                let cmp = builder.ins().fcmp(FloatCC::GreaterThanOrEqual, lf, rf);
                builder.ins().uextend(I64, cmp)
            }
            Eq => {
                let cmp = builder.ins().fcmp(FloatCC::Equal, lf, rf);
                builder.ins().uextend(I64, cmp)
            }
            StrictEq => {
                // Both are F64 at this point (same type)
                let cmp = builder.ins().fcmp(FloatCC::Equal, lf, rf);
                builder.ins().uextend(I64, cmp)
            }
            Ne => {
                let cmp = builder.ins().fcmp(FloatCC::NotEqual, lf, rf);
                builder.ins().uextend(I64, cmp)
            }
            And => builder.ins().band(lf, rf),
            Or => builder.ins().bor(lf, rf),
            _ => builder.ins().fadd(lf, rf),
        }
    } else {
        // Integer operations
        match op {
            Add => builder.ins().iadd(l, r),
            Sub => builder.ins().isub(l, r),
            Mul => builder.ins().imul(l, r),
            Div => builder.ins().sdiv(l, r),
            Mod => builder.ins().srem(l, r),
            Pow => {
                // Should not reach here — MIR lowering converts Pow to PowInt
                builder.ins().imul(l, r)
            }
            BitAnd => builder.ins().band(l, r),
            BitOr => builder.ins().bor(l, r),
            BitXor => builder.ins().bxor(l, r),
            Shl => builder.ins().ishl(l, r),
            Shr => builder.ins().sshr(l, r),
            Lt => {
                let cmp = builder.ins().icmp(IntCC::SignedLessThan, l, r);
                builder.ins().uextend(I64, cmp)
            }
            Gt => {
                let cmp = builder.ins().icmp(IntCC::SignedGreaterThan, l, r);
                builder.ins().uextend(I64, cmp)
            }
            Le => {
                let cmp = builder.ins().icmp(IntCC::SignedLessThanOrEqual, l, r);
                builder.ins().uextend(I64, cmp)
            }
            Ge => {
                let cmp = builder.ins().icmp(IntCC::SignedGreaterThanOrEqual, l, r);
                builder.ins().uextend(I64, cmp)
            }
            Eq | StrictEq => {
                let cmp = builder.ins().icmp(IntCC::Equal, l, r);
                builder.ins().uextend(I64, cmp)
            }
            Ne => {
                let cmp = builder.ins().icmp(IntCC::NotEqual, l, r);
                builder.ins().uextend(I64, cmp)
            }
            And => builder.ins().band(l, r),
            Or => builder.ins().bor(l, r),
        }
    }
}

fn emit_unary(builder: &mut FunctionBuilder, op: UnaryOp, v: Value, _ty: TyKind) -> Value {
    let v_type = builder.func.dfg.value_type(v);
    match op {
        UnaryOp::Neg => {
            if v_type == F64 {
                builder.ins().fneg(v)
            } else {
                let zero = builder.ins().iconst(I64, 0);
                builder.ins().isub(zero, v)
            }
        }
        UnaryOp::Not => {
            // Logical not: !x => x == 0
            let zero = builder.ins().iconst(I64, 0);
            let cmp = builder.ins().icmp(IntCC::Equal, v, zero);
            builder.ins().uextend(I64, cmp)
        }
        UnaryOp::BitNot => builder.ins().bnot(v),
    }
}

pub(crate) fn arc_cleanup_tag(ty: &TyKind) -> Option<i64> {
    match ty {
        TyKind::String => Some(crate::runtime::TAG_STRING),
        TyKind::Object | TyKind::Class(_) => Some(crate::runtime::TAG_OBJECT),
        TyKind::List(_) => Some(crate::runtime::TAG_LIST),
        TyKind::Tuple => Some(crate::runtime::TAG_TUPLE),
        TyKind::Dict => Some(crate::runtime::TAG_DICT),
        TyKind::Vector => Some(crate::runtime::TAG_VECTOR),
        TyKind::Tensor => Some(crate::runtime::TAG_TENSOR),
        TyKind::Closure => Some(crate::runtime::TAG_CLOSURE),
        TyKind::Iterator => Some(crate::runtime::TAG_ITERATOR),
        TyKind::Task => Some(crate::runtime::TAG_TASK),
        TyKind::PyObject => Some(crate::runtime::TAG_PYOBJECT),
        TyKind::Nullable(inner) if inner.is_pointer() => arc_cleanup_tag(inner),
        _ => None,
    }
}

/// Emit ARC release calls for locally-created pointer-type variables before function return.
/// Skips function parameters (first `num_params` locals) — the caller manages those.
fn emit_arc_cleanup(
    builder: &mut FunctionBuilder,
    variables: &[Variable],
    locals: &[MirLocal],
    func_refs: &std::collections::HashMap<String, cranelift_codegen::ir::FuncRef>,
    _num_params: usize,
    skip_local: Option<LocalId>,
    moved_locals: &std::collections::HashSet<LocalId>,
) {
    let Some(release_ref) = func_refs.get("talqor_arc_release") else {
        return;
    };
    for (i, local) in locals.iter().enumerate() {
        // Skip function parameters — caller is responsible for their lifetime
        // Skip the local being returned — caller takes ownership
        if skip_local == Some(i as LocalId) {
            continue;
        }
        // Skip temps whose pointer has been moved into a named local (ADR 0003 §5)
        if moved_locals.contains(&(i as LocalId)) {
            continue;
        }
        if i >= variables.len() {
            break;
        }
        let Some(tag) = arc_cleanup_tag(&local.ty) else {
            continue;
        };
        let tag_val = builder.ins().iconst(I64, tag);
        let ptr_val = builder.use_var(variables[i]);
        builder.ins().call(*release_ref, &[tag_val, ptr_val]);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scalar_cfg_module() -> MirModule {
        MirModule {
            externs: vec![],
            functions: vec![MirFunction {
                name: "__talqor_main".into(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Void,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "condition".into(),
                        ty: TyKind::Bool,
                    },
                    MirLocal {
                        id: 1,
                        name: "left".into(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 2,
                        name: "right".into(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 3,
                        name: "merged".into(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 4,
                        name: "float_condition".into(),
                        ty: TyKind::Bool,
                    },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![MirStmt::Assign(
                            0,
                            MirRValue::BinaryOp(
                                BinaryOp::Lt,
                                MirOperand::ConstInt(1),
                                MirOperand::ConstInt(2),
                                TyKind::Bool,
                            ),
                        )],
                        terminator: Some(MirTerminator::Branch {
                            cond: MirOperand::Local(0),
                            then_block: 1,
                            else_block: 2,
                        }),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![
                            MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(11))),
                            MirStmt::Assign(2, MirRValue::Use(MirOperand::ConstInt(12))),
                        ],
                        terminator: Some(MirTerminator::Goto(3)),
                    },
                    MirBlock {
                        id: 2,
                        stmts: vec![
                            MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(21))),
                            MirStmt::Assign(2, MirRValue::Use(MirOperand::ConstInt(22))),
                        ],
                        terminator: Some(MirTerminator::Goto(3)),
                    },
                    MirBlock {
                        id: 3,
                        stmts: vec![
                            MirStmt::Assign(
                                3,
                                MirRValue::BinaryOp(
                                    BinaryOp::Add,
                                    MirOperand::Local(1),
                                    MirOperand::Local(2),
                                    TyKind::Int64,
                                ),
                            ),
                            MirStmt::Assign(
                                4,
                                MirRValue::BinaryOp(
                                    BinaryOp::Lt,
                                    MirOperand::ConstFloat(1.5),
                                    MirOperand::ConstFloat(2.5),
                                    TyKind::Bool,
                                ),
                            ),
                        ],
                        terminator: Some(MirTerminator::ReturnVoid),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: Default::default(),
            }],
        }
    }

    #[test]
    fn cranelift_executes_shared_lowmir_scalar_cfg() {
        let module = scalar_cfg_module();
        let prepared = crate::mir::low::prepare_module_for_codegen(&module);
        assert_eq!(prepared.lowered_functions, 1, "{:?}", prepared.diagnostics);
        let mut jit = JitCompiler::new().unwrap();
        jit.compile_and_run(&module).unwrap();
    }

    #[cfg(feature = "llvm")]
    #[test]
    fn cranelift_and_llvm_compile_the_same_lowmir_scalar_cfg() {
        let module = scalar_cfg_module();
        let nonce = std::process::id();
        let clif = std::env::temp_dir().join(format!("talqor-lowmir-{nonce}-clif.o"));
        let llvm = std::env::temp_dir().join(format!("talqor-lowmir-{nonce}-llvm.o"));
        AotCompiler::new()
            .unwrap()
            .compile_to_object(&module, &clif)
            .unwrap();
        LlvmCompiler::compile_to_object(&module, &llvm, &crate::LlvmCodegenOptions::default())
            .unwrap();
        assert!(std::fs::metadata(&clif).unwrap().len() > 0);
        assert!(std::fs::metadata(&llvm).unwrap().len() > 0);
        let _ = std::fs::remove_file(clif);
        let _ = std::fs::remove_file(llvm);
    }

    #[test]
    fn backend_runtime_fast_path_recognizes_v14_intrinsics() {
        assert_eq!(
            backend_runtime_fast_path("talqor_intrinsic_list_len_known"),
            Some(BackendRuntimeFastPath::ContainerLenLoad)
        );
        assert_eq!(
            backend_runtime_fast_path("talqor_intrinsic_vector_len_known"),
            Some(BackendRuntimeFastPath::ContainerLenLoad)
        );
        assert_eq!(
            backend_runtime_fast_path("talqor_intrinsic_list_get_data_fused_i64"),
            Some(BackendRuntimeFastPath::GuardedListI64Load)
        );
        assert_eq!(
            backend_runtime_fast_path("talqor_intrinsic_vector_get_unchecked_guarded"),
            Some(BackendRuntimeFastPath::GuardedVectorLoad)
        );
        assert_eq!(
            backend_runtime_fast_path("talqor_intrinsic_vector_load_unchecked"),
            Some(BackendRuntimeFastPath::UncheckedVectorLoad)
        );
        assert_eq!(
            backend_runtime_fast_path("talqor_intrinsic_buffer_i64_push_unchecked"),
            Some(BackendRuntimeFastPath::BufferPushUnchecked(
                TypedBufferElement::I64
            ))
        );
        assert_eq!(
            backend_runtime_fast_path("talqor_intrinsic_buffer_i64_load_unchecked"),
            Some(BackendRuntimeFastPath::BufferLoadUnchecked(
                TypedBufferElement::I64
            ))
        );
        assert_eq!(
            backend_runtime_fast_path("talqor_intrinsic_buffer_f64_load_unchecked"),
            Some(BackendRuntimeFastPath::BufferLoadUnchecked(
                TypedBufferElement::F64
            ))
        );
        assert_eq!(
            backend_runtime_fast_path("talqor_intrinsic_buffer_bool_push_unchecked"),
            Some(BackendRuntimeFastPath::BufferPushUnchecked(
                TypedBufferElement::Bool
            ))
        );
        assert_eq!(
            backend_runtime_fast_path("talqor_intrinsic_string_builder_finish"),
            Some(BackendRuntimeFastPath::Identity)
        );
        assert_eq!(backend_runtime_fast_path("talqor_vec_get"), None);
    }

    fn operator_parity_binop_fn(
        name: &str,
        op: BinaryOp,
        arg_ty: TyKind,
        ret_ty: TyKind,
    ) -> MirFunction {
        MirFunction {
            name: name.into(),
            sig: MirFuncSig {
                params: vec![arg_ty.clone(), arg_ty.clone()],
                return_ty: ret_ty.clone(),
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "a".into(),
                    ty: arg_ty.clone(),
                },
                MirLocal {
                    id: 1,
                    name: "b".into(),
                    ty: arg_ty,
                },
                MirLocal {
                    id: 2,
                    name: "out".into(),
                    ty: ret_ty.clone(),
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![MirStmt::Assign(
                    2,
                    MirRValue::BinaryOp(op, MirOperand::Local(0), MirOperand::Local(1), ret_ty),
                )],
                terminator: Some(MirTerminator::Return(MirOperand::Local(2))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: Default::default(),
        }
    }

    #[test]
    fn runtime_signature_and_arc_cleanup_handle_parameterized_and_nominal_types() {
        let one_arg = [MirOperand::ConstInt(0)];
        let two_args = [MirOperand::ConstInt(0), MirOperand::ConstInt(0)];
        assert!(runtime_signature_is(
            &one_arg,
            &[TyKind::list_of(TyKind::Int64)],
            &TyKind::Int64,
            &[TyKind::untyped_list()],
            &TyKind::Int64,
        ));
        assert!(runtime_signature_is(
            &two_args,
            &[TyKind::list_of(TyKind::Class("Point".into())), TyKind::Int64],
            &TyKind::Int64,
            &[TyKind::untyped_list(), TyKind::Int64],
            &TyKind::Int64,
        ));
        assert_eq!(
            arc_cleanup_tag(&TyKind::Class("Point".into())),
            Some(runtime::TAG_OBJECT)
        );
        assert_eq!(
            arc_cleanup_tag(&TyKind::list_of(TyKind::Float64)),
            Some(runtime::TAG_LIST)
        );
        assert_eq!(
            arc_cleanup_tag(&TyKind::nullable(TyKind::Class("Point".into()))),
            Some(runtime::TAG_OBJECT)
        );
        assert_eq!(arc_cleanup_tag(&TyKind::nullable(TyKind::Int64)), None);
        assert_eq!(arc_cleanup_tag(&TyKind::Any), None);
    }

    #[test]
    fn cranelift_jit_operator_edge_cases_match_llvm_semantics() {
        let module = MirModule {
            externs: vec![],
            functions: vec![
                operator_parity_binop_fn("jit_fmod", BinaryOp::Mod, TyKind::Float64, TyKind::Float64),
                operator_parity_binop_fn("jit_fdiv", BinaryOp::Div, TyKind::Float64, TyKind::Float64),
                operator_parity_binop_fn("jit_fne", BinaryOp::Ne, TyKind::Float64, TyKind::Bool),
                operator_parity_binop_fn("jit_srem", BinaryOp::Mod, TyKind::Int64, TyKind::Int64),
                operator_parity_binop_fn("jit_shl", BinaryOp::Shl, TyKind::Int64, TyKind::Int64),
                operator_parity_binop_fn("jit_shr", BinaryOp::Shr, TyKind::Int64, TyKind::Int64),
                MirFunction {
                    name: "__talqor_main".into(),
                    sig: MirFuncSig {
                        params: vec![],
                        return_ty: TyKind::Void,
                    },
                    locals: vec![],
                    blocks: vec![MirBlock {
                        id: 0,
                        stmts: vec![],
                        terminator: Some(MirTerminator::ReturnVoid),
                    }],
                    is_closure_body: false,
                    is_async_resume: false,
                    moved_locals: Default::default(),
                },
            ],
        };

        let mut jit = JitCompiler::new().unwrap();
        jit.compile_and_run(&module).unwrap();

        let fn_ptr = |name: &str| -> *const u8 {
            let fid = jit.inner.compiled_funcs[name];
            jit.inner.module.get_finalized_function(fid)
        };

        let fmod_fn: extern "C" fn(f64, f64) -> f64 =
            unsafe { std::mem::transmute(fn_ptr("jit_fmod")) };
        let fdiv_fn: extern "C" fn(f64, f64) -> f64 =
            unsafe { std::mem::transmute(fn_ptr("jit_fdiv")) };
        let fne_fn: extern "C" fn(f64, f64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("jit_fne")) };
        let srem_fn: extern "C" fn(i64, i64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("jit_srem")) };
        let shl_fn: extern "C" fn(i64, i64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("jit_shl")) };
        let shr_fn: extern "C" fn(i64, i64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("jit_shr")) };

        // Float `%` matches IEEE/C fmod and LLVM `frem double` bit-for-bit.
        assert_eq!(fmod_fn(1.0, 0.1).to_bits(), (1.0_f64 % 0.1_f64).to_bits());
        assert_ne!(fmod_fn(1.0, 0.1), 0.0);
        assert_eq!(fmod_fn(1e20, 3.0).to_bits(), (1e20_f64 % 3.0_f64).to_bits());
        assert_eq!(fmod_fn(1e20, 3.0), 1.0);
        assert_eq!(
            fmod_fn(5.0, f64::INFINITY).to_bits(),
            (5.0_f64 % f64::INFINITY).to_bits()
        );
        assert_eq!(fmod_fn(-0.0, 1.0).to_bits(), (-0.0_f64).to_bits());
        assert!(fmod_fn(f64::NAN, 1.0).is_nan());
        assert!(fmod_fn(1.0, 0.0).is_nan());

        // Float `!=` with IEEE-754 NaN: (0.0 / 0.0) != (0.0 / 0.0) == true (1).
        let nan = fdiv_fn(0.0, 0.0);
        assert!(nan.is_nan());
        assert_eq!(fne_fn(nan, nan), 1);
        assert_eq!(fne_fn(nan, 1.0), 1);
        assert_eq!(fne_fn(1.0, nan), 1);
        assert_eq!(fne_fn(2.5, 2.5), 0);

        // Checked integer `%`: i64::MIN % -1 == 0 without trapping.
        assert_eq!(srem_fn(i64::MIN, -1), 0);
        assert_eq!(srem_fn(-17, 5), -2);

        // Modulo-64 masked integer shifts.
        assert_eq!(shl_fn(1, 64), 1);
        assert_eq!(shl_fn(1, -1), i64::MIN);
        assert_eq!(shr_fn(i64::MIN, 63), -1);
        assert_eq!(shr_fn(-8, 64), -8);

        #[cfg(feature = "llvm")]
        {
            let ctx = inkwell::context::Context::create();
            let llvm_mod = llvm::lower_module_in_context(&ctx, &module).unwrap();
            let ir = llvm_mod.print_to_string().to_string();
            assert!(ir.contains("declare double @talqor_fmod(double, double)"));
            assert!(ir.contains("frem double"));
            assert!(ir.contains("fcmp une double"));
        }
    }
}
