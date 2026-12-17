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
    AbiParam, Block, BlockArg, FuncRef, GlobalValue, InstBuilder, MemFlags, StackSlot,
    StackSlotData, StackSlotKind, TrapCode, Type, Value,
};
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Variable};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{DataDescription, DataId, FuncId, Linkage, Module};
use cranelift_object::{ObjectBuilder, ObjectModule};

use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::Path;

/// The Cranelift type used for all i64/bool/string-pointer values.
const I64: Type = types::I64;
/// The Cranelift type used for f64 values.
const F64: Type = types::F64;
const TALQOR_CONTAINER_LEN_OFFSET: i32 = 8;
const TALQOR_OBJ_VTABLE_PTR_OFFSET: i32 =
    std::mem::offset_of!(runtime::TalqorObjectHeader, vtable_ptr) as i32;
const TALQOR_LIST_DATA_PTR_OFFSET: i32 = 16;
#[allow(dead_code)]
const TALQOR_LIST_CAP_OFFSET: i32 = 24;
const TALQOR_LIST_FLAGS_OFFSET: i32 = runtime::TALQOR_LIST_FLAGS_OFFSET as i32;
const TALQOR_VECTOR_DATA_PTR_OFFSET: i32 = 16;
const TALQOR_VECTOR_ELEMENT_BYTES: i64 = 8;
const TALQOR_LIST_I64_ELEMENT_BYTES: i64 = 8;

/// Borrowed module-level optimizer metadata handed from `mir::opt` to backends
/// (keeping `CodegenRuntimeConfig` `Copy` and avoiding `MirModule` struct churn).
#[derive(Debug, Clone, Copy, Default)]
pub struct CodegenModuleMetadata<'a> {
    pub call_abis: Option<&'a crate::mir::low::ModuleCallAbiMap>,
    pub sscc_compile_stats: crate::mir::low::SsccCompileStats,
}

// ---------------------------------------------------------------------------
// Generic Cranelift Compiler (shared between JIT and AOT)
// ---------------------------------------------------------------------------

struct CraneliftCompiler<M: Module> {
    module: M,
    /// True for `JitCompiler` (`JITModule`), where in-process unit tests inspect exact
    /// `ARC_RELEASE_CALLS` runtime counters; false for `AotCompiler` (`ObjectModule`).
    is_jit: bool,
    /// Runtime & Layer 1 codegen configuration (ablation toggles + `--runtime-counters-json`).
    codegen_cfg: crate::CodegenRuntimeConfig,
    /// Compile-time SSCC witness elision statistics recorded at `__talqor_main` entry
    /// when `--runtime-counters-json` is active (`!inline_arc_fast_paths`).
    sscc_compile_stats: crate::mir::low::SsccCompileStats,
    /// Maps Talqor function name -> compiled FuncId
    compiled_funcs: HashMap<String, FuncId>,
    /// Maps runtime function name -> FuncId
    runtime_funcs: HashMap<String, FuncId>,
    /// Maps nominal type_id -> static read-only TalqorTypeMeta DataId
    type_meta: HashMap<i64, DataId>,
}

impl<M: Module> CraneliftCompiler<M> {
    fn new_with_config(
        module: M,
        is_jit: bool,
        codegen_cfg: crate::CodegenRuntimeConfig,
    ) -> Self {
        Self {
            module,
            is_jit,
            codegen_cfg,
            sscc_compile_stats: crate::mir::low::SsccCompileStats::ZERO,
            compiled_funcs: HashMap::new(),
            runtime_funcs: HashMap::new(),
            type_meta: HashMap::new(),
        }
    }

    /// Compile all functions in the MIR module.
    fn compile_module_with_metadata(
        &mut self,
        mir: &MirModule,
        metadata: CodegenModuleMetadata<'_>,
    ) -> Result<(), String> {
        self.sscc_compile_stats = metadata.sscc_compile_stats;
        let prepared = crate::mir::low::prepare_module_for_codegen(mir);
        report_low_codegen_selection(&prepared);
        let mir = &prepared.module;
        self.declare_runtime_functions()?;
        self.declare_type_metadata(mir)?;
        self.declare_extern_functions(&mir.externs)?;
        for func in &mir.functions {
            self.declare_user_function(func)?;
        }
        for func in &mir.functions {
            self.define_function(func, mir)?;
        }
        Ok(())
    }

    /// Emit 8-byte-aligned local read-only `TalqorTypeMeta` data symbols for all nominal layouts.
    fn declare_type_metadata(&mut self, mir: &MirModule) -> Result<(), String> {
        for layout in mir.type_layouts.values() {
            if self.type_meta.contains_key(&layout.type_id) {
                continue;
            }
            let words = build_type_meta_words(layout);
            let mut bytes = Vec::with_capacity(words.len() * 8);
            for word in words {
                bytes.extend_from_slice(&word.to_ne_bytes());
            }
            let sym_name = type_meta_symbol_name(layout.type_id);
            let data_id = self
                .module
                .declare_data(&sym_name, Linkage::Local, false, false)
                .map_err(|e| format!("declare type meta {}: {}", sym_name, e))?;
            let mut desc = DataDescription::new();
            desc.set_align(8);
            desc.define(bytes.into_boxed_slice());
            self.module
                .define_data(data_id, &desc)
                .map_err(|e| format!("define type meta {}: {}", sym_name, e))?;
            self.type_meta.insert(layout.type_id, data_id);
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
            ("talqor_obj_alloc_meta", &[I64], Some(I64)),
            ("talqor_struct_box_meta", &[I64, I64], Some(I64)),
            ("talqor_struct_unbox_meta", &[I64, I64, I64], None),
            ("talqor_null_obj_error", &[], None),
            ("talqor_obj_get", &[I64, I64], Some(I64)),
            ("talqor_obj_get_f64", &[I64, I64], Some(F64)),
            ("talqor_obj_get_tag", &[I64, I64], Some(I64)),
            ("talqor_obj_set", &[I64, I64, I64], None),
            ("talqor_obj_set_f64", &[I64, I64, F64], None),
            ("talqor_obj_set_tag", &[I64, I64, I64], None),
            ("talqor_obj_clone", &[I64], Some(I64)),
            // --- Milestone 2A fixed-layout object & stack-struct intrinsic fallbacks ---
            ("talqor_intrinsic_obj_alloc_fixed", &[I64, I64], Some(I64)),
            (
                "talqor_intrinsic_struct_stack_alloc",
                &[I64, I64, I64],
                Some(I64),
            ),
            ("talqor_intrinsic_mem_load_i64", &[I64, I64, I64], Some(I64)),
            ("talqor_intrinsic_mem_load_f64", &[I64, I64, I64], Some(F64)),
            (
                "talqor_intrinsic_mem_store_i64",
                &[I64, I64, I64, I64],
                None,
            ),
            (
                "talqor_intrinsic_mem_store_f64",
                &[I64, I64, F64, I64],
                None,
            ),
            (
                "talqor_intrinsic_obj_load_ptr",
                &[I64, I64, I64, I64],
                Some(I64),
            ),
            (
                "talqor_intrinsic_obj_store_ptr",
                &[I64, I64, I64, I64, I64, I64],
                None,
            ),
            ("talqor_intrinsic_struct_box", &[I64, I64], Some(I64)),
            ("talqor_intrinsic_struct_unbox", &[I64, I64, I64], None),
            ("talqor_intrinsic_ptr_offset", &[I64, I64], Some(I64)),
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
            // --- Milestone 2B unboxed typed list runtime & intrinsic fallbacks ---
            ("talqor_typed_list_with_capacity", &[I64, I64], Some(I64)),
            ("talqor_typed_list_fill_i64", &[I64, I64, I64], Some(I64)),
            ("talqor_typed_list_fill_f64", &[F64, I64], Some(I64)),
            ("talqor_list_fill_dynamic", &[I64, I64, I64], Some(I64)),
            ("talqor_typed_list_push_i64", &[I64, I64], None),
            ("talqor_typed_list_push_f64", &[I64, F64], None),
            ("talqor_typed_list_push_ptr", &[I64, I64, I64, I64], None),
            ("talqor_list_clone_to_dynamic", &[I64], Some(I64)),
            ("talqor_list_clone_to_typed", &[I64, I64], Some(I64)),
            ("talqor_list_cast_from_tagged", &[I64, I64, I64], Some(I64)),
            ("talqor_infer_erased_any_tag", &[I64], Some(I64)),
            ("talqor_negative_repeat_error", &[], None),
            (
                "talqor_intrinsic_typed_list_load_i64",
                &[I64, I64, I64],
                Some(I64),
            ),
            (
                "talqor_intrinsic_typed_list_load_f64",
                &[I64, I64, I64],
                Some(F64),
            ),
            (
                "talqor_intrinsic_typed_list_load_ptr",
                &[I64, I64, I64, I64],
                Some(I64),
            ),
            (
                "talqor_intrinsic_typed_list_store_i64",
                &[I64, I64, I64, I64],
                None,
            ),
            (
                "talqor_intrinsic_typed_list_store_f64",
                &[I64, I64, F64, I64],
                None,
            ),
            (
                "talqor_intrinsic_typed_list_store_ptr",
                &[I64, I64, I64, I64, I64, I64],
                None,
            ),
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
            // --- Milestone 2C module constants & string byte/char operations (ADR 0013 §4.1–§4.3) ---
            ("talqor_module_const_set", &[I64, I64, I64], None),
            ("talqor_module_const_get", &[I64], Some(I64)),
            ("talqor_module_const_get_tag", &[I64], Some(I64)),
            ("talqor_str_byte_len", &[I64], Some(I64)),
            ("talqor_str_byte_at", &[I64, I64], Some(I64)),
            ("talqor_str_byte_slice", &[I64, I64, I64], Some(I64)),
            ("talqor_str_byte_slice_checked", &[I64, I64, I64], Some(I64)),
            ("talqor_str_char_at", &[I64, I64], Some(I64)),
            ("talqor_set_any_arg_tag", &[I64, I64], None),
            ("talqor_take_any_arg_tag", &[I64], Some(I64)),
            ("talqor_set_any_ret_tag", &[I64], None),
            ("talqor_take_any_ret_tag", &[], Some(I64)),
            // --- Milestone 2D weak references & trial-deletion cycle collector (ADR 0013 §5.1–§5.2) ---
            ("talqor_weak_downgrade", &[I64], Some(I64)),
            ("talqor_weak_load", &[I64], Some(I64)),
            ("talqor_obj_load_weak", &[I64, I64, I64], Some(I64)),
            ("talqor_obj_store_weak", &[I64, I64, I64, I64], None),
            ("talqor_gc_collect", &[], Some(I64)),
            // --- Milestone 3A runtime configuration, counters & SSCC hooks (ADR 0014) ---
            ("talqor_rt_configure", &[I64, I64, I64], None),
            ("talqor_rt_apply_env_overrides", &[], None),
            ("talqor_runtime_counters_enable", &[I64], None),
            ("talqor_runtime_counters_reset", &[], None),
            ("talqor_runtime_counters_print_json", &[], None),
            ("talqor_sscc_record_witness", &[I64, I64], None),
            (
                "talqor_rt_record_sscc_compile_stats",
                &[I64, I64, I64, I64, I64],
                None,
            ),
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
            ("talqor_time_now_ns", &[], Some(I64)),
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

    fn define_function(&mut self, func: &MirFunction, mir: &MirModule) -> Result<(), String> {
        let func_id = *self
            .compiled_funcs
            .get(&func.name)
            .ok_or_else(|| format!("undeclared function: {}", func.name))?;

        let stack_analysis = StackStructAnalysis::analyze(func, mir);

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

        // Allocate stack slots for stack-inline value structs (8-byte aligned)
        let mut stack_slots: HashMap<u32, (StackSlot, u32)> = HashMap::new();
        for desc in &stack_analysis.slots {
            let aligned_bytes = desc.aligned_bytes();
            let ss = builder.create_sized_stack_slot(StackSlotData::new(
                StackSlotKind::ExplicitSlot,
                aligned_bytes,
                3,
            ));
            stack_slots.insert(desc.slot_id, (ss, aligned_bytes));
        }

        // Dedicated prologue block so stack-slot zero-init runs ONCE outside any CFG loops
        let prologue = builder.create_block();

        // Create all Cranelift blocks for MIR blocks
        let mut cl_blocks: Vec<Block> = Vec::new();
        for _ in &func.blocks {
            cl_blocks.push(builder.create_block());
        }

        // Prologue block: append params, bind locals, and zero-init stack struct slots once
        builder.append_block_params_for_function_params(prologue);
        builder.switch_to_block(prologue);

        // Bind function params to variables
        let params_vals: Vec<Value> = builder.block_params(prologue).to_vec();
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

        // Zero-store every 8-byte word of each stack struct slot ONCE in prologue
        if !stack_analysis.slots.is_empty() {
            let zero_i64 = builder.ins().iconst(I64, 0);
            for desc in &stack_analysis.slots {
                let (ss, _) = stack_slots[&desc.slot_id];
                for word_idx in 0..desc.num_words() {
                    builder
                        .ins()
                        .stack_store(zero_i64, ss, (word_idx * 8) as i32);
                }
            }
        }

        // Import function references (both user and runtime) before prologue exits
        // so `__talqor_main` can emit compile-time SSCC stats right after counters are enabled.
        let mut func_refs: HashMap<String, FuncRef> = HashMap::new();
        for (name, &fid) in &self.compiled_funcs {
            let func_ref = self.module.declare_func_in_func(fid, builder.func);
            func_refs.insert(name.clone(), func_ref);
        }
        for (name, &fid) in &self.runtime_funcs {
            let func_ref = self.module.declare_func_in_func(fid, builder.func);
            func_refs.insert(name.clone(), func_ref);
        }

        if func.name == "__talqor_main"
            && !self.codegen_cfg.inline_arc_fast_paths
            && self.sscc_compile_stats.total() > 0
        {
            if let Some(&stats_ref) = func_refs.get("talqor_rt_record_sscc_compile_stats") {
                let s = self.sscc_compile_stats;
                let clamp = |v: u64| v.min(i64::MAX as u64) as i64;
                let args = [
                    builder.ins().iconst(I64, clamp(s.emitted)),
                    builder.ins().iconst(I64, clamp(s.eliminated_diffscc)),
                    builder.ins().iconst(I64, clamp(s.eliminated_fresh)),
                    builder.ins().iconst(I64, clamp(s.eliminated_unique)),
                    builder.ins().iconst(I64, clamp(s.eliminated_leaf)),
                ];
                builder.ins().call(stats_ref, &args);
            }
        }

        if !cl_blocks.is_empty() {
            builder.ins().jump(cl_blocks[0], &[]);
        } else {
            builder.ins().return_(&[]);
        }

        // Import static read-only TalqorTypeMeta data references
        let mut type_meta_gvs: HashMap<i64, GlobalValue> = HashMap::new();
        for (&type_id, &data_id) in &self.type_meta {
            let gv = self.module.declare_data_in_func(data_id, builder.func);
            type_meta_gvs.insert(type_id, gv);
        }

        // Compile each block
        for (mir_block_idx, mir_block) in func.blocks.iter().enumerate() {
            let cl_block = cl_blocks[mir_block_idx];
            builder.switch_to_block(cl_block);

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
                            &type_meta_gvs,
                            &stack_analysis,
                            &stack_slots,
                            &func.locals,
                            &self.module,
                            self.is_jit,
                            self.codegen_cfg,
                        );
                        let slot_ty = ty_to_cl(&func.locals[*dst as usize].ty);
                        let coerced = coerce_cl(&mut builder, val, slot_ty);
                        builder.def_var(variables[*dst as usize], coerced);
                    }
                }
                stmt_idx += 1;
            }

            // Emit terminator
            if let Some(ref term) = mir_block.terminator {
                match term {
                    MirTerminator::Return(op) => {
                        let val = if func.sig.return_ty == TyKind::Void {
                            load_operand(&mut builder, op, &variables, &func.locals)
                        } else {
                            load_operand_as(
                                &mut builder,
                                op,
                                &variables,
                                &func.locals,
                                ty_to_cl(&func.sig.return_ty),
                            )
                        };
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
                                mir,
                                &stack_analysis,
                                &stack_slots,
                                self.is_jit,
                                self.codegen_cfg,
                            );
                        }
                        if func.sig.return_ty == TyKind::Void {
                            builder.ins().return_(&[]);
                        } else {
                            builder.ins().return_(&[val]);
                        }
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
                                mir,
                                &stack_analysis,
                                &stack_slots,
                                self.is_jit,
                                self.codegen_cfg,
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
        Self::new_with_config(crate::CodegenRuntimeConfig::default())
    }

    pub fn new_with_config(codegen_cfg: crate::CodegenRuntimeConfig) -> Result<Self, String> {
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
            inner: CraneliftCompiler::new_with_config(module, true, codegen_cfg),
        })
    }

    pub fn compile_and_run(&mut self, mir: &MirModule) -> Result<(), String> {
        self.compile_and_run_with_metadata(mir, CodegenModuleMetadata::default())
    }

    pub fn compile_and_run_with_metadata(
        &mut self,
        mir: &MirModule,
        metadata: CodegenModuleMetadata<'_>,
    ) -> Result<(), String> {
        self.inner.compile_module_with_metadata(mir, metadata)?;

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
    jit_builder.symbol(
        "talqor_obj_alloc_meta",
        runtime::talqor_obj_alloc_meta as *const u8,
    );
    jit_builder.symbol(
        "talqor_struct_box_meta",
        runtime::talqor_struct_box_meta as *const u8,
    );
    jit_builder.symbol(
        "talqor_struct_unbox_meta",
        runtime::talqor_struct_unbox_meta as *const u8,
    );
    jit_builder.symbol(
        "talqor_null_obj_error",
        runtime::talqor_null_obj_error as *const u8,
    );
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

    // Milestone 2A fixed-layout object & stack-struct intrinsic fallbacks
    jit_builder.symbol(
        "talqor_intrinsic_obj_alloc_fixed",
        runtime::talqor_intrinsic_obj_alloc_fixed as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_struct_stack_alloc",
        runtime::talqor_intrinsic_struct_stack_alloc as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_mem_load_i64",
        runtime::talqor_intrinsic_mem_load_i64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_mem_load_f64",
        runtime::talqor_intrinsic_mem_load_f64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_mem_store_i64",
        runtime::talqor_intrinsic_mem_store_i64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_mem_store_f64",
        runtime::talqor_intrinsic_mem_store_f64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_obj_load_ptr",
        runtime::talqor_intrinsic_obj_load_ptr as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_obj_store_ptr",
        runtime::talqor_intrinsic_obj_store_ptr as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_struct_box",
        runtime::talqor_intrinsic_struct_box as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_struct_unbox",
        runtime::talqor_intrinsic_struct_unbox as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_ptr_offset",
        runtime::talqor_intrinsic_ptr_offset as *const u8,
    );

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

    // Milestone 2B unboxed typed list runtime & intrinsic fallbacks
    jit_builder.symbol(
        "talqor_typed_list_with_capacity",
        runtime::talqor_typed_list_with_capacity as *const u8,
    );
    jit_builder.symbol(
        "talqor_typed_list_fill_i64",
        runtime::talqor_typed_list_fill_i64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_typed_list_fill_f64",
        runtime::talqor_typed_list_fill_f64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_list_fill_dynamic",
        runtime::talqor_list_fill_dynamic as *const u8,
    );
    jit_builder.symbol(
        "talqor_typed_list_push_i64",
        runtime::talqor_typed_list_push_i64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_typed_list_push_f64",
        runtime::talqor_typed_list_push_f64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_typed_list_push_ptr",
        runtime::talqor_typed_list_push_ptr as *const u8,
    );
    jit_builder.symbol(
        "talqor_infer_erased_any_tag",
        runtime::talqor_infer_erased_any_tag as *const u8,
    );
    jit_builder.symbol(
        "talqor_negative_repeat_error",
        runtime::talqor_negative_repeat_error as *const u8,
    );
    jit_builder.symbol(
        "talqor_list_clone_to_dynamic",
        runtime::talqor_list_clone_to_dynamic as *const u8,
    );
    jit_builder.symbol(
        "talqor_list_clone_to_typed",
        runtime::talqor_list_clone_to_typed as *const u8,
    );
    jit_builder.symbol(
        "talqor_list_cast_from_tagged",
        runtime::talqor_list_cast_from_tagged as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_typed_list_load_i64",
        runtime::talqor_intrinsic_typed_list_load_i64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_typed_list_load_f64",
        runtime::talqor_intrinsic_typed_list_load_f64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_typed_list_load_ptr",
        runtime::talqor_intrinsic_typed_list_load_ptr as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_typed_list_store_i64",
        runtime::talqor_intrinsic_typed_list_store_i64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_typed_list_store_f64",
        runtime::talqor_intrinsic_typed_list_store_f64 as *const u8,
    );
    jit_builder.symbol(
        "talqor_intrinsic_typed_list_store_ptr",
        runtime::talqor_intrinsic_typed_list_store_ptr as *const u8,
    );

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

    // Milestone 2C module constants & string byte/char operations (ADR 0013 §4.1–§4.3)
    jit_builder.symbol(
        "talqor_module_const_set",
        runtime::talqor_module_const_set as *const u8,
    );
    jit_builder.symbol(
        "talqor_module_const_get",
        runtime::talqor_module_const_get as *const u8,
    );
    jit_builder.symbol(
        "talqor_module_const_get_tag",
        runtime::talqor_module_const_get_tag as *const u8,
    );
    jit_builder.symbol(
        "talqor_str_byte_len",
        runtime::talqor_str_byte_len as *const u8,
    );
    jit_builder.symbol(
        "talqor_str_byte_at",
        runtime::talqor_str_byte_at as *const u8,
    );
    jit_builder.symbol(
        "talqor_str_byte_slice",
        runtime::talqor_str_byte_slice as *const u8,
    );
    jit_builder.symbol(
        "talqor_str_byte_slice_checked",
        runtime::talqor_str_byte_slice_checked as *const u8,
    );
    jit_builder.symbol(
        "talqor_str_char_at",
        runtime::talqor_str_char_at as *const u8,
    );
    jit_builder.symbol(
        "talqor_set_any_arg_tag",
        runtime::talqor_set_any_arg_tag as *const u8,
    );
    jit_builder.symbol(
        "talqor_take_any_arg_tag",
        runtime::talqor_take_any_arg_tag as *const u8,
    );
    jit_builder.symbol(
        "talqor_set_any_ret_tag",
        runtime::talqor_set_any_ret_tag as *const u8,
    );
    jit_builder.symbol(
        "talqor_take_any_ret_tag",
        runtime::talqor_take_any_ret_tag as *const u8,
    );

    // Milestone 2D weak references & trial-deletion cycle collector (ADR 0013 §5.1–§5.2)
    jit_builder.symbol(
        "talqor_weak_downgrade",
        runtime::talqor_weak_downgrade as *const u8,
    );
    jit_builder.symbol(
        "talqor_weak_load",
        runtime::talqor_weak_load as *const u8,
    );
    jit_builder.symbol(
        "talqor_obj_load_weak",
        runtime::talqor_obj_load_weak as *const u8,
    );
    jit_builder.symbol(
        "talqor_obj_store_weak",
        runtime::talqor_obj_store_weak as *const u8,
    );
    jit_builder.symbol(
        "talqor_gc_collect",
        runtime::talqor_gc_collect as *const u8,
    );

    // Milestone 3A runtime configuration, counters & SSCC hooks (ADR 0014)
    jit_builder.symbol(
        "talqor_rt_configure",
        runtime::talqor_rt_configure as *const u8,
    );
    jit_builder.symbol(
        "talqor_rt_apply_env_overrides",
        runtime::talqor_rt_apply_env_overrides as *const u8,
    );
    jit_builder.symbol(
        "talqor_runtime_counters_enable",
        runtime::talqor_runtime_counters_enable as *const u8,
    );
    jit_builder.symbol(
        "talqor_runtime_counters_reset",
        runtime::talqor_runtime_counters_reset as *const u8,
    );
    jit_builder.symbol(
        "talqor_runtime_counters_print_json",
        runtime::talqor_runtime_counters_print_json as *const u8,
    );
    jit_builder.symbol(
        "talqor_sscc_record_witness",
        runtime::talqor_sscc_record_witness as *const u8,
    );
    jit_builder.symbol(
        "talqor_rt_record_sscc_compile_stats",
        runtime::talqor_rt_record_sscc_compile_stats as *const u8,
    );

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
        "talqor_time_now_ns",
        runtime::talqor_time_now_ns as *const u8,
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
        Self::new_with_config(crate::CodegenRuntimeConfig::default())
    }

    pub fn new_with_config(codegen_cfg: crate::CodegenRuntimeConfig) -> Result<Self, String> {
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
            inner: CraneliftCompiler::new_with_config(module, false, codegen_cfg),
        })
    }

    pub fn compile_to_object(self, mir: &MirModule, output_path: &Path) -> Result<(), String> {
        self.compile_to_object_with_metadata(mir, output_path, CodegenModuleMetadata::default())
    }

    pub fn compile_to_object_with_metadata(
        mut self,
        mir: &MirModule,
        output_path: &Path,
        metadata: CodegenModuleMetadata<'_>,
    ) -> Result<(), String> {
        // Compile all MIR functions
        self.inner.compile_module_with_metadata(mir, metadata)?;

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

/// Reinterpret-cast a Cranelift value between 64-bit `I64` and `F64` representations when needed.
fn coerce_cl(builder: &mut FunctionBuilder, val: Value, expected: Type) -> Value {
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
    coerce_cl(builder, val, expected)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum BackendRuntimeFastPath {
    ContainerLenLoad,
    GuardedListI64Load,
    BufferPushUnchecked(TypedBufferElement),
    BufferLoadUnchecked(TypedBufferElement),
    BufferI64Clear,
    GuardedVectorLoad,
    UncheckedVectorLoad,
    Identity,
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
    ArcRetain,
    ArcRelease,
    MathSqrt,
    MathAbsF64,
    MathAbsI64,
    MathFloor,
    MathCeil,
    MathMinI64,
    MathMaxI64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum TypedBufferElement {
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

pub(super) fn type_meta_symbol_name(type_id: i64) -> String {
    format!("__talqor_type_meta_{}", type_id as u64)
}

pub(super) fn build_type_meta_words(layout: &MirTypeLayout) -> Vec<i64> {
    let mut flags = layout.flags & runtime::META_MAY_CYCLE;
    if layout.is_structure {
        flags |= runtime::META_IS_STRUCTURE;
    }
    let has_arc_or_dynamic = layout.has_arc_or_dynamic_slots();
    if !has_arc_or_dynamic {
        flags |= runtime::META_NO_ARC_SLOTS;
    }
    let mut words = Vec::with_capacity(4 + layout.slot_tags.len());
    words.push(layout.type_id);
    words.push(layout.slot_tags.len() as i64);
    words.push(flags);
    words.push(0i64);
    words.extend_from_slice(&layout.slot_tags);
    words
}

pub(super) fn is_i64_word_ty(ty: &TyKind) -> bool {
    !matches!(ty, TyKind::Float64 | TyKind::Void)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct StackStructSlotDesc {
    pub slot_id: u32,
    pub type_id: i64,
    pub byte_size: u32,
}

impl StackStructSlotDesc {
    pub const fn aligned_bytes(self) -> u32 {
        let min_bytes = if self.byte_size < 8 {
            8
        } else {
            self.byte_size
        };
        (min_bytes + 7) & !7
    }

    pub const fn num_words(self) -> u32 {
        self.aligned_bytes() / 8
    }
}

#[derive(Debug, Clone)]
pub(super) struct StackStructAnalysis {
    pub slots: Vec<StackStructSlotDesc>,
    pub stack_addr_locals: HashSet<LocalId>,
    pub direct_slot_of_local: Vec<Option<u32>>,
    #[cfg_attr(not(feature = "llvm"), allow(dead_code))]
    pub escaped_i64_slots: HashSet<u32>,
}

impl StackStructAnalysis {
    pub fn analyze(func: &MirFunction, mir: &MirModule) -> Self {
        let mut slot_map: BTreeMap<u32, StackStructSlotDesc> = BTreeMap::new();
        let mut stack_addr_locals: HashSet<LocalId> = HashSet::new();

        for local in &func.locals {
            if matches!(
                &local.ty,
                TyKind::Class(name) if mir.type_layouts.get(name).is_some_and(|l| l.is_structure)
            ) {
                stack_addr_locals.insert(local.id);
            }
        }

        for block in &func.blocks {
            for stmt in &block.stmts {
                let MirStmt::Assign(dst, MirRValue::RuntimeCall { func: callee, args, .. }) = stmt
                else {
                    continue;
                };
                if callee == MirRuntimeIntrinsic::StructStackAlloc.runtime_name() {
                    if let [MirOperand::ConstInt(slot_id), MirOperand::ConstInt(type_id), MirOperand::ConstInt(byte_size)] =
                        args.as_slice()
                    {
                        if *slot_id >= 0 && *byte_size >= 0 {
                            let sid = *slot_id as u32;
                            let bsz = *byte_size as u32;
                            slot_map
                                .entry(sid)
                                .and_modify(|d| d.byte_size = d.byte_size.max(bsz))
                                .or_insert(StackStructSlotDesc {
                                    slot_id: sid,
                                    type_id: *type_id,
                                    byte_size: bsz,
                                });
                            stack_addr_locals.insert(*dst);
                        }
                    }
                }
            }
        }

        // Transitively propagate stack_addr_locals across Use(Local(src)).
        let mut changed = true;
        while changed {
            changed = false;
            for block in &func.blocks {
                for stmt in &block.stmts {
                    if let MirStmt::Assign(dst, MirRValue::Use(MirOperand::Local(src))) = stmt {
                        if stack_addr_locals.contains(src) && stack_addr_locals.insert(*dst) {
                            changed = true;
                        }
                    }
                }
            }
        }

        let num_locals = func
            .locals
            .iter()
            .map(|l| l.id as usize + 1)
            .max()
            .unwrap_or(0)
            .max(func.locals.len());

        // Forward reachability + definite assignment check so any local that may
        // be observed in its prologue zero-init state is not treated as a direct slot.
        let mut reachable = vec![false; func.blocks.len()];
        if !func.blocks.is_empty() {
            reachable[0] = true;
            let mut r_changed = true;
            while r_changed {
                r_changed = false;
                for (b_idx, block) in func.blocks.iter().enumerate() {
                    if !reachable[b_idx] {
                        continue;
                    }
                    if let Some(term) = &block.terminator {
                        match term {
                            MirTerminator::Goto(t) => {
                                if let Some(slot) = reachable.get_mut(*t as usize) {
                                    if !*slot {
                                        *slot = true;
                                        r_changed = true;
                                    }
                                }
                            }
                            MirTerminator::Branch {
                                then_block,
                                else_block,
                                ..
                            } => {
                                for &t in &[then_block, else_block] {
                                    if let Some(slot) = reachable.get_mut(*t as usize) {
                                        if !*slot {
                                            *slot = true;
                                            r_changed = true;
                                        }
                                    }
                                }
                            }
                            MirTerminator::Return(_) | MirTerminator::ReturnVoid => {}
                        }
                    }
                }
            }
        }

        let mut may_read_uninit = vec![false; num_locals];
        if !func.blocks.is_empty() && num_locals > 0 {
            let mut preds: Vec<Vec<usize>> = vec![Vec::new(); func.blocks.len()];
            for (b_idx, block) in func.blocks.iter().enumerate() {
                if !reachable[b_idx] {
                    continue;
                }
                if let Some(term) = &block.terminator {
                    match term {
                        MirTerminator::Goto(t) => {
                            if (*t as usize) < preds.len() {
                                preds[*t as usize].push(b_idx);
                            }
                        }
                        MirTerminator::Branch {
                            then_block,
                            else_block,
                            ..
                        } => {
                            if (*then_block as usize) < preds.len() {
                                preds[*then_block as usize].push(b_idx);
                            }
                            if (*else_block as usize) < preds.len() {
                                preds[*else_block as usize].push(b_idx);
                            }
                        }
                        MirTerminator::Return(_) | MirTerminator::ReturnVoid => {}
                    }
                }
            }

            let mut def_in: Vec<Vec<bool>> = vec![vec![true; num_locals]; func.blocks.len()];
            let mut def_out: Vec<Vec<bool>> = vec![vec![true; num_locals]; func.blocks.len()];
            def_in[0] = (0..num_locals)
                .map(|i| i < func.sig.params.len())
                .collect();

            let mut d_changed = true;
            while d_changed {
                d_changed = false;
                for (b_idx, block) in func.blocks.iter().enumerate() {
                    if !reachable[b_idx] {
                        continue;
                    }
                    if b_idx > 0 {
                        let mut next_in = vec![true; num_locals];
                        if preds[b_idx].is_empty() {
                            next_in.fill(false);
                        } else {
                            for &p in &preds[b_idx] {
                                for i in 0..num_locals {
                                    next_in[i] &= def_out[p][i];
                                }
                            }
                        }
                        if next_in != def_in[b_idx] {
                            def_in[b_idx] = next_in;
                            d_changed = true;
                        }
                    }
                    let mut cur = def_in[b_idx].clone();
                    for stmt in &block.stmts {
                        let MirStmt::Assign(dst, _) = stmt;
                        if (*dst as usize) < num_locals {
                            cur[*dst as usize] = true;
                        }
                    }
                    if cur != def_out[b_idx] {
                        def_out[b_idx] = cur;
                        d_changed = true;
                    }
                }
            }

            for (b_idx, block) in func.blocks.iter().enumerate() {
                if !reachable[b_idx] {
                    continue;
                }
                let mut cur = def_in[b_idx].clone();
                for stmt in &block.stmts {
                    let MirStmt::Assign(dst, rvalue) = stmt;
                    for_each_rvalue_operand(rvalue, |op| {
                        if let MirOperand::Local(id) = op {
                            let idx = *id as usize;
                            if idx < num_locals && !cur[idx] {
                                may_read_uninit[idx] = true;
                            }
                        }
                    });
                    if (*dst as usize) < num_locals {
                        cur[*dst as usize] = true;
                    }
                }
                if let Some(term) = &block.terminator {
                    match term {
                        MirTerminator::Return(op)
                        | MirTerminator::Branch { cond: op, .. } => {
                            if let MirOperand::Local(id) = op {
                                let idx = *id as usize;
                                if idx < num_locals && !cur[idx] {
                                    may_read_uninit[idx] = true;
                                }
                            }
                        }
                        MirTerminator::ReturnVoid | MirTerminator::Goto(_) => {}
                    }
                }
            }
        }

        #[derive(Clone, Copy, PartialEq, Eq)]
        enum SlotFact {
            Undef,
            Slot(u32),
            Unknown,
        }

        fn meet_slot_fact(a: SlotFact, b: SlotFact) -> SlotFact {
            match (a, b) {
                (SlotFact::Undef, x) | (x, SlotFact::Undef) => x,
                (SlotFact::Slot(s1), SlotFact::Slot(s2)) if s1 == s2 => SlotFact::Slot(s1),
                _ => SlotFact::Unknown,
            }
        }

        let mut facts = vec![SlotFact::Undef; num_locals];
        for i in 0..num_locals {
            if i < func.sig.params.len() || may_read_uninit[i] {
                facts[i] = SlotFact::Unknown;
            }
        }

        let mut f_changed = true;
        while f_changed {
            f_changed = false;
            for block in &func.blocks {
                for stmt in &block.stmts {
                    let MirStmt::Assign(dst, rvalue) = stmt;
                    let dst_idx = *dst as usize;
                    if dst_idx >= num_locals {
                        continue;
                    }
                    let rhs_fact = match rvalue {
                        MirRValue::RuntimeCall {
                            func: callee, args, ..
                        } if callee == MirRuntimeIntrinsic::StructStackAlloc.runtime_name() => {
                            if let [MirOperand::ConstInt(slot_id), MirOperand::ConstInt(_), MirOperand::ConstInt(byte_size)] =
                                args.as_slice()
                            {
                                if *slot_id >= 0 && *byte_size >= 0 {
                                    SlotFact::Slot(*slot_id as u32)
                                } else {
                                    SlotFact::Unknown
                                }
                            } else {
                                SlotFact::Unknown
                            }
                        }
                        MirRValue::Use(MirOperand::Local(src)) => {
                            facts.get(*src as usize).copied().unwrap_or(SlotFact::Unknown)
                        }
                        _ => SlotFact::Unknown,
                    };
                    let merged = meet_slot_fact(facts[dst_idx], rhs_fact);
                    if merged != facts[dst_idx] {
                        facts[dst_idx] = merged;
                        f_changed = true;
                    }
                }
            }
        }

        let direct_slot_of_local: Vec<Option<u32>> = facts
            .into_iter()
            .map(|f| match f {
                SlotFact::Slot(s) => Some(s),
                SlotFact::Undef | SlotFact::Unknown => None,
            })
            .collect();

        let mut escaped_i64_slots: HashSet<u32> = HashSet::new();
        let mark_operand_escape =
            |op: &MirOperand, escaped: &mut HashSet<u32>| {
                if let MirOperand::Local(id) = op {
                    if let Some(slot_id) =
                        direct_slot_of_local.get(*id as usize).copied().flatten()
                    {
                        escaped.insert(slot_id);
                    }
                }
            };

        for block in &func.blocks {
            for stmt in &block.stmts {
                let MirStmt::Assign(dst, rvalue) = stmt;
                match rvalue {
                    MirRValue::Use(MirOperand::Local(src)) => {
                        if let Some(src_slot) =
                            direct_slot_of_local.get(*src as usize).copied().flatten()
                        {
                            let dst_slot =
                                direct_slot_of_local.get(*dst as usize).copied().flatten();
                            if dst_slot != Some(src_slot) {
                                escaped_i64_slots.insert(src_slot);
                            }
                        }
                    }
                    MirRValue::RuntimeCall {
                        func: callee,
                        args,
                        arg_types,
                        ret_ty,
                    } => {
                        if callee == MirRuntimeIntrinsic::StructStackAlloc.runtime_name() {
                            if let [MirOperand::ConstInt(slot_id), MirOperand::ConstInt(_), MirOperand::ConstInt(byte_size)] =
                                args.as_slice()
                            {
                                if *slot_id >= 0 && *byte_size >= 0 {
                                    let sid = *slot_id as u32;
                                    let dst_slot =
                                        direct_slot_of_local.get(*dst as usize).copied().flatten();
                                    if dst_slot != Some(sid) {
                                        escaped_i64_slots.insert(sid);
                                    }
                                }
                            }
                            for arg in args {
                                mark_operand_escape(arg, &mut escaped_i64_slots);
                            }
                        } else if is_inline_direct_slot_base_access(callee, args, arg_types, ret_ty)
                        {
                            for arg in &args[1..] {
                                mark_operand_escape(arg, &mut escaped_i64_slots);
                            }
                        } else {
                            for arg in args {
                                mark_operand_escape(arg, &mut escaped_i64_slots);
                            }
                        }
                    }
                    other => {
                        for_each_rvalue_operand(other, &mut |op: &MirOperand| {
                            mark_operand_escape(op, &mut escaped_i64_slots);
                        });
                    }
                }
            }
            if let Some(term) = &block.terminator {
                match term {
                    MirTerminator::Return(op) | MirTerminator::Branch { cond: op, .. } => {
                        mark_operand_escape(op, &mut escaped_i64_slots);
                    }
                    MirTerminator::ReturnVoid | MirTerminator::Goto(_) => {}
                }
            }
        }

        Self {
            slots: slot_map.into_values().collect(),
            stack_addr_locals,
            direct_slot_of_local,
            escaped_i64_slots,
        }
    }

    pub fn direct_slot_of(&self, local: LocalId) -> Option<u32> {
        self.direct_slot_of_local
            .get(local as usize)
            .copied()
            .flatten()
    }

    #[cfg(feature = "llvm")]
    pub fn is_unescaped_direct_slot_local(&self, local: LocalId) -> bool {
        self.direct_slot_of(local)
            .is_some_and(|slot_id| !self.escaped_i64_slots.contains(&slot_id))
    }
}

fn for_each_rvalue_operand(rvalue: &MirRValue, mut f: impl FnMut(&MirOperand)) {
    match rvalue {
        MirRValue::Use(op)
        | MirRValue::UnaryOp(_, op, _)
        | MirRValue::PrintInt(op)
        | MirRValue::PrintFloat(op)
        | MirRValue::PrintBool(op)
        | MirRValue::PrintStr(op)
        | MirRValue::StrFromInt(op)
        | MirRValue::StrFromFloat(op)
        | MirRValue::StringBuilderAppendLiteral { builder: op, .. } => f(op),
        MirRValue::BinaryOp(_, l, r, _)
        | MirRValue::StrConcat(l, r)
        | MirRValue::PowInt(l, r)
        | MirRValue::PowFloat(l, r) => {
            f(l);
            f(r);
        }
        MirRValue::Call { args, .. } | MirRValue::RuntimeCall { args, .. } => {
            for arg in args {
                f(arg);
            }
        }
        MirRValue::ClosureCall { closure, args, .. } => {
            f(closure);
            for arg in args {
                f(arg);
            }
        }
        MirRValue::FuncAddr(_) | MirRValue::StringLit(_) | MirRValue::ImmortalStringLit(_) => {}
    }
}

pub(super) fn is_inline_direct_slot_base_access(
    func: &str,
    args: &[MirOperand],
    arg_types: &[TyKind],
    ret_ty: &TyKind,
) -> bool {
    match backend_runtime_fast_path(func) {
        Some(BackendRuntimeFastPath::MemLoadI64) => {
            matches!(
                args,
                [_, MirOperand::ConstInt(_), MirOperand::ConstInt(_)]
            ) && arg_types.len() == 3
                && arg_types.iter().all(is_i64_word_ty)
                && is_i64_word_ty(ret_ty)
        }
        Some(BackendRuntimeFastPath::MemLoadF64) => {
            matches!(
                args,
                [_, MirOperand::ConstInt(_), MirOperand::ConstInt(_)]
            ) && arg_types.len() == 3
                && arg_types.iter().all(is_i64_word_ty)
                && *ret_ty == TyKind::Float64
        }
        Some(BackendRuntimeFastPath::MemStoreI64) => {
            matches!(
                args,
                [_, MirOperand::ConstInt(_), _, MirOperand::ConstInt(_)]
            ) && arg_types.len() == 4
                && arg_types.iter().all(is_i64_word_ty)
                && *ret_ty == TyKind::Void
        }
        Some(BackendRuntimeFastPath::MemStoreF64) => {
            matches!(
                args,
                [_, MirOperand::ConstInt(_), _, MirOperand::ConstInt(_)]
            ) && arg_types.len() == 4
                && is_i64_word_ty(&arg_types[0])
                && is_i64_word_ty(&arg_types[1])
                && arg_types[2] == TyKind::Float64
                && is_i64_word_ty(&arg_types[3])
                && *ret_ty == TyKind::Void
        }
        Some(BackendRuntimeFastPath::ObjLoadPtr) => {
            matches!(
                args,
                [
                    _,
                    MirOperand::ConstInt(_),
                    MirOperand::ConstInt(_),
                    MirOperand::ConstInt(_)
                ]
            ) && arg_types.len() == 4
                && arg_types.iter().all(is_i64_word_ty)
                && is_i64_word_ty(ret_ty)
        }
        Some(BackendRuntimeFastPath::ObjStorePtr) => {
            matches!(
                args,
                [
                    _,
                    MirOperand::ConstInt(_),
                    MirOperand::ConstInt(_),
                    _,
                    MirOperand::ConstInt(_),
                    MirOperand::ConstInt(_)
                ]
            ) && arg_types.len() == 6
                && arg_types.iter().all(is_i64_word_ty)
                && *ret_ty == TyKind::Void
        }
        _ => false,
    }
}

pub(super) fn is_inline_typed_list_access(
    fast_path: BackendRuntimeFastPath,
    args: &[MirOperand],
    arg_types: &[TyKind],
    ret_ty: &TyKind,
) -> bool {
    match fast_path {
        BackendRuntimeFastPath::TypedListLoadI64 => {
            matches!(args, [_, _, MirOperand::ConstInt(_)])
                && arg_types.len() == 3
                && arg_types.iter().all(is_i64_word_ty)
                && is_i64_word_ty(ret_ty)
        }
        BackendRuntimeFastPath::TypedListLoadF64 => {
            matches!(args, [_, _, MirOperand::ConstInt(_)])
                && arg_types.len() == 3
                && arg_types.iter().all(is_i64_word_ty)
                && *ret_ty == TyKind::Float64
        }
        BackendRuntimeFastPath::TypedListLoadPtr => {
            matches!(
                args,
                [_, _, MirOperand::ConstInt(_), MirOperand::ConstInt(_)]
            ) && arg_types.len() == 4
                && arg_types.iter().all(is_i64_word_ty)
                && is_i64_word_ty(ret_ty)
        }
        BackendRuntimeFastPath::TypedListStoreI64 => {
            matches!(args, [_, _, _, MirOperand::ConstInt(_)])
                && arg_types.len() == 4
                && arg_types.iter().all(is_i64_word_ty)
                && *ret_ty == TyKind::Void
        }
        BackendRuntimeFastPath::TypedListStoreF64 => {
            matches!(args, [_, _, _, MirOperand::ConstInt(_)])
                && arg_types.len() == 4
                && is_i64_word_ty(&arg_types[0])
                && is_i64_word_ty(&arg_types[1])
                && arg_types[2] == TyKind::Float64
                && is_i64_word_ty(&arg_types[3])
                && *ret_ty == TyKind::Void
        }
        BackendRuntimeFastPath::TypedListStorePtr => {
            matches!(
                args,
                [
                    _,
                    _,
                    MirOperand::ConstInt(_),
                    _,
                    MirOperand::ConstInt(_),
                    MirOperand::ConstInt(_)
                ]
            ) && arg_types.len() == 6
                && arg_types.iter().all(is_i64_word_ty)
                && *ret_ty == TyKind::Void
        }
        _ => false,
    }
}

pub(super) fn backend_runtime_fast_path(func: &str) -> Option<BackendRuntimeFastPath> {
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
        x if x == MirRuntimeIntrinsic::ObjAllocFixed.runtime_name() => {
            Some(BackendRuntimeFastPath::ObjAllocFixed)
        }
        x if x == MirRuntimeIntrinsic::StructStackAlloc.runtime_name() => {
            Some(BackendRuntimeFastPath::StructStackAlloc)
        }
        x if x == MirRuntimeIntrinsic::MemLoadI64.runtime_name() => {
            Some(BackendRuntimeFastPath::MemLoadI64)
        }
        x if x == MirRuntimeIntrinsic::MemLoadF64.runtime_name() => {
            Some(BackendRuntimeFastPath::MemLoadF64)
        }
        x if x == MirRuntimeIntrinsic::MemStoreI64.runtime_name() => {
            Some(BackendRuntimeFastPath::MemStoreI64)
        }
        x if x == MirRuntimeIntrinsic::MemStoreF64.runtime_name() => {
            Some(BackendRuntimeFastPath::MemStoreF64)
        }
        x if x == MirRuntimeIntrinsic::ObjLoadPtr.runtime_name() => {
            Some(BackendRuntimeFastPath::ObjLoadPtr)
        }
        x if x == MirRuntimeIntrinsic::ObjStorePtr.runtime_name() => {
            Some(BackendRuntimeFastPath::ObjStorePtr)
        }
        x if x == MirRuntimeIntrinsic::StructBox.runtime_name() => {
            Some(BackendRuntimeFastPath::StructBox)
        }
        x if x == MirRuntimeIntrinsic::StructUnbox.runtime_name() => {
            Some(BackendRuntimeFastPath::StructUnbox)
        }
        x if x == MirRuntimeIntrinsic::PtrOffset.runtime_name() => {
            Some(BackendRuntimeFastPath::PtrOffset)
        }
        x if x == MirRuntimeIntrinsic::TypedListLoadI64.runtime_name() => {
            Some(BackendRuntimeFastPath::TypedListLoadI64)
        }
        x if x == MirRuntimeIntrinsic::TypedListLoadF64.runtime_name() => {
            Some(BackendRuntimeFastPath::TypedListLoadF64)
        }
        x if x == MirRuntimeIntrinsic::TypedListLoadPtr.runtime_name() => {
            Some(BackendRuntimeFastPath::TypedListLoadPtr)
        }
        x if x == MirRuntimeIntrinsic::TypedListStoreI64.runtime_name() => {
            Some(BackendRuntimeFastPath::TypedListStoreI64)
        }
        x if x == MirRuntimeIntrinsic::TypedListStoreF64.runtime_name() => {
            Some(BackendRuntimeFastPath::TypedListStoreF64)
        }
        x if x == MirRuntimeIntrinsic::TypedListStorePtr.runtime_name() => {
            Some(BackendRuntimeFastPath::TypedListStorePtr)
        }
        "talqor_arc_retain" => Some(BackendRuntimeFastPath::ArcRetain),
        "talqor_arc_release" => Some(BackendRuntimeFastPath::ArcRelease),
        "talqor_math_sqrt" => Some(BackendRuntimeFastPath::MathSqrt),
        "talqor_math_abs_f64" => Some(BackendRuntimeFastPath::MathAbsF64),
        "talqor_math_abs_i64" => Some(BackendRuntimeFastPath::MathAbsI64),
        "talqor_math_floor" => Some(BackendRuntimeFastPath::MathFloor),
        "talqor_math_ceil" => Some(BackendRuntimeFastPath::MathCeil),
        "talqor_math_min_i64" => Some(BackendRuntimeFastPath::MathMinI64),
        "talqor_math_max_i64" => Some(BackendRuntimeFastPath::MathMaxI64),
        _ => None,
    }
}

pub(super) fn runtime_signature_is(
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

#[allow(clippy::too_many_arguments)]
fn try_emit_runtime_intrinsic_fast_path(
    builder: &mut FunctionBuilder,
    func: &str,
    args: &[MirOperand],
    arg_types: &[TyKind],
    ret_ty: &TyKind,
    vars: &[Variable],
    func_refs: &HashMap<String, FuncRef>,
    type_meta_gvs: &HashMap<i64, GlobalValue>,
    stack_analysis: &StackStructAnalysis,
    stack_slots: &HashMap<u32, (StackSlot, u32)>,
    locals: &[MirLocal],
    is_jit: bool,
    codegen_cfg: crate::CodegenRuntimeConfig,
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
        BackendRuntimeFastPath::ObjAllocFixed => {
            let [MirOperand::ConstInt(type_id), num_slots] = args else {
                return None;
            };
            if arg_types.len() != 2
                || !arg_types.iter().all(is_i64_word_ty)
                || !is_i64_word_ty(ret_ty)
            {
                return None;
            }
            if let Some(&gv) = type_meta_gvs.get(type_id) {
                let meta_addr = builder.ins().global_value(I64, gv);
                let fref = func_refs["talqor_obj_alloc_meta"];
                let call = builder.ins().call(fref, &[meta_addr]);
                Some(builder.inst_results(call)[0])
            } else {
                let tid_val = builder.ins().iconst(I64, *type_id);
                let slots_val = load_operand_as(builder, num_slots, vars, locals, I64);
                let fref = func_refs["talqor_obj_new"];
                let call = builder.ins().call(fref, &[tid_val, slots_val]);
                Some(builder.inst_results(call)[0])
            }
        }
        BackendRuntimeFastPath::StructStackAlloc => {
            let [MirOperand::ConstInt(slot_id), MirOperand::ConstInt(_), MirOperand::ConstInt(byte_size)] =
                args
            else {
                return None;
            };
            if *slot_id < 0
                || *byte_size < 0
                || arg_types.len() != 3
                || !arg_types.iter().all(is_i64_word_ty)
                || !is_i64_word_ty(ret_ty)
            {
                return None;
            }
            let &(ss, _) = stack_slots.get(&(*slot_id as u32))?;
            Some(builder.ins().stack_addr(I64, ss, 0))
        }
        BackendRuntimeFastPath::MemLoadI64 => {
            if !is_inline_direct_slot_base_access(func, args, arg_types, ret_ty) {
                return None;
            }
            let [base_op, MirOperand::ConstInt(offset), MirOperand::ConstInt(check_null)] = args
            else {
                return None;
            };
            Some(emit_clif_mem_load(
                builder,
                I64,
                base_op,
                *offset,
                *check_null,
                vars,
                func_refs,
                stack_analysis,
                stack_slots,
                locals,
            ))
        }
        BackendRuntimeFastPath::MemLoadF64 => {
            if !is_inline_direct_slot_base_access(func, args, arg_types, ret_ty) {
                return None;
            }
            let [base_op, MirOperand::ConstInt(offset), MirOperand::ConstInt(check_null)] = args
            else {
                return None;
            };
            Some(emit_clif_mem_load(
                builder,
                F64,
                base_op,
                *offset,
                *check_null,
                vars,
                func_refs,
                stack_analysis,
                stack_slots,
                locals,
            ))
        }
        BackendRuntimeFastPath::MemStoreI64 => {
            if !is_inline_direct_slot_base_access(func, args, arg_types, ret_ty) {
                return None;
            }
            let [base_op, MirOperand::ConstInt(offset), val_op, MirOperand::ConstInt(check_null)] =
                args
            else {
                return None;
            };
            let val = load_operand_as(builder, val_op, vars, locals, I64);
            Some(emit_clif_mem_store(
                builder,
                val,
                I64,
                base_op,
                *offset,
                *check_null,
                vars,
                func_refs,
                stack_analysis,
                stack_slots,
                locals,
            ))
        }
        BackendRuntimeFastPath::MemStoreF64 => {
            if !is_inline_direct_slot_base_access(func, args, arg_types, ret_ty) {
                return None;
            }
            let [base_op, MirOperand::ConstInt(offset), val_op, MirOperand::ConstInt(check_null)] =
                args
            else {
                return None;
            };
            let val = load_operand_as(builder, val_op, vars, locals, F64);
            Some(emit_clif_mem_store(
                builder,
                val,
                F64,
                base_op,
                *offset,
                *check_null,
                vars,
                func_refs,
                stack_analysis,
                stack_slots,
                locals,
            ))
        }
        BackendRuntimeFastPath::ObjLoadPtr => {
            if !is_inline_direct_slot_base_access(func, args, arg_types, ret_ty) {
                return None;
            }
            let [base_op, MirOperand::ConstInt(offset), MirOperand::ConstInt(tag), MirOperand::ConstInt(check_null)] =
                args
            else {
                return None;
            };
            if let MirOperand::Local(base_id) = base_op {
                if let Some(slot_id) = stack_analysis.direct_slot_of(*base_id) {
                    if let Some(&(ss, slot_bytes)) = stack_slots.get(&slot_id) {
                        let val = emit_clif_stack_load(builder, I64, ss, slot_bytes, *offset);
                        emit_clif_retain_if_nonnull(
                            builder,
                            func_refs,
                            *tag,
                            val,
                            codegen_cfg,
                        );
                        return Some(val);
                    }
                }
            }
            let base_val = load_operand_as(builder, base_op, vars, locals, I64);
            match *check_null {
                0 => {
                    let val = emit_clif_ptr_load(builder, I64, base_val, *offset);
                    emit_clif_retain_if_nonnull(builder, func_refs, *tag, val, codegen_cfg);
                    Some(val)
                }
                1 => {
                    builder.ins().trapz(base_val, TrapCode::unwrap_user(1));
                    let val = emit_clif_ptr_load(builder, I64, base_val, *offset);
                    emit_clif_retain_if_nonnull(builder, func_refs, *tag, val, codegen_cfg);
                    Some(val)
                }
                _ => {
                    let zero = builder.ins().iconst(I64, 0);
                    let is_null = builder.ins().icmp(IntCC::Equal, base_val, zero);
                    let null_block = builder.create_block();
                    let load_block = builder.create_block();
                    let done_block = builder.create_block();
                    builder.append_block_param(done_block, I64);
                    builder
                        .ins()
                        .brif(is_null, null_block, &[], load_block, &[]);

                    builder.switch_to_block(null_block);
                    let err_ref = func_refs["talqor_null_obj_error"];
                    builder.ins().call(err_ref, &[]);
                    jump_with_value(builder, done_block, zero);

                    builder.switch_to_block(load_block);
                    let val = emit_clif_ptr_load(builder, I64, base_val, *offset);
                    emit_clif_retain_if_nonnull(builder, func_refs, *tag, val, codegen_cfg);
                    jump_with_value(builder, done_block, val);

                    builder.switch_to_block(done_block);
                    Some(builder.block_params(done_block)[0])
                }
            }
        }
        BackendRuntimeFastPath::ObjStorePtr => {
            if !is_inline_direct_slot_base_access(func, args, arg_types, ret_ty) {
                return None;
            }
            let [base_op, MirOperand::ConstInt(offset), MirOperand::ConstInt(tag), new_val_op, MirOperand::ConstInt(store_flags), MirOperand::ConstInt(check_null)] =
                args
            else {
                return None;
            };
            let is_const_zero = matches!(new_val_op, MirOperand::ConstInt(0));
            let retain_bit = (*store_flags & runtime::ARC_STORE_FLAG_RETAIN_NEW) != 0;
            let should_retain_new = retain_bit && !is_const_zero;
            let should_release_old =
                (*store_flags & runtime::ARC_STORE_FLAG_SKIP_RELEASE_OLD) == 0;
            let needs_null_drop = !retain_bit && !is_const_zero;
            if let MirOperand::Local(base_id) = base_op {
                if let Some(slot_id) = stack_analysis.direct_slot_of(*base_id) {
                    if let Some(&(ss, slot_bytes)) = stack_slots.get(&slot_id) {
                        let new_val = load_operand_as(builder, new_val_op, vars, locals, I64);
                        if should_retain_new {
                            emit_clif_retain_if_nonnull(
                                builder,
                                func_refs,
                                *tag,
                                new_val,
                                codegen_cfg,
                            );
                        }
                        let old_val = should_release_old
                            .then(|| emit_clif_stack_load(builder, I64, ss, slot_bytes, *offset));
                        emit_clif_stack_store(builder, new_val, I64, ss, slot_bytes, *offset);
                        if let Some(old_val) = old_val {
                            emit_clif_release_if_nonnull(
                                builder,
                                func_refs,
                                *tag,
                                old_val,
                                is_jit,
                                codegen_cfg,
                            );
                        }
                        return Some(builder.ins().iconst(I64, 0));
                    }
                }
            }
            let base_val = load_operand_as(builder, base_op, vars, locals, I64);
            let new_val = load_operand_as(builder, new_val_op, vars, locals, I64);
            match *check_null {
                0 => {
                    if should_retain_new {
                        emit_clif_retain_if_nonnull(builder, func_refs, *tag, new_val, codegen_cfg);
                    }
                    let old_val = should_release_old
                        .then(|| emit_clif_ptr_load(builder, I64, base_val, *offset));
                    emit_clif_ptr_store(builder, new_val, base_val, *offset);
                    if let Some(old_val) = old_val {
                        emit_clif_release_if_nonnull(
                            builder,
                            func_refs,
                            *tag,
                            old_val,
                            is_jit,
                            codegen_cfg,
                        );
                    }
                    Some(builder.ins().iconst(I64, 0))
                }
                1 => {
                    builder.ins().trapz(base_val, TrapCode::unwrap_user(1));
                    if should_retain_new {
                        emit_clif_retain_if_nonnull(builder, func_refs, *tag, new_val, codegen_cfg);
                    }
                    let old_val = should_release_old
                        .then(|| emit_clif_ptr_load(builder, I64, base_val, *offset));
                    emit_clif_ptr_store(builder, new_val, base_val, *offset);
                    if let Some(old_val) = old_val {
                        emit_clif_release_if_nonnull(
                            builder,
                            func_refs,
                            *tag,
                            old_val,
                            is_jit,
                            codegen_cfg,
                        );
                    }
                    Some(builder.ins().iconst(I64, 0))
                }
                _ => {
                    let zero = builder.ins().iconst(I64, 0);
                    let is_null = builder.ins().icmp(IntCC::Equal, base_val, zero);
                    let null_block = builder.create_block();
                    let store_block = builder.create_block();
                    let done_block = builder.create_block();
                    builder
                        .ins()
                        .brif(is_null, null_block, &[], store_block, &[]);

                    builder.switch_to_block(null_block);
                    if needs_null_drop {
                        emit_clif_release_if_nonnull(
                            builder,
                            func_refs,
                            *tag,
                            new_val,
                            is_jit,
                            codegen_cfg,
                        );
                    }
                    let err_ref = func_refs["talqor_null_obj_error"];
                    builder.ins().call(err_ref, &[]);
                    builder.ins().jump(done_block, &[]);

                    builder.switch_to_block(store_block);
                    if should_retain_new {
                        emit_clif_retain_if_nonnull(builder, func_refs, *tag, new_val, codegen_cfg);
                    }
                    let old_val = should_release_old
                        .then(|| emit_clif_ptr_load(builder, I64, base_val, *offset));
                    emit_clif_ptr_store(builder, new_val, base_val, *offset);
                    if let Some(old_val) = old_val {
                        emit_clif_release_if_nonnull(
                            builder,
                            func_refs,
                            *tag,
                            old_val,
                            is_jit,
                            codegen_cfg,
                        );
                    }
                    builder.ins().jump(done_block, &[]);

                    builder.switch_to_block(done_block);
                    Some(builder.ins().iconst(I64, 0))
                }
            }
        }
        BackendRuntimeFastPath::StructBox => {
            let [src_ptr_op, MirOperand::ConstInt(type_id)] = args else {
                return None;
            };
            if arg_types.len() != 2
                || !arg_types.iter().all(is_i64_word_ty)
                || !is_i64_word_ty(ret_ty)
            {
                return None;
            }
            let &gv = type_meta_gvs.get(type_id)?;
            let src_ptr_i64 = load_operand_as(builder, src_ptr_op, vars, locals, I64);
            let meta_addr = builder.ins().global_value(I64, gv);
            let fref = func_refs["talqor_struct_box_meta"];
            let call = builder.ins().call(fref, &[src_ptr_i64, meta_addr]);
            Some(builder.inst_results(call)[0])
        }
        BackendRuntimeFastPath::StructUnbox => {
            let [dst_ptr_op, box_ptr_op, MirOperand::ConstInt(type_id)] = args else {
                return None;
            };
            if arg_types.len() != 3
                || !arg_types.iter().all(is_i64_word_ty)
                || *ret_ty != TyKind::Void
            {
                return None;
            }
            let &gv = type_meta_gvs.get(type_id)?;
            let dst_ptr_i64 = load_operand_as(builder, dst_ptr_op, vars, locals, I64);
            let box_ptr_i64 = load_operand_as(builder, box_ptr_op, vars, locals, I64);
            let meta_addr = builder.ins().global_value(I64, gv);
            let fref = func_refs["talqor_struct_unbox_meta"];
            builder
                .ins()
                .call(fref, &[dst_ptr_i64, box_ptr_i64, meta_addr]);
            Some(builder.ins().iconst(I64, 0))
        }
        BackendRuntimeFastPath::PtrOffset => {
            if args.len() != 2
                || arg_types != [TyKind::Int64, TyKind::Int64]
                || *ret_ty != TyKind::Int64
            {
                return None;
            }
            let base = load_operand_as(builder, &args[0], vars, locals, I64);
            let off = load_operand_as(builder, &args[1], vars, locals, I64);
            Some(builder.ins().iadd(base, off))
        }
        fast_path @ (BackendRuntimeFastPath::TypedListLoadI64
        | BackendRuntimeFastPath::TypedListLoadF64) => {
            if !is_inline_typed_list_access(fast_path, args, arg_types, ret_ty) {
                return None;
            }
            let [list_op, idx_op, MirOperand::ConstInt(check_mode)] = args else {
                return None;
            };
            let val_ty = if fast_path == BackendRuntimeFastPath::TypedListLoadF64 {
                F64
            } else {
                I64
            };
            let list_val = load_operand_as(builder, list_op, vars, locals, I64);
            let idx_val = load_operand_as(builder, idx_op, vars, locals, I64);
            Some(emit_clif_typed_list_load(
                builder,
                val_ty,
                None,
                list_val,
                idx_val,
                *check_mode,
                func_refs,
                codegen_cfg,
            ))
        }
        fast_path @ BackendRuntimeFastPath::TypedListLoadPtr => {
            if !is_inline_typed_list_access(fast_path, args, arg_types, ret_ty) {
                return None;
            }
            let [list_op, idx_op, MirOperand::ConstInt(tag), MirOperand::ConstInt(check_mode)] =
                args
            else {
                return None;
            };
            let list_val = load_operand_as(builder, list_op, vars, locals, I64);
            let idx_val = load_operand_as(builder, idx_op, vars, locals, I64);
            Some(emit_clif_typed_list_load(
                builder,
                I64,
                Some(*tag),
                list_val,
                idx_val,
                *check_mode,
                func_refs,
                codegen_cfg,
            ))
        }
        fast_path @ (BackendRuntimeFastPath::TypedListStoreI64
        | BackendRuntimeFastPath::TypedListStoreF64) => {
            if !is_inline_typed_list_access(fast_path, args, arg_types, ret_ty) {
                return None;
            }
            let [list_op, idx_op, val_op, MirOperand::ConstInt(check_mode)] = args else {
                return None;
            };
            let val_ty = if fast_path == BackendRuntimeFastPath::TypedListStoreF64 {
                F64
            } else {
                I64
            };
            let list_val = load_operand_as(builder, list_op, vars, locals, I64);
            let idx_val = load_operand_as(builder, idx_op, vars, locals, I64);
            let val = load_operand_as(builder, val_op, vars, locals, val_ty);
            Some(emit_clif_typed_list_scalar_store(
                builder,
                list_val,
                idx_val,
                val,
                *check_mode,
            ))
        }
        fast_path @ BackendRuntimeFastPath::TypedListStorePtr => {
            if !is_inline_typed_list_access(fast_path, args, arg_types, ret_ty) {
                return None;
            }
            let [list_op, idx_op, MirOperand::ConstInt(tag), new_val_op, MirOperand::ConstInt(retain_new), MirOperand::ConstInt(check_mode)] =
                args
            else {
                return None;
            };
            let is_const_zero = matches!(new_val_op, MirOperand::ConstInt(0));
            let list_val = load_operand_as(builder, list_op, vars, locals, I64);
            let idx_val = load_operand_as(builder, idx_op, vars, locals, I64);
            let new_val = load_operand_as(builder, new_val_op, vars, locals, I64);
            Some(emit_clif_typed_list_store_ptr(
                builder,
                list_val,
                idx_val,
                *tag,
                new_val,
                is_const_zero,
                *retain_new,
                *check_mode,
                func_refs,
                is_jit,
                codegen_cfg,
            ))
        }
        BackendRuntimeFastPath::ArcRetain => {
            if is_jit || !codegen_cfg.inline_arc_fast_paths {
                return None;
            }
            let [MirOperand::ConstInt(tag), ptr_op] = args else {
                return None;
            };
            if (*tag != runtime::TAG_OBJECT && *tag != runtime::TAG_LIST)
                || arg_types.len() != 2
                || !arg_types.iter().all(is_i64_word_ty)
                || *ret_ty != TyKind::Void
            {
                return None;
            }
            if !matches!(ptr_op, MirOperand::ConstInt(0)) {
                let val = load_operand_as(builder, ptr_op, vars, locals, I64);
                emit_clif_retain_if_nonnull(builder, func_refs, *tag, val, codegen_cfg);
            }
            Some(builder.ins().iconst(I64, 0))
        }
        BackendRuntimeFastPath::ArcRelease => {
            if is_jit || !codegen_cfg.inline_arc_fast_paths {
                return None;
            }
            let [MirOperand::ConstInt(tag), ptr_op] = args else {
                return None;
            };
            let eligible = *tag == runtime::TAG_OBJECT
                || (*tag == runtime::TAG_LIST && codegen_cfg.inline_list_release);
            if !eligible
                || arg_types.len() != 2
                || !arg_types.iter().all(is_i64_word_ty)
                || *ret_ty != TyKind::Void
            {
                return None;
            }
            if !matches!(ptr_op, MirOperand::ConstInt(0)) {
                let val = load_operand_as(builder, ptr_op, vars, locals, I64);
                emit_clif_release_if_nonnull(builder, func_refs, *tag, val, false, codegen_cfg);
            }
            Some(builder.ins().iconst(I64, 0))
        }
        BackendRuntimeFastPath::MathSqrt => {
            if !runtime_signature_is(args, arg_types, ret_ty, &[TyKind::Float64], &TyKind::Float64)
            {
                return None;
            }
            let x = load_operand_as(builder, &args[0], vars, locals, F64);
            Some(builder.ins().sqrt(x))
        }
        BackendRuntimeFastPath::MathAbsF64 => {
            if !runtime_signature_is(args, arg_types, ret_ty, &[TyKind::Float64], &TyKind::Float64)
            {
                return None;
            }
            let x = load_operand_as(builder, &args[0], vars, locals, F64);
            Some(builder.ins().fabs(x))
        }
        BackendRuntimeFastPath::MathFloor => {
            if !runtime_signature_is(args, arg_types, ret_ty, &[TyKind::Float64], &TyKind::Float64)
            {
                return None;
            }
            let x = load_operand_as(builder, &args[0], vars, locals, F64);
            Some(builder.ins().floor(x))
        }
        BackendRuntimeFastPath::MathCeil => {
            if !runtime_signature_is(args, arg_types, ret_ty, &[TyKind::Float64], &TyKind::Float64)
            {
                return None;
            }
            let x = load_operand_as(builder, &args[0], vars, locals, F64);
            Some(builder.ins().ceil(x))
        }
        BackendRuntimeFastPath::MathAbsI64 => {
            if !runtime_signature_is(args, arg_types, ret_ty, &[TyKind::Int64], &TyKind::Int64) {
                return None;
            }
            let x = load_operand_as(builder, &args[0], vars, locals, I64);
            let is_neg = builder.ins().icmp_imm(IntCC::SignedLessThan, x, 0);
            let neg_x = builder.ins().ineg(x);
            Some(builder.ins().select(is_neg, neg_x, x))
        }
        BackendRuntimeFastPath::MathMinI64 => {
            if !runtime_signature_is(
                args,
                arg_types,
                ret_ty,
                &[TyKind::Int64, TyKind::Int64],
                &TyKind::Int64,
            ) {
                return None;
            }
            let a = load_operand_as(builder, &args[0], vars, locals, I64);
            let b = load_operand_as(builder, &args[1], vars, locals, I64);
            Some(builder.ins().smin(a, b))
        }
        BackendRuntimeFastPath::MathMaxI64 => {
            if !runtime_signature_is(
                args,
                arg_types,
                ret_ty,
                &[TyKind::Int64, TyKind::Int64],
                &TyKind::Int64,
            ) {
                return None;
            }
            let a = load_operand_as(builder, &args[0], vars, locals, I64);
            let b = load_operand_as(builder, &args[1], vars, locals, I64);
            Some(builder.ins().smax(a, b))
        }
    }
}

fn emit_clif_typed_list_elem_ptr(
    builder: &mut FunctionBuilder,
    list_val: Value,
    norm_idx: Value,
) -> Value {
    let data_ptr = builder
        .ins()
        .load(I64, MemFlags::new(), list_val, TALQOR_LIST_DATA_PTR_OFFSET);
    let byte_offset = builder.ins().ishl_imm(norm_idx, 3);
    builder.ins().iadd(data_ptr, byte_offset)
}

fn emit_clif_typed_list_bounds_check(
    builder: &mut FunctionBuilder,
    list_val: Value,
    idx_val: Value,
) -> (Value, Value) {
    let zero = builder.ins().iconst(I64, 0);
    let len = builder
        .ins()
        .load(I64, MemFlags::new(), list_val, TALQOR_CONTAINER_LEN_OFFSET);
    let is_neg = builder.ins().icmp(IntCC::SignedLessThan, idx_val, zero);
    let idx_plus_len = builder.ins().iadd(idx_val, len);
    let norm = builder.ins().select(is_neg, idx_plus_len, idx_val);
    let ok = builder.ins().icmp(IntCC::UnsignedLessThan, norm, len);
    (norm, ok)
}

#[allow(clippy::too_many_arguments)]
fn emit_clif_typed_list_load(
    builder: &mut FunctionBuilder,
    val_ty: Type,
    retain_tag: Option<i64>,
    list_val: Value,
    idx_val: Value,
    check_mode: i64,
    func_refs: &HashMap<String, FuncRef>,
    codegen_cfg: crate::CodegenRuntimeConfig,
) -> Value {
    match check_mode {
        0 => {
            let elem_ptr = emit_clif_typed_list_elem_ptr(builder, list_val, idx_val);
            let loaded = builder.ins().load(val_ty, MemFlags::new(), elem_ptr, 0);
            if let Some(tag) = retain_tag {
                emit_clif_retain_if_nonnull(builder, func_refs, tag, loaded, codegen_cfg);
            }
            loaded
        }
        1 => {
            let (norm, ok) = emit_clif_typed_list_bounds_check(builder, list_val, idx_val);
            let hit_block = builder.create_block();
            let miss_block = builder.create_block();
            let done_block = builder.create_block();
            builder.append_block_param(done_block, val_ty);
            builder.ins().brif(ok, hit_block, &[], miss_block, &[]);

            builder.switch_to_block(miss_block);
            let zero_res = if val_ty == F64 {
                builder.ins().f64const(0.0)
            } else {
                builder.ins().iconst(I64, 0)
            };
            jump_with_value(builder, done_block, zero_res);

            builder.switch_to_block(hit_block);
            let elem_ptr = emit_clif_typed_list_elem_ptr(builder, list_val, norm);
            let loaded = builder.ins().load(val_ty, MemFlags::new(), elem_ptr, 0);
            if let Some(tag) = retain_tag {
                emit_clif_retain_if_nonnull(builder, func_refs, tag, loaded, codegen_cfg);
            }
            jump_with_value(builder, done_block, loaded);

            builder.switch_to_block(done_block);
            builder.block_params(done_block)[0]
        }
        _ => {
            let zero_i64 = builder.ins().iconst(I64, 0);
            let is_null = builder.ins().icmp(IntCC::Equal, list_val, zero_i64);
            let bounds_block = builder.create_block();
            let hit_block = builder.create_block();
            let miss_block = builder.create_block();
            let done_block = builder.create_block();
            builder.append_block_param(done_block, val_ty);
            builder
                .ins()
                .brif(is_null, miss_block, &[], bounds_block, &[]);

            builder.switch_to_block(bounds_block);
            let (norm, ok) = emit_clif_typed_list_bounds_check(builder, list_val, idx_val);
            builder.ins().brif(ok, hit_block, &[], miss_block, &[]);

            builder.switch_to_block(miss_block);
            let zero_res = if val_ty == F64 {
                builder.ins().f64const(0.0)
            } else {
                builder.ins().iconst(I64, 0)
            };
            jump_with_value(builder, done_block, zero_res);

            builder.switch_to_block(hit_block);
            let elem_ptr = emit_clif_typed_list_elem_ptr(builder, list_val, norm);
            let loaded = builder.ins().load(val_ty, MemFlags::new(), elem_ptr, 0);
            if let Some(tag) = retain_tag {
                emit_clif_retain_if_nonnull(builder, func_refs, tag, loaded, codegen_cfg);
            }
            jump_with_value(builder, done_block, loaded);

            builder.switch_to_block(done_block);
            builder.block_params(done_block)[0]
        }
    }
}

fn emit_clif_typed_list_scalar_store(
    builder: &mut FunctionBuilder,
    list_val: Value,
    idx_val: Value,
    val: Value,
    check_mode: i64,
) -> Value {
    match check_mode {
        0 => {
            let elem_ptr = emit_clif_typed_list_elem_ptr(builder, list_val, idx_val);
            builder.ins().store(MemFlags::new(), val, elem_ptr, 0);
            builder.ins().iconst(I64, 0)
        }
        1 => {
            let (norm, ok) = emit_clif_typed_list_bounds_check(builder, list_val, idx_val);
            let hit_block = builder.create_block();
            let done_block = builder.create_block();
            builder.ins().brif(ok, hit_block, &[], done_block, &[]);

            builder.switch_to_block(hit_block);
            let elem_ptr = emit_clif_typed_list_elem_ptr(builder, list_val, norm);
            builder.ins().store(MemFlags::new(), val, elem_ptr, 0);
            builder.ins().jump(done_block, &[]);

            builder.switch_to_block(done_block);
            builder.ins().iconst(I64, 0)
        }
        _ => {
            let zero_i64 = builder.ins().iconst(I64, 0);
            let is_null = builder.ins().icmp(IntCC::Equal, list_val, zero_i64);
            let bounds_block = builder.create_block();
            let hit_block = builder.create_block();
            let done_block = builder.create_block();
            builder
                .ins()
                .brif(is_null, done_block, &[], bounds_block, &[]);

            builder.switch_to_block(bounds_block);
            let (norm, ok) = emit_clif_typed_list_bounds_check(builder, list_val, idx_val);
            builder.ins().brif(ok, hit_block, &[], done_block, &[]);

            builder.switch_to_block(hit_block);
            let elem_ptr = emit_clif_typed_list_elem_ptr(builder, list_val, norm);
            builder.ins().store(MemFlags::new(), val, elem_ptr, 0);
            builder.ins().jump(done_block, &[]);

            builder.switch_to_block(done_block);
            builder.ins().iconst(I64, 0)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_clif_typed_list_store_ptr(
    builder: &mut FunctionBuilder,
    list_val: Value,
    idx_val: Value,
    tag: i64,
    new_val: Value,
    is_const_zero: bool,
    store_flags: i64,
    check_mode: i64,
    func_refs: &HashMap<String, FuncRef>,
    is_jit: bool,
    codegen_cfg: crate::CodegenRuntimeConfig,
) -> Value {
    let retain_bit = (store_flags & runtime::ARC_STORE_FLAG_RETAIN_NEW) != 0;
    let should_retain_new = retain_bit && !is_const_zero;
    let should_release_old = (store_flags & runtime::ARC_STORE_FLAG_SKIP_RELEASE_OLD) == 0;
    let needs_oob_drop = !retain_bit && !is_const_zero;
    match check_mode {
        0 => {
            if should_retain_new {
                emit_clif_retain_if_nonnull(builder, func_refs, tag, new_val, codegen_cfg);
            }
            let elem_ptr = emit_clif_typed_list_elem_ptr(builder, list_val, idx_val);
            let old_val =
                should_release_old.then(|| builder.ins().load(I64, MemFlags::new(), elem_ptr, 0));
            builder.ins().store(MemFlags::new(), new_val, elem_ptr, 0);
            if let Some(old_val) = old_val {
                emit_clif_release_if_nonnull(builder, func_refs, tag, old_val, is_jit, codegen_cfg);
            }
            builder.ins().iconst(I64, 0)
        }
        1 => {
            let (norm, ok) = emit_clif_typed_list_bounds_check(builder, list_val, idx_val);
            let hit_block = builder.create_block();
            let oob_drop_opt = needs_oob_drop.then(|| builder.create_block());
            let done_block = builder.create_block();
            let miss_target = oob_drop_opt.unwrap_or(done_block);
            builder.ins().brif(ok, hit_block, &[], miss_target, &[]);

            builder.switch_to_block(hit_block);
            if should_retain_new {
                emit_clif_retain_if_nonnull(builder, func_refs, tag, new_val, codegen_cfg);
            }
            let elem_ptr = emit_clif_typed_list_elem_ptr(builder, list_val, norm);
            let old_val =
                should_release_old.then(|| builder.ins().load(I64, MemFlags::new(), elem_ptr, 0));
            builder.ins().store(MemFlags::new(), new_val, elem_ptr, 0);
            if let Some(old_val) = old_val {
                emit_clif_release_if_nonnull(builder, func_refs, tag, old_val, is_jit, codegen_cfg);
            }
            builder.ins().jump(done_block, &[]);

            if let Some(oob_drop_block) = oob_drop_opt {
                builder.switch_to_block(oob_drop_block);
                emit_clif_release_if_nonnull(builder, func_refs, tag, new_val, is_jit, codegen_cfg);
                builder.ins().jump(done_block, &[]);
            }

            builder.switch_to_block(done_block);
            builder.ins().iconst(I64, 0)
        }
        _ => {
            let zero_i64 = builder.ins().iconst(I64, 0);
            let is_null = builder.ins().icmp(IntCC::Equal, list_val, zero_i64);
            let bounds_block = builder.create_block();
            let hit_block = builder.create_block();
            let oob_drop_opt = needs_oob_drop.then(|| builder.create_block());
            let done_block = builder.create_block();
            let miss_target = oob_drop_opt.unwrap_or(done_block);
            builder
                .ins()
                .brif(is_null, miss_target, &[], bounds_block, &[]);

            builder.switch_to_block(bounds_block);
            let (norm, ok) = emit_clif_typed_list_bounds_check(builder, list_val, idx_val);
            builder.ins().brif(ok, hit_block, &[], miss_target, &[]);

            builder.switch_to_block(hit_block);
            if should_retain_new {
                emit_clif_retain_if_nonnull(builder, func_refs, tag, new_val, codegen_cfg);
            }
            let elem_ptr = emit_clif_typed_list_elem_ptr(builder, list_val, norm);
            let old_val =
                should_release_old.then(|| builder.ins().load(I64, MemFlags::new(), elem_ptr, 0));
            builder.ins().store(MemFlags::new(), new_val, elem_ptr, 0);
            if let Some(old_val) = old_val {
                emit_clif_release_if_nonnull(builder, func_refs, tag, old_val, is_jit, codegen_cfg);
            }
            builder.ins().jump(done_block, &[]);

            if let Some(oob_drop_block) = oob_drop_opt {
                builder.switch_to_block(oob_drop_block);
                emit_clif_release_if_nonnull(builder, func_refs, tag, new_val, is_jit, codegen_cfg);
                builder.ins().jump(done_block, &[]);
            }

            builder.switch_to_block(done_block);
            builder.ins().iconst(I64, 0)
        }
    }
}

fn emit_clif_stack_load(
    builder: &mut FunctionBuilder,
    val_ty: Type,
    ss: StackSlot,
    slot_bytes: u32,
    offset: i64,
) -> Value {
    let width = i64::from(val_ty.bytes());
    if offset >= 0 && offset + width <= i64::from(slot_bytes) {
        if let Ok(off32) = i32::try_from(offset) {
            return builder.ins().stack_load(val_ty, ss, off32);
        }
    }
    let base = builder.ins().stack_addr(I64, ss, 0);
    emit_clif_ptr_load(builder, val_ty, base, offset)
}

fn emit_clif_stack_store(
    builder: &mut FunctionBuilder,
    val: Value,
    val_ty: Type,
    ss: StackSlot,
    slot_bytes: u32,
    offset: i64,
) {
    let width = i64::from(val_ty.bytes());
    if offset >= 0 && offset + width <= i64::from(slot_bytes) {
        if let Ok(off32) = i32::try_from(offset) {
            builder.ins().stack_store(val, ss, off32);
            return;
        }
    }
    let base = builder.ins().stack_addr(I64, ss, 0);
    emit_clif_ptr_store(builder, val, base, offset);
}

fn emit_clif_ptr_load(
    builder: &mut FunctionBuilder,
    val_ty: Type,
    base: Value,
    offset: i64,
) -> Value {
    if let Ok(off32) = i32::try_from(offset) {
        builder.ins().load(val_ty, MemFlags::new(), base, off32)
    } else {
        let addr = builder.ins().iadd_imm(base, offset);
        builder.ins().load(val_ty, MemFlags::new(), addr, 0)
    }
}

fn emit_clif_ptr_store(builder: &mut FunctionBuilder, val: Value, base: Value, offset: i64) {
    if let Ok(off32) = i32::try_from(offset) {
        builder.ins().store(MemFlags::new(), val, base, off32);
    } else {
        let addr = builder.ins().iadd_imm(base, offset);
        builder.ins().store(MemFlags::new(), val, addr, 0);
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_clif_mem_load(
    builder: &mut FunctionBuilder,
    val_ty: Type,
    base_op: &MirOperand,
    offset: i64,
    check_null: i64,
    vars: &[Variable],
    func_refs: &HashMap<String, FuncRef>,
    stack_analysis: &StackStructAnalysis,
    stack_slots: &HashMap<u32, (StackSlot, u32)>,
    locals: &[MirLocal],
) -> Value {
    if let MirOperand::Local(base_id) = base_op {
        if let Some(slot_id) = stack_analysis.direct_slot_of(*base_id) {
            if let Some(&(ss, slot_bytes)) = stack_slots.get(&slot_id) {
                return emit_clif_stack_load(builder, val_ty, ss, slot_bytes, offset);
            }
        }
    }
    let base_val = load_operand_as(builder, base_op, vars, locals, I64);
    match check_null {
        0 => emit_clif_ptr_load(builder, val_ty, base_val, offset),
        1 => {
            builder.ins().trapz(base_val, TrapCode::unwrap_user(1));
            emit_clif_ptr_load(builder, val_ty, base_val, offset)
        }
        _ => {
            let zero_i64 = builder.ins().iconst(I64, 0);
            let is_null = builder.ins().icmp(IntCC::Equal, base_val, zero_i64);
            let null_block = builder.create_block();
            let load_block = builder.create_block();
            let done_block = builder.create_block();
            builder.append_block_param(done_block, val_ty);
            builder
                .ins()
                .brif(is_null, null_block, &[], load_block, &[]);

            builder.switch_to_block(null_block);
            let err_ref = func_refs["talqor_null_obj_error"];
            builder.ins().call(err_ref, &[]);
            let zero_res = if val_ty == F64 {
                builder.ins().f64const(0.0)
            } else {
                builder.ins().iconst(I64, 0)
            };
            jump_with_value(builder, done_block, zero_res);

            builder.switch_to_block(load_block);
            let loaded = emit_clif_ptr_load(builder, val_ty, base_val, offset);
            jump_with_value(builder, done_block, loaded);

            builder.switch_to_block(done_block);
            builder.block_params(done_block)[0]
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_clif_mem_store(
    builder: &mut FunctionBuilder,
    val: Value,
    val_ty: Type,
    base_op: &MirOperand,
    offset: i64,
    check_null: i64,
    vars: &[Variable],
    func_refs: &HashMap<String, FuncRef>,
    stack_analysis: &StackStructAnalysis,
    stack_slots: &HashMap<u32, (StackSlot, u32)>,
    locals: &[MirLocal],
) -> Value {
    if let MirOperand::Local(base_id) = base_op {
        if let Some(slot_id) = stack_analysis.direct_slot_of(*base_id) {
            if let Some(&(ss, slot_bytes)) = stack_slots.get(&slot_id) {
                emit_clif_stack_store(builder, val, val_ty, ss, slot_bytes, offset);
                return builder.ins().iconst(I64, 0);
            }
        }
    }
    let base_val = load_operand_as(builder, base_op, vars, locals, I64);
    match check_null {
        0 => {
            emit_clif_ptr_store(builder, val, base_val, offset);
            builder.ins().iconst(I64, 0)
        }
        1 => {
            builder.ins().trapz(base_val, TrapCode::unwrap_user(1));
            emit_clif_ptr_store(builder, val, base_val, offset);
            builder.ins().iconst(I64, 0)
        }
        _ => {
            let zero_i64 = builder.ins().iconst(I64, 0);
            let is_null = builder.ins().icmp(IntCC::Equal, base_val, zero_i64);
            let null_block = builder.create_block();
            let store_block = builder.create_block();
            let done_block = builder.create_block();
            builder
                .ins()
                .brif(is_null, null_block, &[], store_block, &[]);

            builder.switch_to_block(null_block);
            let err_ref = func_refs["talqor_null_obj_error"];
            builder.ins().call(err_ref, &[]);
            builder.ins().jump(done_block, &[]);

            builder.switch_to_block(store_block);
            emit_clif_ptr_store(builder, val, base_val, offset);
            builder.ins().jump(done_block, &[]);

            builder.switch_to_block(done_block);
            builder.ins().iconst(I64, 0)
        }
    }
}

fn emit_clif_retain_if_nonnull(
    builder: &mut FunctionBuilder,
    func_refs: &HashMap<String, FuncRef>,
    tag: i64,
    val: Value,
    codegen_cfg: crate::CodegenRuntimeConfig,
) {
    let zero = builder.ins().iconst(I64, 0);
    let is_nonnull = builder.ins().icmp(IntCC::NotEqual, val, zero);
    let retain_block = builder.create_block();
    let cont_block = builder.create_block();
    builder
        .ins()
        .brif(is_nonnull, retain_block, &[], cont_block, &[]);

    builder.switch_to_block(retain_block);
    if codegen_cfg.inline_arc_fast_paths && (tag == runtime::TAG_OBJECT || tag == runtime::TAG_LIST)
    {
        let rc = builder.ins().load(I64, MemFlags::new(), val, 0);
        let next_rc = builder.ins().iadd_imm(rc, 1);
        builder.ins().store(MemFlags::new(), next_rc, val, 0);
    } else {
        let retain_ref = func_refs["talqor_arc_retain"];
        let tag_val = builder.ins().iconst(I64, tag);
        builder.ins().call(retain_ref, &[tag_val, val]);
    }
    builder.ins().jump(cont_block, &[]);

    builder.switch_to_block(cont_block);
}

fn emit_clif_release_if_nonnull(
    builder: &mut FunctionBuilder,
    func_refs: &HashMap<String, FuncRef>,
    tag: i64,
    val: Value,
    is_jit: bool,
    codegen_cfg: crate::CodegenRuntimeConfig,
) {
    let zero = builder.ins().iconst(I64, 0);
    let is_nonnull = builder.ins().icmp(IntCC::NotEqual, val, zero);
    let release_block = builder.create_block();
    let cont_block = builder.create_block();
    builder
        .ins()
        .brif(is_nonnull, release_block, &[], cont_block, &[]);

    builder.switch_to_block(release_block);
    let inline_fast_dec_spec = if !is_jit && codegen_cfg.inline_arc_fast_paths {
        if tag == runtime::TAG_OBJECT {
            Some((
                TALQOR_OBJ_VTABLE_PTR_OFFSET,
                runtime::HDR_VTABLE_FAST_DEC_MASK,
            ))
        } else if tag == runtime::TAG_LIST && codegen_cfg.inline_list_release {
            Some((
                TALQOR_LIST_FLAGS_OFFSET,
                runtime::LIST_FLAG_FAST_DEC_MASK as i64,
            ))
        } else {
            None
        }
    } else {
        None
    };

    if let Some((flags_offset, fast_mask)) = inline_fast_dec_spec {
        let rc = builder.ins().load(I64, MemFlags::new(), val, 0);
        let flags = builder.ins().load(I64, MemFlags::new(), val, flags_offset);
        let rc_gt_1 = builder.ins().icmp_imm(IntCC::SignedGreaterThan, rc, 1);
        let flags_masked = builder.ins().band_imm(flags, fast_mask);
        let is_acyclic_or_purple = builder.ins().icmp_imm(IntCC::NotEqual, flags_masked, 0);
        let can_fast_dec = builder.ins().band(rc_gt_1, is_acyclic_or_purple);

        let fast_dec_block = builder.create_block();
        let slow_rel_block = builder.create_block();
        builder
            .ins()
            .brif(can_fast_dec, fast_dec_block, &[], slow_rel_block, &[]);

        builder.switch_to_block(fast_dec_block);
        let next_rc = builder.ins().iadd_imm(rc, -1);
        builder.ins().store(MemFlags::new(), next_rc, val, 0);
        builder.ins().jump(cont_block, &[]);

        builder.switch_to_block(slow_rel_block);
        let release_ref = func_refs["talqor_arc_release"];
        let tag_val = builder.ins().iconst(I64, tag);
        builder.ins().call(release_ref, &[tag_val, val]);
        builder.ins().jump(cont_block, &[]);
    } else {
        let release_ref = func_refs["talqor_arc_release"];
        let tag_val = builder.ins().iconst(I64, tag);
        builder.ins().call(release_ref, &[tag_val, val]);
        builder.ins().jump(cont_block, &[]);
    }

    builder.switch_to_block(cont_block);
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

#[allow(clippy::too_many_arguments)]
fn emit_rvalue<M: Module>(
    builder: &mut FunctionBuilder,
    rvalue: &MirRValue,
    vars: &[Variable],
    func_refs: &HashMap<String, FuncRef>,
    type_meta_gvs: &HashMap<i64, GlobalValue>,
    stack_analysis: &StackStructAnalysis,
    stack_slots: &HashMap<u32, (StackSlot, u32)>,
    locals: &[MirLocal],
    module: &M,
    is_jit: bool,
    codegen_cfg: crate::CodegenRuntimeConfig,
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
            let sig_ref = builder.func.dfg.ext_funcs[*func_ref].signature;
            let expected_param_tys: Vec<Type> = builder.func.dfg.signatures[sig_ref]
                .params
                .iter()
                .map(|p| p.value_type)
                .collect();
            let arg_vals: Vec<Value> = args
                .iter()
                .enumerate()
                .map(|(idx, a)| {
                    if let Some(&expected_cl) = expected_param_tys.get(idx) {
                        load_operand_as(builder, a, vars, locals, expected_cl)
                    } else {
                        load_operand(builder, a, vars, locals)
                    }
                })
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
                builder,
                func,
                args,
                arg_types,
                ret_ty,
                vars,
                func_refs,
                type_meta_gvs,
                stack_analysis,
                stack_slots,
                locals,
                is_jit,
                codegen_cfg,
            ) {
                return value;
            }

            let func_ref = func_refs
                .get(func.as_str())
                .unwrap_or_else(|| panic!("undefined runtime function in codegen: {}", func));

            // Coerce args to the declared ABI signature types (falling back to arg_types)
            let sig_ref = builder.func.dfg.ext_funcs[*func_ref].signature;
            let expected_param_tys: Vec<Type> = builder.func.dfg.signatures[sig_ref]
                .params
                .iter()
                .map(|p| p.value_type)
                .collect();
            let arg_vals: Vec<Value> = args
                .iter()
                .enumerate()
                .map(|(idx, a)| {
                    let expected_cl = expected_param_tys
                        .get(idx)
                        .copied()
                        .or_else(|| arg_types.get(idx).map(ty_to_cl))
                        .unwrap_or(I64);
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
#[allow(clippy::too_many_arguments)]
fn emit_arc_cleanup(
    builder: &mut FunctionBuilder,
    variables: &[Variable],
    locals: &[MirLocal],
    func_refs: &std::collections::HashMap<String, cranelift_codegen::ir::FuncRef>,
    _num_params: usize,
    skip_local: Option<LocalId>,
    moved_locals: &std::collections::HashSet<LocalId>,
    mir: &MirModule,
    stack_analysis: &StackStructAnalysis,
    stack_slots: &HashMap<u32, (StackSlot, u32)>,
    is_jit: bool,
    codegen_cfg: crate::CodegenRuntimeConfig,
) {
    let Some(&release_ref) = func_refs.get("talqor_arc_release") else {
        return;
    };
    for (i, local) in locals.iter().enumerate() {
        let lid = i as LocalId;
        // Skip function parameters — caller is responsible for their lifetime
        // Skip the local being returned — caller takes ownership
        if skip_local == Some(lid) {
            continue;
        }
        // Skip temps whose pointer has been moved into a named local (ADR 0003 §5)
        if moved_locals.contains(&lid) {
            continue;
        }
        // Value-struct / stack-allocated struct addresses MUST NEVER be passed to talqor_arc_release(TAG_OBJECT, ptr)!
        if stack_analysis.stack_addr_locals.contains(&lid) {
            continue;
        }
        if i >= variables.len() {
            break;
        }
        let Some(tag) = arc_cleanup_tag(&local.ty) else {
            continue;
        };
        let ptr_val = builder.use_var(variables[i]);
        let inline_eligible = !is_jit
            && codegen_cfg.inline_arc_fast_paths
            && (tag == runtime::TAG_OBJECT
                || (tag == runtime::TAG_LIST && codegen_cfg.inline_list_release));
        if inline_eligible {
            emit_clif_release_if_nonnull(builder, func_refs, tag, ptr_val, false, codegen_cfg);
        } else {
            let tag_val = builder.ins().iconst(I64, tag);
            builder.ins().call(release_ref, &[tag_val, ptr_val]);
        }
    }

    // Release ARC-managed and dynamically-tagged fields inside stack-allocated value structs.
    for desc in &stack_analysis.slots {
        let Some(&(ss, slot_bytes)) = stack_slots.get(&desc.slot_id) else {
            continue;
        };
        let Some(layout) = mir.type_layout_by_id(desc.type_id) else {
            continue;
        };
        for (byte_offset, tag_or_dyn) in layout.arc_and_dynamic_slot_byte_offsets() {
            let byte_offset =
                i64::try_from(byte_offset).expect("valid stack struct slot byte offset");
            let is_dyn = tag_or_dyn == runtime::SLOT_TAG_DYNAMIC_PAYLOAD;
            if !is_dyn && !runtime::is_arc_tag(tag_or_dyn) {
                continue;
            }
            let inner_ptr = emit_clif_stack_load(builder, I64, ss, slot_bytes, byte_offset);
            let inline_slot_eligible = !is_jit
                && !is_dyn
                && codegen_cfg.inline_arc_fast_paths
                && (tag_or_dyn == runtime::TAG_OBJECT
                    || (tag_or_dyn == runtime::TAG_LIST && codegen_cfg.inline_list_release));
            if inline_slot_eligible {
                emit_clif_release_if_nonnull(
                    builder,
                    func_refs,
                    tag_or_dyn,
                    inner_ptr,
                    false,
                    codegen_cfg,
                );
                continue;
            }
            let zero = builder.ins().iconst(I64, 0);
            let is_nonnull = builder.ins().icmp(IntCC::NotEqual, inner_ptr, zero);
            let rel_block = builder.create_block();
            let next_block = builder.create_block();
            builder
                .ins()
                .brif(is_nonnull, rel_block, &[], next_block, &[]);

            builder.switch_to_block(rel_block);
            let tag_val = if is_dyn {
                emit_clif_stack_load(builder, I64, ss, slot_bytes, byte_offset + 8)
            } else {
                builder.ins().iconst(I64, tag_or_dyn)
            };
            builder.ins().call(release_ref, &[tag_val, inner_ptr]);
            builder.ins().jump(next_block, &[]);

            builder.switch_to_block(next_block);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scalar_cfg_module() -> MirModule {
        MirModule {
            externs: vec![],
            type_layouts: Default::default(),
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
        assert_eq!(
            backend_runtime_fast_path("talqor_intrinsic_obj_alloc_fixed"),
            Some(BackendRuntimeFastPath::ObjAllocFixed)
        );
        assert_eq!(
            backend_runtime_fast_path("talqor_intrinsic_struct_stack_alloc"),
            Some(BackendRuntimeFastPath::StructStackAlloc)
        );
        assert_eq!(
            backend_runtime_fast_path("talqor_intrinsic_mem_load_i64"),
            Some(BackendRuntimeFastPath::MemLoadI64)
        );
        assert_eq!(
            backend_runtime_fast_path("talqor_intrinsic_mem_load_f64"),
            Some(BackendRuntimeFastPath::MemLoadF64)
        );
        assert_eq!(
            backend_runtime_fast_path("talqor_intrinsic_mem_store_i64"),
            Some(BackendRuntimeFastPath::MemStoreI64)
        );
        assert_eq!(
            backend_runtime_fast_path("talqor_intrinsic_mem_store_f64"),
            Some(BackendRuntimeFastPath::MemStoreF64)
        );
        assert_eq!(
            backend_runtime_fast_path("talqor_intrinsic_obj_load_ptr"),
            Some(BackendRuntimeFastPath::ObjLoadPtr)
        );
        assert_eq!(
            backend_runtime_fast_path("talqor_intrinsic_obj_store_ptr"),
            Some(BackendRuntimeFastPath::ObjStorePtr)
        );
        assert_eq!(
            backend_runtime_fast_path("talqor_intrinsic_struct_box"),
            Some(BackendRuntimeFastPath::StructBox)
        );
        assert_eq!(
            backend_runtime_fast_path("talqor_intrinsic_struct_unbox"),
            Some(BackendRuntimeFastPath::StructUnbox)
        );
        assert_eq!(
            backend_runtime_fast_path(MirRuntimeIntrinsic::PtrOffset.runtime_name()),
            Some(BackendRuntimeFastPath::PtrOffset)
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
            type_layouts: Default::default(),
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
            assert!(ir.contains("call double @talqor_fmod(double "));
            assert!(!ir.contains("frem double"));
            assert!(ir.contains("fcmp une double"));
        }
    }

    #[test]
    fn stack_struct_analysis_and_cranelift_jit_inline_memory_intrinsics() {
        let analysis_fn = MirFunction {
            name: "analysis_probe".into(),
            sig: MirFuncSig {
                params: vec![],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "s0".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 1,
                    name: "s0_copy".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 2,
                    name: "tmp".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 3,
                    name: "s1_escaped".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 4,
                    name: "boxed".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 5,
                    name: "out".into(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(
                        3,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_struct_stack_alloc".into(),
                            args: vec![
                                MirOperand::ConstInt(1),
                                MirOperand::ConstInt(101),
                                MirOperand::ConstInt(8),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        0,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_struct_stack_alloc".into(),
                            args: vec![
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(100),
                                MirOperand::ConstInt(16),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(1, MirRValue::Use(MirOperand::Local(0))),
                    MirStmt::Assign(
                        2,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_mem_store_i64".into(),
                            args: vec![
                                MirOperand::Local(1),
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(42),
                                MirOperand::ConstInt(0),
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
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_struct_box".into(),
                            args: vec![MirOperand::Local(3), MirOperand::ConstInt(101)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        5,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_mem_load_i64".into(),
                            args: vec![
                                MirOperand::Local(1),
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(0),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                ],
                terminator: Some(MirTerminator::Return(MirOperand::Local(5))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: Default::default(),
        };

        let empty_mir = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![],
        };
        let analysis = StackStructAnalysis::analyze(&analysis_fn, &empty_mir);
        assert_eq!(
            analysis.slots,
            vec![
                StackStructSlotDesc {
                    slot_id: 0,
                    type_id: 100,
                    byte_size: 16,
                },
                StackStructSlotDesc {
                    slot_id: 1,
                    type_id: 101,
                    byte_size: 8,
                },
            ]
        );
        assert!(analysis.stack_addr_locals.contains(&0));
        assert!(analysis.stack_addr_locals.contains(&1));
        assert!(analysis.stack_addr_locals.contains(&3));
        assert!(!analysis.stack_addr_locals.contains(&4));
        assert_eq!(analysis.direct_slot_of(0), Some(0));
        assert_eq!(analysis.direct_slot_of(1), Some(0));
        assert_eq!(analysis.direct_slot_of(3), Some(1));
        assert!(!analysis.escaped_i64_slots.contains(&0));
        assert!(analysis.escaped_i64_slots.contains(&1));

        let jit_module = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![
                MirFunction {
                    name: "jit_stack_struct_roundtrip".into(),
                    sig: MirFuncSig {
                        params: vec![TyKind::Int64, TyKind::Float64, TyKind::Int64],
                        return_ty: TyKind::Int64,
                    },
                    locals: vec![
                        MirLocal {
                            id: 0,
                            name: "x".into(),
                            ty: TyKind::Int64,
                        },
                        MirLocal {
                            id: 1,
                            name: "y".into(),
                            ty: TyKind::Float64,
                        },
                        MirLocal {
                            id: 2,
                            name: "null_ptr".into(),
                            ty: TyKind::Int64,
                        },
                        MirLocal {
                            id: 3,
                            name: "s0".into(),
                            ty: TyKind::Int64,
                        },
                        MirLocal {
                            id: 4,
                            name: "s1".into(),
                            ty: TyKind::Int64,
                        },
                        MirLocal {
                            id: 5,
                            name: "tmp".into(),
                            ty: TyKind::Int64,
                        },
                        MirLocal {
                            id: 6,
                            name: "xs".into(),
                            ty: TyKind::list_of(TyKind::Int64),
                        },
                        MirLocal {
                            id: 7,
                            name: "xs_loaded".into(),
                            ty: TyKind::list_of(TyKind::Int64),
                        },
                        MirLocal {
                            id: 8,
                            name: "null_loaded".into(),
                            ty: TyKind::Int64,
                        },
                        MirLocal {
                            id: 9,
                            name: "x_out".into(),
                            ty: TyKind::Int64,
                        },
                        MirLocal {
                            id: 10,
                            name: "y_out".into(),
                            ty: TyKind::Float64,
                        },
                        MirLocal {
                            id: 11,
                            name: "y_ok".into(),
                            ty: TyKind::Bool,
                        },
                        MirLocal {
                            id: 12,
                            name: "sum".into(),
                            ty: TyKind::Int64,
                        },
                        MirLocal {
                            id: 13,
                            name: "res".into(),
                            ty: TyKind::Int64,
                        },
                    ],
                    blocks: vec![MirBlock {
                        id: 0,
                        stmts: vec![
                            MirStmt::Assign(
                                3,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_struct_stack_alloc".into(),
                                    args: vec![
                                        MirOperand::ConstInt(0),
                                        MirOperand::ConstInt(500),
                                        MirOperand::ConstInt(24),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                            MirStmt::Assign(4, MirRValue::Use(MirOperand::Local(3))),
                            MirStmt::Assign(
                                5,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_mem_store_i64".into(),
                                    args: vec![
                                        MirOperand::Local(3),
                                        MirOperand::ConstInt(0),
                                        MirOperand::Local(0),
                                        MirOperand::ConstInt(0),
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
                                5,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_mem_store_f64".into(),
                                    args: vec![
                                        MirOperand::Local(4),
                                        MirOperand::ConstInt(8),
                                        MirOperand::Local(1),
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
                                6,
                                MirRValue::RuntimeCall {
                                    func: "talqor_list_new".into(),
                                    args: vec![],
                                    arg_types: vec![],
                                    ret_ty: TyKind::list_of(TyKind::Int64),
                                },
                            ),
                            MirStmt::Assign(
                                5,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_obj_store_ptr".into(),
                                    args: vec![
                                        MirOperand::Local(3),
                                        MirOperand::ConstInt(16),
                                        MirOperand::ConstInt(runtime::TAG_LIST),
                                        MirOperand::Local(6),
                                        MirOperand::ConstInt(1),
                                        MirOperand::ConstInt(0),
                                    ],
                                    arg_types: vec![
                                        TyKind::Int64,
                                        TyKind::Int64,
                                        TyKind::Int64,
                                        TyKind::list_of(TyKind::Int64),
                                        TyKind::Int64,
                                        TyKind::Int64,
                                    ],
                                    ret_ty: TyKind::Void,
                                },
                            ),
                            MirStmt::Assign(
                                7,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_obj_load_ptr".into(),
                                    args: vec![
                                        MirOperand::Local(4),
                                        MirOperand::ConstInt(16),
                                        MirOperand::ConstInt(runtime::TAG_LIST),
                                        MirOperand::ConstInt(0),
                                    ],
                                    arg_types: vec![
                                        TyKind::Int64,
                                        TyKind::Int64,
                                        TyKind::Int64,
                                        TyKind::Int64,
                                    ],
                                    ret_ty: TyKind::list_of(TyKind::Int64),
                                },
                            ),
                            MirStmt::Assign(
                                5,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_obj_store_ptr".into(),
                                    args: vec![
                                        MirOperand::Local(3),
                                        MirOperand::ConstInt(16),
                                        MirOperand::ConstInt(runtime::TAG_LIST),
                                        MirOperand::ConstInt(0),
                                        MirOperand::ConstInt(0),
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
                                8,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_mem_load_i64".into(),
                                    args: vec![
                                        MirOperand::Local(2),
                                        MirOperand::ConstInt(24),
                                        MirOperand::ConstInt(2),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                            MirStmt::Assign(
                                9,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_mem_load_i64".into(),
                                    args: vec![
                                        MirOperand::Local(4),
                                        MirOperand::ConstInt(0),
                                        MirOperand::ConstInt(0),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                            MirStmt::Assign(
                                10,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_mem_load_f64".into(),
                                    args: vec![
                                        MirOperand::Local(3),
                                        MirOperand::ConstInt(8),
                                        MirOperand::ConstInt(0),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Float64,
                                },
                            ),
                            MirStmt::Assign(
                                11,
                                MirRValue::BinaryOp(
                                    BinaryOp::Eq,
                                    MirOperand::Local(10),
                                    MirOperand::Local(1),
                                    TyKind::Bool,
                                ),
                            ),
                            MirStmt::Assign(
                                12,
                                MirRValue::BinaryOp(
                                    BinaryOp::Add,
                                    MirOperand::Local(9),
                                    MirOperand::Local(8),
                                    TyKind::Int64,
                                ),
                            ),
                            MirStmt::Assign(
                                13,
                                MirRValue::BinaryOp(
                                    BinaryOp::Mul,
                                    MirOperand::Local(12),
                                    MirOperand::Local(11),
                                    TyKind::Int64,
                                ),
                            ),
                        ],
                        terminator: Some(MirTerminator::Return(MirOperand::Local(13))),
                    }],
                    is_closure_body: false,
                    is_async_resume: false,
                    moved_locals: Default::default(),
                },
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
        jit.compile_and_run(&jit_module).unwrap();
        let fid = jit.inner.compiled_funcs["jit_stack_struct_roundtrip"];
        let fptr = jit.inner.module.get_finalized_function(fid);
        let roundtrip: extern "C" fn(i64, f64, i64) -> i64 =
            unsafe { std::mem::transmute(fptr) };

        runtime::talqor_clear_exception();
        assert_eq!(roundtrip(17, 2.5, 0), 17);
        assert_eq!(runtime::talqor_has_exception(), 1);
        runtime::talqor_clear_exception();
    }

    #[test]
    fn ptr_offset_marks_stack_slot_escaped_and_inlines_in_cranelift_jit() {
        let fn_def = MirFunction {
            name: "jit_ptr_offset_inner_struct".into(),
            sig: MirFuncSig {
                params: vec![TyKind::Int64],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "val".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 1,
                    name: "outer_slot".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 2,
                    name: "inner_ptr".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 3,
                    name: "tmp".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 4,
                    name: "loaded".into(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(
                        1,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_struct_stack_alloc".into(),
                            args: vec![
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(900),
                                MirOperand::ConstInt(24),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        2,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_ptr_offset".into(),
                            args: vec![MirOperand::Local(1), MirOperand::ConstInt(8)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        3,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_mem_store_i64".into(),
                            args: vec![
                                MirOperand::Local(2),
                                MirOperand::ConstInt(8),
                                MirOperand::Local(0),
                                MirOperand::ConstInt(0),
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
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_mem_load_i64".into(),
                            args: vec![
                                MirOperand::Local(1),
                                MirOperand::ConstInt(16),
                                MirOperand::ConstInt(0),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                ],
                terminator: Some(MirTerminator::Return(MirOperand::Local(4))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: Default::default(),
        };

        let mir = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![
                fn_def.clone(),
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

        let analysis = StackStructAnalysis::analyze(&fn_def, &mir);
        assert!(analysis.escaped_i64_slots.contains(&0));

        let mut jit = JitCompiler::new().unwrap();
        jit.compile_and_run(&mir).unwrap();
        let fid = jit.inner.compiled_funcs["jit_ptr_offset_inner_struct"];
        let fptr = jit.inner.module.get_finalized_function(fid);
        let run_fn: extern "C" fn(i64) -> i64 = unsafe { std::mem::transmute(fptr) };
        assert_eq!(run_fn(123456), 123456);
    }

    #[test]
    fn typed_list_fast_path_dispatch_recognizes_all_6_intrinsics_and_excludes_stack_struct_access()
    {
        assert_eq!(TALQOR_CONTAINER_LEN_OFFSET, 8);
        assert_eq!(TALQOR_LIST_DATA_PTR_OFFSET, 16);
        assert_eq!(TALQOR_LIST_CAP_OFFSET, 24);

        let cases = [
            (
                MirRuntimeIntrinsic::TypedListLoadI64.runtime_name(),
                BackendRuntimeFastPath::TypedListLoadI64,
            ),
            (
                MirRuntimeIntrinsic::TypedListLoadF64.runtime_name(),
                BackendRuntimeFastPath::TypedListLoadF64,
            ),
            (
                MirRuntimeIntrinsic::TypedListLoadPtr.runtime_name(),
                BackendRuntimeFastPath::TypedListLoadPtr,
            ),
            (
                MirRuntimeIntrinsic::TypedListStoreI64.runtime_name(),
                BackendRuntimeFastPath::TypedListStoreI64,
            ),
            (
                MirRuntimeIntrinsic::TypedListStoreF64.runtime_name(),
                BackendRuntimeFastPath::TypedListStoreF64,
            ),
            (
                MirRuntimeIntrinsic::TypedListStorePtr.runtime_name(),
                BackendRuntimeFastPath::TypedListStorePtr,
            ),
        ];

        for (name, expected) in cases {
            assert_eq!(backend_runtime_fast_path(name), Some(expected));
        }

        let load_args = [
            MirOperand::Local(0),
            MirOperand::Local(1),
            MirOperand::ConstInt(0),
        ];
        assert!(is_inline_typed_list_access(
            BackendRuntimeFastPath::TypedListLoadI64,
            &load_args,
            &[TyKind::list_of(TyKind::Int64), TyKind::Int64, TyKind::Int64],
            &TyKind::Int64,
        ));
        assert!(is_inline_typed_list_access(
            BackendRuntimeFastPath::TypedListLoadI64,
            &load_args,
            &[TyKind::list_of(TyKind::Bool), TyKind::Int64, TyKind::Int64],
            &TyKind::Bool,
        ));
        assert!(is_inline_typed_list_access(
            BackendRuntimeFastPath::TypedListLoadF64,
            &load_args,
            &[
                TyKind::list_of(TyKind::Float64),
                TyKind::Int64,
                TyKind::Int64
            ],
            &TyKind::Float64,
        ));
        assert!(!is_inline_typed_list_access(
            BackendRuntimeFastPath::TypedListLoadI64,
            &[
                MirOperand::Local(0),
                MirOperand::Local(1),
                MirOperand::Local(2),
            ],
            &[TyKind::list_of(TyKind::Int64), TyKind::Int64, TyKind::Int64],
            &TyKind::Int64,
        ));

        let load_ptr_args = [
            MirOperand::Local(0),
            MirOperand::Local(1),
            MirOperand::ConstInt(runtime::TAG_OBJECT),
            MirOperand::ConstInt(2),
        ];
        let node_ty = TyKind::Class("Node".into());
        assert!(is_inline_typed_list_access(
            BackendRuntimeFastPath::TypedListLoadPtr,
            &load_ptr_args,
            &[
                TyKind::list_of(node_ty.clone()),
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64
            ],
            &node_ty,
        ));

        let store_i64_args = [
            MirOperand::Local(0),
            MirOperand::Local(1),
            MirOperand::Local(2),
            MirOperand::ConstInt(1),
        ];
        assert!(is_inline_typed_list_access(
            BackendRuntimeFastPath::TypedListStoreI64,
            &store_i64_args,
            &[
                TyKind::list_of(TyKind::Bool),
                TyKind::Int64,
                TyKind::Bool,
                TyKind::Int64
            ],
            &TyKind::Void,
        ));
        assert!(is_inline_typed_list_access(
            BackendRuntimeFastPath::TypedListStoreF64,
            &store_i64_args,
            &[
                TyKind::list_of(TyKind::Float64),
                TyKind::Int64,
                TyKind::Float64,
                TyKind::Int64
            ],
            &TyKind::Void,
        ));

        let store_ptr_args = [
            MirOperand::Local(0),
            MirOperand::Local(1),
            MirOperand::ConstInt(runtime::TAG_OBJECT),
            MirOperand::Local(2),
            MirOperand::ConstInt(0),
            MirOperand::ConstInt(2),
        ];
        assert!(is_inline_typed_list_access(
            BackendRuntimeFastPath::TypedListStorePtr,
            &store_ptr_args,
            &[
                TyKind::list_of(node_ty.clone()),
                TyKind::Int64,
                TyKind::Int64,
                node_ty.clone(),
                TyKind::Int64,
                TyKind::Int64
            ],
            &TyKind::Void,
        ));

        // TypedList* MUST NOT be treated as stack-allocated value-struct direct-slot accesses.
        assert!(!is_inline_direct_slot_base_access(
            MirRuntimeIntrinsic::TypedListLoadI64.runtime_name(),
            &load_args,
            &[TyKind::Int64, TyKind::Int64, TyKind::Int64],
            &TyKind::Int64,
        ));
        assert!(!is_inline_direct_slot_base_access(
            MirRuntimeIntrinsic::TypedListLoadPtr.runtime_name(),
            &load_ptr_args,
            &[TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
            &TyKind::Int64,
        ));
        assert!(!is_inline_direct_slot_base_access(
            MirRuntimeIntrinsic::TypedListStoreI64.runtime_name(),
            &store_i64_args,
            &[TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
            &TyKind::Void,
        ));
        assert!(!is_inline_direct_slot_base_access(
            MirRuntimeIntrinsic::TypedListStorePtr.runtime_name(),
            &store_ptr_args,
            &[
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64
            ],
            &TyKind::Void,
        ));
    }

    #[allow(dead_code)]
    #[repr(C)]
    struct MockTypedListHeader {
        ref_count: i64,
        len: i64,
        data_ptr: *mut u8,
        cap: i64,
        elem_kind: i64,
        flags: u64,
        header_alloc_bytes: u32,
        _reserved: u32,
    }

    fn build_typed_list_3_tier_mir_module() -> MirModule {
        let mk_load_fn = |name: &str,
                          callee: &str,
                          list_ty: TyKind,
                          ret_ty: TyKind,
                          ptr_tag: Option<i64>,
                          check_mode: i64|
         -> MirFunction {
            let (args, arg_types) = if let Some(tag) = ptr_tag {
                (
                    vec![
                        MirOperand::Local(0),
                        MirOperand::Local(1),
                        MirOperand::ConstInt(tag),
                        MirOperand::ConstInt(check_mode),
                    ],
                    vec![list_ty, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                )
            } else {
                (
                    vec![
                        MirOperand::Local(0),
                        MirOperand::Local(1),
                        MirOperand::ConstInt(check_mode),
                    ],
                    vec![list_ty, TyKind::Int64, TyKind::Int64],
                )
            };
            let local_ret_ty = if ret_ty == TyKind::Float64 {
                TyKind::Float64
            } else if ret_ty == TyKind::Bool {
                TyKind::Bool
            } else {
                TyKind::Int64
            };
            MirFunction {
                name: name.into(),
                sig: MirFuncSig {
                    params: vec![TyKind::Int64, TyKind::Int64],
                    return_ty: local_ret_ty.clone(),
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "list".into(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 1,
                        name: "idx".into(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 2,
                        name: "out".into(),
                        ty: local_ret_ty,
                    },
                ],
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: vec![MirStmt::Assign(
                        2,
                        MirRValue::RuntimeCall {
                            func: callee.into(),
                            args,
                            arg_types,
                            ret_ty,
                        },
                    )],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(2))),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: Default::default(),
            }
        };

        let mk_store_fn = |name: &str,
                           callee: &str,
                           list_ty: TyKind,
                           val_ty: TyKind,
                           ptr_opts: Option<(i64, i64)>,
                           check_mode: i64|
         -> MirFunction {
            let param_val_ty = if val_ty == TyKind::Float64 {
                TyKind::Float64
            } else if val_ty == TyKind::Bool {
                TyKind::Bool
            } else {
                TyKind::Int64
            };
            let (args, arg_types) = if let Some((tag, retain_new)) = ptr_opts {
                (
                    vec![
                        MirOperand::Local(0),
                        MirOperand::Local(1),
                        MirOperand::ConstInt(tag),
                        MirOperand::Local(2),
                        MirOperand::ConstInt(retain_new),
                        MirOperand::ConstInt(check_mode),
                    ],
                    vec![
                        list_ty,
                        TyKind::Int64,
                        TyKind::Int64,
                        val_ty,
                        TyKind::Int64,
                        TyKind::Int64,
                    ],
                )
            } else {
                (
                    vec![
                        MirOperand::Local(0),
                        MirOperand::Local(1),
                        MirOperand::Local(2),
                        MirOperand::ConstInt(check_mode),
                    ],
                    vec![list_ty, TyKind::Int64, val_ty, TyKind::Int64],
                )
            };
            MirFunction {
                name: name.into(),
                sig: MirFuncSig {
                    params: vec![TyKind::Int64, TyKind::Int64, param_val_ty.clone()],
                    return_ty: TyKind::Int64,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "list".into(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 1,
                        name: "idx".into(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 2,
                        name: "val".into(),
                        ty: param_val_ty,
                    },
                    MirLocal {
                        id: 3,
                        name: "tmp".into(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: vec![MirStmt::Assign(
                        3,
                        MirRValue::RuntimeCall {
                            func: callee.into(),
                            args,
                            arg_types,
                            ret_ty: TyKind::Void,
                        },
                    )],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(3))),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: Default::default(),
            }
        };

        let int_list = TyKind::list_of(TyKind::Int64);
        let float_list = TyKind::list_of(TyKind::Float64);
        let bool_list = TyKind::list_of(TyKind::Bool);
        let node_ty = TyKind::Class("Node".into());
        let node_list = TyKind::list_of(node_ty.clone());

        MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![
                mk_store_fn(
                    "tlist_i64_store_m0",
                    MirRuntimeIntrinsic::TypedListStoreI64.runtime_name(),
                    int_list.clone(),
                    TyKind::Int64,
                    None,
                    0,
                ),
                mk_load_fn(
                    "tlist_i64_load_m0",
                    MirRuntimeIntrinsic::TypedListLoadI64.runtime_name(),
                    int_list.clone(),
                    TyKind::Int64,
                    None,
                    0,
                ),
                mk_store_fn(
                    "tlist_i64_store_m1",
                    MirRuntimeIntrinsic::TypedListStoreI64.runtime_name(),
                    int_list.clone(),
                    TyKind::Int64,
                    None,
                    1,
                ),
                mk_load_fn(
                    "tlist_i64_load_m1",
                    MirRuntimeIntrinsic::TypedListLoadI64.runtime_name(),
                    int_list.clone(),
                    TyKind::Int64,
                    None,
                    1,
                ),
                mk_store_fn(
                    "tlist_i64_store_m2",
                    MirRuntimeIntrinsic::TypedListStoreI64.runtime_name(),
                    int_list.clone(),
                    TyKind::Int64,
                    None,
                    2,
                ),
                mk_load_fn(
                    "tlist_i64_load_m2",
                    MirRuntimeIntrinsic::TypedListLoadI64.runtime_name(),
                    int_list,
                    TyKind::Int64,
                    None,
                    2,
                ),
                mk_store_fn(
                    "tlist_f64_store_m0",
                    MirRuntimeIntrinsic::TypedListStoreF64.runtime_name(),
                    float_list.clone(),
                    TyKind::Float64,
                    None,
                    0,
                ),
                mk_load_fn(
                    "tlist_f64_load_m0",
                    MirRuntimeIntrinsic::TypedListLoadF64.runtime_name(),
                    float_list.clone(),
                    TyKind::Float64,
                    None,
                    0,
                ),
                mk_store_fn(
                    "tlist_f64_store_m1",
                    MirRuntimeIntrinsic::TypedListStoreF64.runtime_name(),
                    float_list.clone(),
                    TyKind::Float64,
                    None,
                    1,
                ),
                mk_load_fn(
                    "tlist_f64_load_m1",
                    MirRuntimeIntrinsic::TypedListLoadF64.runtime_name(),
                    float_list.clone(),
                    TyKind::Float64,
                    None,
                    1,
                ),
                mk_store_fn(
                    "tlist_f64_store_m2",
                    MirRuntimeIntrinsic::TypedListStoreF64.runtime_name(),
                    float_list.clone(),
                    TyKind::Float64,
                    None,
                    2,
                ),
                mk_load_fn(
                    "tlist_f64_load_m2",
                    MirRuntimeIntrinsic::TypedListLoadF64.runtime_name(),
                    float_list,
                    TyKind::Float64,
                    None,
                    2,
                ),
                mk_store_fn(
                    "tlist_bool_store_m1",
                    MirRuntimeIntrinsic::TypedListStoreI64.runtime_name(),
                    bool_list.clone(),
                    TyKind::Bool,
                    None,
                    1,
                ),
                mk_load_fn(
                    "tlist_bool_load_m2",
                    MirRuntimeIntrinsic::TypedListLoadI64.runtime_name(),
                    bool_list,
                    TyKind::Bool,
                    None,
                    2,
                ),
                mk_store_fn(
                    "tlist_ptr_store_borrowed",
                    MirRuntimeIntrinsic::TypedListStorePtr.runtime_name(),
                    node_list.clone(),
                    node_ty.clone(),
                    Some((runtime::TAG_OBJECT, 1)),
                    1,
                ),
                mk_store_fn(
                    "tlist_ptr_store_moved_m1",
                    MirRuntimeIntrinsic::TypedListStorePtr.runtime_name(),
                    node_list.clone(),
                    node_ty.clone(),
                    Some((runtime::TAG_OBJECT, 0)),
                    1,
                ),
                mk_store_fn(
                    "tlist_ptr_store_moved_m2",
                    MirRuntimeIntrinsic::TypedListStorePtr.runtime_name(),
                    node_list.clone(),
                    node_ty.clone(),
                    Some((runtime::TAG_OBJECT, 0)),
                    2,
                ),
                mk_load_fn(
                    "tlist_ptr_load_m0",
                    MirRuntimeIntrinsic::TypedListLoadPtr.runtime_name(),
                    node_list.clone(),
                    node_ty.clone(),
                    Some(runtime::TAG_OBJECT),
                    0,
                ),
                mk_load_fn(
                    "tlist_ptr_load_m2",
                    MirRuntimeIntrinsic::TypedListLoadPtr.runtime_name(),
                    node_list,
                    node_ty,
                    Some(runtime::TAG_OBJECT),
                    2,
                ),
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
        }
    }

    #[test]
    fn typed_list_3_tier_jit_execution_and_dual_backend_aot_ir_parity() {
        let mir = build_typed_list_3_tier_mir_module();

        let mut jit = JitCompiler::new().unwrap();
        jit.compile_and_run(&mir).unwrap();
        let fn_ptr = |name: &str| -> *const u8 {
            let fid = jit.inner.compiled_funcs[name];
            jit.inner.module.get_finalized_function(fid)
        };

        // 1. list[int] across check_mode = 0, 1, 2
        let i64_store_m0: extern "C" fn(i64, i64, i64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("tlist_i64_store_m0")) };
        let i64_load_m0: extern "C" fn(i64, i64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("tlist_i64_load_m0")) };
        let i64_store_m1: extern "C" fn(i64, i64, i64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("tlist_i64_store_m1")) };
        let i64_load_m1: extern "C" fn(i64, i64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("tlist_i64_load_m1")) };
        let i64_store_m2: extern "C" fn(i64, i64, i64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("tlist_i64_store_m2")) };
        let i64_load_m2: extern "C" fn(i64, i64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("tlist_i64_load_m2")) };

        let mut int_buf = [10_i64, 20, 30, 40];
        let int_hdr = MockTypedListHeader {
            ref_count: 1,
            len: 4,
            data_ptr: int_buf.as_mut_ptr() as *mut u8,
            cap: 4,
            elem_kind: runtime::TAG_INT,
            flags: 0,
            header_alloc_bytes: 56,
            _reserved: 0,
        };
        let int_list_ptr = (&int_hdr as *const MockTypedListHeader) as i64;

        i64_store_m0(int_list_ptr, 2, -9876543210);
        assert_eq!(i64_load_m0(int_list_ptr, 2), -9876543210);
        assert_eq!(i64_load_m1(int_list_ptr, -1), 40);
        assert_eq!(i64_load_m1(int_list_ptr, -4), 10);
        assert_eq!(i64_load_m1(int_list_ptr, 4), 0);
        assert_eq!(i64_load_m1(int_list_ptr, -5), 0);
        assert_eq!(i64_load_m1(int_list_ptr, i64::MIN), 0);
        i64_store_m1(int_list_ptr, -1, 777);
        i64_store_m1(int_list_ptr, 99, 111);
        i64_store_m1(int_list_ptr, -99, 222);
        assert_eq!(i64_load_m2(int_list_ptr, 3), 777);
        assert_eq!(i64_load_m2(0, 0), 0);
        i64_store_m2(0, 0, 555);
        i64_store_m2(int_list_ptr, -4, 999);
        assert_eq!(int_buf, [999, 20, -9876543210, 777]);

        // 2. list[float] across check_mode = 0, 1, 2 (direct double load/store, zero bitcasts)
        let f64_store_m0: extern "C" fn(i64, i64, f64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("tlist_f64_store_m0")) };
        let f64_load_m0: extern "C" fn(i64, i64) -> f64 =
            unsafe { std::mem::transmute(fn_ptr("tlist_f64_load_m0")) };
        let f64_store_m1: extern "C" fn(i64, i64, f64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("tlist_f64_store_m1")) };
        let f64_load_m1: extern "C" fn(i64, i64) -> f64 =
            unsafe { std::mem::transmute(fn_ptr("tlist_f64_load_m1")) };
        let f64_store_m2: extern "C" fn(i64, i64, f64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("tlist_f64_store_m2")) };
        let f64_load_m2: extern "C" fn(i64, i64) -> f64 =
            unsafe { std::mem::transmute(fn_ptr("tlist_f64_load_m2")) };

        let mut float_buf = [1.25_f64, -0.0, 3.5];
        let float_hdr = MockTypedListHeader {
            ref_count: 1,
            len: 3,
            data_ptr: float_buf.as_mut_ptr() as *mut u8,
            cap: 3,
            elem_kind: runtime::TAG_FLOAT,
            flags: 0,
            header_alloc_bytes: 56,
            _reserved: 0,
        };
        let float_list_ptr = (&float_hdr as *const MockTypedListHeader) as i64;

        assert_eq!(f64_load_m0(float_list_ptr, 1).to_bits(), (-0.0_f64).to_bits());
        f64_store_m0(float_list_ptr, 0, std::f64::consts::PI);
        assert_eq!(f64_load_m0(float_list_ptr, 0), std::f64::consts::PI);
        f64_store_m1(float_list_ptr, -1, 42.5);
        f64_store_m1(float_list_ptr, 3, 99.0);
        assert_eq!(f64_load_m1(float_list_ptr, 2), 42.5);
        assert_eq!(f64_load_m1(float_list_ptr, 3), 0.0);
        assert_eq!(f64_load_m2(0, 0), 0.0);
        f64_store_m2(0, 0, 12.0);
        f64_store_m2(float_list_ptr, -2, 8.75);
        assert_eq!(float_buf[1], 8.75);

        // 3. list[bool]
        let bool_store_m1: extern "C" fn(i64, i64, i64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("tlist_bool_store_m1")) };
        let bool_load_m2: extern "C" fn(i64, i64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("tlist_bool_load_m2")) };

        let mut bool_buf = [1_i64, 0, 1];
        let bool_hdr = MockTypedListHeader {
            ref_count: 1,
            len: 3,
            data_ptr: bool_buf.as_mut_ptr() as *mut u8,
            cap: 3,
            elem_kind: runtime::TAG_BOOL,
            flags: 0,
            header_alloc_bytes: 56,
            _reserved: 0,
        };
        let bool_list_ptr = (&bool_hdr as *const MockTypedListHeader) as i64;

        bool_store_m1(bool_list_ptr, -2, 1);
        bool_store_m1(bool_list_ptr, 5, 1);
        assert_eq!(bool_load_m2(bool_list_ptr, 1), 1);
        assert_eq!(bool_load_m2(bool_list_ptr, 5), 0);
        assert_eq!(bool_load_m2(0, 0), 0);

        // 4. list[Class] ARC ownership: inline retain, retain-before-release self-assign, & cold oob_drop
        let ptr_store_borrowed: extern "C" fn(i64, i64, i64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("tlist_ptr_store_borrowed")) };
        let ptr_store_moved_m1: extern "C" fn(i64, i64, i64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("tlist_ptr_store_moved_m1")) };
        let ptr_store_moved_m2: extern "C" fn(i64, i64, i64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("tlist_ptr_store_moved_m2")) };
        let ptr_load_m0: extern "C" fn(i64, i64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("tlist_ptr_load_m0")) };
        let ptr_load_m2: extern "C" fn(i64, i64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("tlist_ptr_load_m2")) };

        let read_rc = |obj_ptr: i64| -> i64 { unsafe { *(obj_ptr as *const i64) } };

        let obj_a = runtime::talqor_obj_new(901, 1);
        let obj_b = runtime::talqor_obj_new(901, 1);
        assert_eq!(read_rc(obj_a), 1);
        assert_eq!(read_rc(obj_b), 1);

        let mut ptr_buf = [0_i64, 0];
        let ptr_hdr = MockTypedListHeader {
            ref_count: 1,
            len: 2,
            data_ptr: ptr_buf.as_mut_ptr() as *mut u8,
            cap: 2,
            elem_kind: runtime::TAG_OBJECT,
            flags: 0,
            header_alloc_bytes: 56,
            _reserved: 0,
        };
        let ptr_list_ptr = (&ptr_hdr as *const MockTypedListHeader) as i64;

        // Borrowed store retains obj_a (rc 1 -> 2); dropping caller ref leaves list as sole owner (rc == 1).
        ptr_store_borrowed(ptr_list_ptr, 0, obj_a);
        assert_eq!(read_rc(obj_a), 2);
        runtime::talqor_arc_release(runtime::TAG_OBJECT, obj_a);
        assert_eq!(read_rc(obj_a), 1);

        // Self-assignment xs[0] = xs[0] with rc == 1 MUST retain before release (zero UAF!).
        ptr_store_borrowed(ptr_list_ptr, 0, obj_a);
        assert_eq!(ptr_buf[0], obj_a);
        assert_eq!(read_rc(obj_a), 1);

        // LoadPtr increments rc inline (1 -> 2), OOB & null return 0 without retaining.
        let loaded_a = ptr_load_m0(ptr_list_ptr, 0);
        assert_eq!(loaded_a, obj_a);
        assert_eq!(read_rc(obj_a), 2);
        runtime::talqor_arc_release(runtime::TAG_OBJECT, loaded_a);
        assert_eq!(read_rc(obj_a), 1);
        assert_eq!(ptr_load_m2(ptr_list_ptr, 9), 0);
        assert_eq!(ptr_load_m2(0, 0), 0);

        // Moved store (retain_new == 0) in-bounds transfers ownership of obj_b and releases old obj_a!
        runtime::talqor_arc_retain(runtime::TAG_OBJECT, obj_a); // observer ref (rc 1 -> 2)
        ptr_store_moved_m1(ptr_list_ptr, 0, obj_b);
        assert_eq!(ptr_buf[0], obj_b);
        assert_eq!(read_rc(obj_b), 1);
        assert_eq!(read_rc(obj_a), 1);
        runtime::talqor_arc_release(runtime::TAG_OBJECT, obj_a);

        // Moved store (retain_new == 0) on OOB (check_mode = 1 & 2) and null list (check_mode = 2)
        // MUST release moved pointer in cold oob_drop block so zero leaks occur!
        let moved_oob = runtime::talqor_obj_new(901, 1);
        runtime::talqor_arc_retain(runtime::TAG_OBJECT, moved_oob); // observer ref (rc == 2)
        ptr_store_moved_m1(ptr_list_ptr, 50, moved_oob);
        assert_eq!(read_rc(moved_oob), 1);

        runtime::talqor_arc_retain(runtime::TAG_OBJECT, moved_oob); // rc == 2
        ptr_store_moved_m2(0, 0, moved_oob);
        assert_eq!(read_rc(moved_oob), 1);

        runtime::talqor_arc_retain(runtime::TAG_OBJECT, moved_oob); // rc == 2
        ptr_store_moved_m2(ptr_list_ptr, -50, moved_oob);
        assert_eq!(read_rc(moved_oob), 1);

        runtime::talqor_arc_release(runtime::TAG_OBJECT, moved_oob);
        runtime::talqor_arc_release(runtime::TAG_OBJECT, ptr_buf[0]);

        // 5. Dual-backend Cranelift AOT + LLVM IR verification & AOT object emission on the same MIR
        let nonce = std::process::id();
        let clif_obj = std::env::temp_dir().join(format!("talqor-m2b-{nonce}-clif.o"));
        AotCompiler::new()
            .unwrap()
            .compile_to_object(&mir, &clif_obj)
            .unwrap();
        assert!(std::fs::metadata(&clif_obj).unwrap().len() > 0);
        let _ = std::fs::remove_file(&clif_obj);

        #[cfg(feature = "llvm")]
        {
            let ctx = inkwell::context::Context::create();
            let llvm_mod = llvm::lower_module_in_context(&ctx, &mir).unwrap();
            let ir = llvm_mod.print_to_string().to_string();
            assert!(ir.contains("!\"Talqor TBAA\""));
            assert!(ir.contains("!\"talqor_list_hdr\""));
            assert!(ir.contains("!\"talqor_list_data\""));
            assert!(ir.contains("!\"talqor_arc_rc\""));
            assert!(!ir.contains("call i64 @talqor_intrinsic_typed_list_"));
            assert!(!ir.contains("call double @talqor_intrinsic_typed_list_"));
            assert!(!ir.contains("call void @talqor_intrinsic_typed_list_"));

            let llvm_obj = std::env::temp_dir().join(format!("talqor-m2b-{nonce}-llvm.o"));
            LlvmCompiler::compile_to_object(&mir, &llvm_obj, &crate::LlvmCodegenOptions::default())
                .unwrap();
            assert!(std::fs::metadata(&llvm_obj).unwrap().len() > 0);
            let _ = std::fs::remove_file(&llvm_obj);
        }
    }

    #[test]
    fn typed_list_end_to_end_source_cranelift_jit_and_llvm_aot_parity() {
        let src = r#"
class Node {
    val: int

    fn _init(v: int) {
        self.val = v
    }
}

fn exercise_all_typed_lists() -> int {
    let ints: list[int] = [10, 20, 30]
    ints[1] = ints[0] + ints[-1]

    let floats: list[float] = [1.5, 2.5, 3.5]
    floats[0] = floats[1] + floats[2]

    let flags: list[bool] = [true, false, true]
    flags[1] = flags[0] and flags[2]

    let nodes: list[Node] = [Node(7), Node(9)]
    nodes[0] = nodes[0]
    nodes[1] = Node(35)

    if flags[1] and floats[0] == 6.0 {
        return ints[1] + nodes[0].val + nodes[1].val
    }
    return 0
}
"#;

        let (mir, _) = crate::lower_source_to_mir(
            src,
            None,
            crate::hir::ModuleResolutionContext::new(None),
            crate::CompilationOptions::build_defaults(),
        )
        .unwrap();

        let mut jit = JitCompiler::new().unwrap();
        jit.compile_and_run(&mir).unwrap();
        let fid = jit.inner.compiled_funcs["exercise_all_typed_lists"];
        let fptr = jit.inner.module.get_finalized_function(fid);
        let run_fn: extern "C" fn() -> i64 = unsafe { std::mem::transmute(fptr) };
        assert_eq!(run_fn(), 82);

        let nonce = std::process::id();
        let clif_obj = std::env::temp_dir().join(format!("talqor-m2b-e2e-{nonce}-clif.o"));
        AotCompiler::new()
            .unwrap()
            .compile_to_object(&mir, &clif_obj)
            .unwrap();
        assert!(std::fs::metadata(&clif_obj).unwrap().len() > 0);
        let _ = std::fs::remove_file(&clif_obj);

        #[cfg(feature = "llvm")]
        {
            let ctx = inkwell::context::Context::create();
            let llvm_mod = llvm::lower_module_in_context(&ctx, &mir).unwrap();
            let ir = llvm_mod.print_to_string().to_string();
            assert!(ir.contains("!tbaa !"));

            let llvm_obj = std::env::temp_dir().join(format!("talqor-m2b-e2e-{nonce}-llvm.o"));
            LlvmCompiler::compile_to_object(&mir, &llvm_obj, &crate::LlvmCodegenOptions::default())
                .unwrap();
            assert!(std::fs::metadata(&llvm_obj).unwrap().len() > 0);
            let _ = std::fs::remove_file(&llvm_obj);
        }
    }

    #[test]
    fn cranelift_declares_milestone_2c_runtime_symbols_with_exact_abi_signatures() {
        let expected: &[(&str, &[Type], &[Type])] = &[
            ("talqor_module_const_set", &[I64, I64, I64], &[]),
            ("talqor_module_const_get", &[I64], &[I64]),
            ("talqor_module_const_get_tag", &[I64], &[I64]),
            ("talqor_str_byte_len", &[I64], &[I64]),
            ("talqor_str_byte_at", &[I64, I64], &[I64]),
            ("talqor_str_byte_slice", &[I64, I64, I64], &[I64]),
            ("talqor_str_byte_slice_checked", &[I64, I64, I64], &[I64]),
            ("talqor_str_char_at", &[I64, I64], &[I64]),
            ("talqor_set_any_arg_tag", &[I64, I64], &[]),
            ("talqor_take_any_arg_tag", &[I64], &[I64]),
            ("talqor_set_any_ret_tag", &[I64], &[]),
            ("talqor_take_any_ret_tag", &[], &[I64]),
        ];

        let mut aot = AotCompiler::new().unwrap();
        aot.inner.declare_runtime_functions().unwrap();
        let mut aot_ctx = aot.inner.module.make_context();
        for &(name, exp_params, exp_rets) in expected {
            let fid = *aot
                .inner
                .runtime_funcs
                .get(name)
                .unwrap_or_else(|| panic!("missing Cranelift AOT declaration for {}", name));
            let fref = aot
                .inner
                .module
                .declare_func_in_func(fid, &mut aot_ctx.func);
            let sig_ref = aot_ctx.func.dfg.ext_funcs[fref].signature;
            let sig = &aot_ctx.func.dfg.signatures[sig_ref];
            let actual_params: Vec<Type> = sig.params.iter().map(|p| p.value_type).collect();
            let actual_rets: Vec<Type> = sig.returns.iter().map(|r| r.value_type).collect();
            assert_eq!(
                actual_params.as_slice(),
                exp_params,
                "Cranelift AOT param mismatch for {}",
                name
            );
            assert_eq!(
                actual_rets.as_slice(),
                exp_rets,
                "Cranelift AOT return mismatch for {}",
                name
            );
        }

        let mut jit = JitCompiler::new().unwrap();
        jit.inner.declare_runtime_functions().unwrap();
        let mut jit_ctx = jit.inner.module.make_context();
        for &(name, exp_params, exp_rets) in expected {
            let fid = *jit
                .inner
                .runtime_funcs
                .get(name)
                .unwrap_or_else(|| panic!("missing Cranelift JIT declaration for {}", name));
            let fref = jit
                .inner
                .module
                .declare_func_in_func(fid, &mut jit_ctx.func);
            let sig_ref = jit_ctx.func.dfg.ext_funcs[fref].signature;
            let sig = &jit_ctx.func.dfg.signatures[sig_ref];
            let actual_params: Vec<Type> = sig.params.iter().map(|p| p.value_type).collect();
            let actual_rets: Vec<Type> = sig.returns.iter().map(|r| r.value_type).collect();
            assert_eq!(
                actual_params.as_slice(),
                exp_params,
                "Cranelift JIT param mismatch for {}",
                name
            );
            assert_eq!(
                actual_rets.as_slice(),
                exp_rets,
                "Cranelift JIT return mismatch for {}",
                name
            );
        }
    }

    #[test]
    fn cranelift_class_and_nullable_class_eq_ne_lower_to_direct_icmp_without_runtime_calls() {
        let mk_cmp_fn = |name: &str, op: BinaryOp, lhs_ty: TyKind, rhs_ty: TyKind| -> MirFunction {
            MirFunction {
                name: name.into(),
                sig: MirFuncSig {
                    params: vec![lhs_ty.clone(), rhs_ty.clone()],
                    return_ty: TyKind::Bool,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "lhs".into(),
                        ty: lhs_ty,
                    },
                    MirLocal {
                        id: 1,
                        name: "rhs".into(),
                        ty: rhs_ty,
                    },
                    MirLocal {
                        id: 2,
                        name: "out".into(),
                        ty: TyKind::Bool,
                    },
                ],
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: vec![MirStmt::Assign(
                        2,
                        MirRValue::BinaryOp(
                            op,
                            MirOperand::Local(0),
                            MirOperand::Local(1),
                            TyKind::Bool,
                        ),
                    )],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(2))),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::from([0, 1]),
            }
        };

        let node_ty = TyKind::Class("Node".into());
        let nullable_node_ty = TyKind::nullable(node_ty.clone());

        let nullable_eq_null_fn = MirFunction {
            name: "nullable_eq_const_null".into(),
            sig: MirFuncSig {
                params: vec![nullable_node_ty.clone()],
                return_ty: TyKind::Bool,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "x".into(),
                    ty: nullable_node_ty.clone(),
                },
                MirLocal {
                    id: 1,
                    name: "out".into(),
                    ty: TyKind::Bool,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![MirStmt::Assign(
                    1,
                    MirRValue::BinaryOp(
                        BinaryOp::Eq,
                        MirOperand::Local(0),
                        MirOperand::ConstInt(0),
                        TyKind::Bool,
                    ),
                )],
                terminator: Some(MirTerminator::Return(MirOperand::Local(1))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::from([0]),
        };

        let mir = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![
                mk_cmp_fn("class_eq", BinaryOp::Eq, node_ty.clone(), node_ty.clone()),
                mk_cmp_fn("class_ne", BinaryOp::Ne, node_ty.clone(), node_ty.clone()),
                mk_cmp_fn(
                    "nullable_class_eq",
                    BinaryOp::Eq,
                    nullable_node_ty.clone(),
                    nullable_node_ty.clone(),
                ),
                mk_cmp_fn(
                    "nullable_class_ne",
                    BinaryOp::Ne,
                    nullable_node_ty.clone(),
                    nullable_node_ty.clone(),
                ),
                mk_cmp_fn(
                    "mixed_class_nullable_eq",
                    BinaryOp::Eq,
                    node_ty,
                    nullable_node_ty,
                ),
                nullable_eq_null_fn,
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
        jit.compile_and_run(&mir).unwrap();
        let fn_ptr = |name: &str| -> *const u8 {
            let fid = jit.inner.compiled_funcs[name];
            jit.inner.module.get_finalized_function(fid)
        };

        let class_eq: extern "C" fn(i64, i64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("class_eq")) };
        let class_ne: extern "C" fn(i64, i64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("class_ne")) };
        let nullable_eq: extern "C" fn(i64, i64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("nullable_class_eq")) };
        let nullable_ne: extern "C" fn(i64, i64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("nullable_class_ne")) };
        let mixed_eq: extern "C" fn(i64, i64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("mixed_class_nullable_eq")) };
        let is_null: extern "C" fn(i64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("nullable_eq_const_null")) };

        let obj_a = runtime::talqor_obj_new(925, 1);
        let obj_b = runtime::talqor_obj_new(925, 1);
        assert_ne!(obj_a, obj_b);

        assert_eq!(class_eq(obj_a, obj_a), 1);
        assert_eq!(class_eq(obj_a, obj_b), 0);
        assert_eq!(class_ne(obj_a, obj_a), 0);
        assert_eq!(class_ne(obj_a, obj_b), 1);

        assert_eq!(nullable_eq(obj_a, obj_a), 1);
        assert_eq!(nullable_eq(obj_a, obj_b), 0);
        assert_eq!(nullable_eq(obj_a, 0), 0);
        assert_eq!(nullable_eq(0, 0), 1);

        assert_eq!(nullable_ne(obj_a, obj_a), 0);
        assert_eq!(nullable_ne(obj_a, obj_b), 1);
        assert_eq!(nullable_ne(obj_a, 0), 1);
        assert_eq!(nullable_ne(0, 0), 0);

        assert_eq!(mixed_eq(obj_a, obj_a), 1);
        assert_eq!(mixed_eq(obj_a, 0), 0);
        assert_eq!(is_null(0), 1);
        assert_eq!(is_null(obj_a), 0);

        runtime::talqor_arc_release(runtime::TAG_OBJECT, obj_a);
        runtime::talqor_arc_release(runtime::TAG_OBJECT, obj_b);

        let nonce = std::process::id();
        let clif_obj = std::env::temp_dir().join(format!("talqor-m2c-cmp-{nonce}-clif.o"));
        AotCompiler::new()
            .unwrap()
            .compile_to_object(&mir, &clif_obj)
            .unwrap();
        assert!(std::fs::metadata(&clif_obj).unwrap().len() > 0);
        let _ = std::fs::remove_file(&clif_obj);
    }

    #[test]
    fn cranelift_aot_and_jit_compile_milestone_2c_string_and_module_const_calls() {
        let m2c_fn = MirFunction {
            name: "exercise_m2c_runtime_surface".into(),
            sig: MirFuncSig {
                params: vec![TyKind::String],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "s".into(),
                    ty: TyKind::String,
                },
                MirLocal {
                    id: 1,
                    name: "tmp_void".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 2,
                    name: "const_val".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 3,
                    name: "const_tag".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 4,
                    name: "blen".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 5,
                    name: "b0".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 6,
                    name: "sub".into(),
                    ty: TyKind::String,
                },
                MirLocal {
                    id: 7,
                    name: "ch".into(),
                    ty: TyKind::String,
                },
                MirLocal {
                    id: 8,
                    name: "ch_blen".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 9,
                    name: "sum1".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 10,
                    name: "sum2".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 11,
                    name: "sum3".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 12,
                    name: "checked_sub".into(),
                    ty: TyKind::String,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(
                        1,
                        MirRValue::RuntimeCall {
                            func: "talqor_module_const_set".into(),
                            args: vec![
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(runtime::TAG_INT),
                                MirOperand::ConstInt(100),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        2,
                        MirRValue::RuntimeCall {
                            func: "talqor_module_const_get".into(),
                            args: vec![MirOperand::ConstInt(0)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        3,
                        MirRValue::RuntimeCall {
                            func: "talqor_module_const_get_tag".into(),
                            args: vec![MirOperand::ConstInt(0)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_str_byte_len".into(),
                            args: vec![MirOperand::Local(0)],
                            arg_types: vec![TyKind::String],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        5,
                        MirRValue::RuntimeCall {
                            func: "talqor_str_byte_at".into(),
                            args: vec![MirOperand::Local(0), MirOperand::ConstInt(0)],
                            arg_types: vec![TyKind::String, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        6,
                        MirRValue::RuntimeCall {
                            func: "talqor_str_byte_slice".into(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt(0),
                                MirOperand::Local(4),
                            ],
                            arg_types: vec![TyKind::String, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::String,
                        },
                    ),
                    MirStmt::Assign(
                        12,
                        MirRValue::RuntimeCall {
                            func: "talqor_str_byte_slice_checked".into(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt(0),
                                MirOperand::Local(4),
                            ],
                            arg_types: vec![TyKind::String, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::String,
                        },
                    ),
                    MirStmt::Assign(
                        7,
                        MirRValue::RuntimeCall {
                            func: "talqor_str_char_at".into(),
                            args: vec![MirOperand::Local(12), MirOperand::ConstInt(0)],
                            arg_types: vec![TyKind::String, TyKind::Int64],
                            ret_ty: TyKind::String,
                        },
                    ),
                    MirStmt::Assign(
                        1,
                        MirRValue::RuntimeCall {
                            func: "talqor_set_any_arg_tag".into(),
                            args: vec![
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(runtime::TAG_STRING),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        1,
                        MirRValue::RuntimeCall {
                            func: "talqor_take_any_arg_tag".into(),
                            args: vec![MirOperand::ConstInt(0)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        1,
                        MirRValue::RuntimeCall {
                            func: "talqor_set_any_ret_tag".into(),
                            args: vec![MirOperand::ConstInt(runtime::TAG_INT)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        1,
                        MirRValue::RuntimeCall {
                            func: "talqor_take_any_ret_tag".into(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        8,
                        MirRValue::RuntimeCall {
                            func: "talqor_str_byte_len".into(),
                            args: vec![MirOperand::Local(7)],
                            arg_types: vec![TyKind::String],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        9,
                        MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(2),
                            MirOperand::Local(3),
                            TyKind::Int64,
                        ),
                    ),
                    MirStmt::Assign(
                        10,
                        MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(9),
                            MirOperand::Local(5),
                            TyKind::Int64,
                        ),
                    ),
                    MirStmt::Assign(
                        11,
                        MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(10),
                            MirOperand::Local(8),
                            TyKind::Int64,
                        ),
                    ),
                ],
                terminator: Some(MirTerminator::Return(MirOperand::Local(11))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::from([0]),
        };

        let mir = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![
                m2c_fn,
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

        // 1. Cranelift JIT symbol resolution & native compilation
        let mut jit = JitCompiler::new().unwrap();
        jit.inner
            .compile_module_with_metadata(&mir, CodegenModuleMetadata::default())
            .unwrap();
        jit.inner.module.finalize_definitions().unwrap();

        // 2. Cranelift AOT object emission
        let nonce = std::process::id();
        let clif_obj = std::env::temp_dir().join(format!("talqor-m2c-rt-{nonce}-clif.o"));
        AotCompiler::new()
            .unwrap()
            .compile_to_object(&mir, &clif_obj)
            .unwrap();
        assert!(std::fs::metadata(&clif_obj).unwrap().len() > 0);
        let _ = std::fs::remove_file(&clif_obj);

        // 3. LLVM 18 IR verification & AOT object emission
        #[cfg(feature = "llvm")]
        {
            let ctx = inkwell::context::Context::create();
            let llvm_mod = llvm::lower_module_in_context(&ctx, &mir).unwrap();
            let ir = llvm_mod.print_to_string().to_string();
            assert!(ir.contains("call void @talqor_module_const_set("));
            assert!(ir.contains("call i64 @talqor_module_const_get("));
            assert!(ir.contains("call i64 @talqor_module_const_get_tag("));
            assert!(ir.contains("call i64 @talqor_str_byte_len("));
            assert!(ir.contains("call i64 @talqor_str_byte_at("));
            assert!(ir.contains("call i64 @talqor_str_byte_slice("));
            assert!(ir.contains("call i64 @talqor_str_byte_slice_checked("));
            assert!(ir.contains("call i64 @talqor_str_char_at("));
            assert!(ir.contains("call void @talqor_set_any_arg_tag("));
            assert!(ir.contains("call i64 @talqor_take_any_arg_tag("));
            assert!(ir.contains("call void @talqor_set_any_ret_tag("));
            assert!(ir.contains("call i64 @talqor_take_any_ret_tag()"));

            let llvm_obj = std::env::temp_dir().join(format!("talqor-m2c-rt-{nonce}-llvm.o"));
            LlvmCompiler::compile_to_object(&mir, &llvm_obj, &crate::LlvmCodegenOptions::default())
                .unwrap();
            assert!(std::fs::metadata(&llvm_obj).unwrap().len() > 0);
            let _ = std::fs::remove_file(&llvm_obj);
        }
    }

    #[test]
    fn cranelift_declares_milestone_2d_weak_and_gc_runtime_symbols_with_exact_abi_signatures() {
        assert_eq!(runtime::TAG_WEAK, 15);
        assert_eq!(runtime::META_MAY_CYCLE, 1 << 3);
        assert!(runtime::is_arc_tag(runtime::TAG_WEAK));
        assert_eq!(arc_cleanup_tag(&TyKind::Int64), None);
        assert_eq!(
            arc_cleanup_tag(&TyKind::nullable(TyKind::Class("CycleNode".into()))),
            Some(runtime::TAG_OBJECT)
        );

        let expected: &[(&str, &[Type], &[Type])] = &[
            ("talqor_weak_downgrade", &[I64], &[I64]),
            ("talqor_weak_load", &[I64], &[I64]),
            ("talqor_obj_load_weak", &[I64, I64, I64], &[I64]),
            ("talqor_obj_store_weak", &[I64, I64, I64, I64], &[]),
            ("talqor_gc_collect", &[], &[I64]),
        ];

        let mut aot = AotCompiler::new().unwrap();
        aot.inner.declare_runtime_functions().unwrap();
        let mut aot_ctx = aot.inner.module.make_context();
        for &(name, exp_params, exp_rets) in expected {
            let fid = *aot
                .inner
                .runtime_funcs
                .get(name)
                .unwrap_or_else(|| panic!("missing Cranelift AOT declaration for {}", name));
            let fref = aot
                .inner
                .module
                .declare_func_in_func(fid, &mut aot_ctx.func);
            let sig_ref = aot_ctx.func.dfg.ext_funcs[fref].signature;
            let sig = &aot_ctx.func.dfg.signatures[sig_ref];
            let actual_params: Vec<Type> = sig.params.iter().map(|p| p.value_type).collect();
            let actual_rets: Vec<Type> = sig.returns.iter().map(|r| r.value_type).collect();
            assert_eq!(
                actual_params.as_slice(),
                exp_params,
                "Cranelift AOT param mismatch for {}",
                name
            );
            assert_eq!(
                actual_rets.as_slice(),
                exp_rets,
                "Cranelift AOT return mismatch for {}",
                name
            );
        }

        let mut jit = JitCompiler::new().unwrap();
        jit.inner.declare_runtime_functions().unwrap();
        let mut jit_ctx = jit.inner.module.make_context();
        for &(name, exp_params, exp_rets) in expected {
            let fid = *jit
                .inner
                .runtime_funcs
                .get(name)
                .unwrap_or_else(|| panic!("missing Cranelift JIT declaration for {}", name));
            let fref = jit
                .inner
                .module
                .declare_func_in_func(fid, &mut jit_ctx.func);
            let sig_ref = jit_ctx.func.dfg.ext_funcs[fref].signature;
            let sig = &jit_ctx.func.dfg.signatures[sig_ref];
            let actual_params: Vec<Type> = sig.params.iter().map(|p| p.value_type).collect();
            let actual_rets: Vec<Type> = sig.returns.iter().map(|r| r.value_type).collect();
            assert_eq!(
                actual_params.as_slice(),
                exp_params,
                "Cranelift JIT param mismatch for {}",
                name
            );
            assert_eq!(
                actual_rets.as_slice(),
                exp_rets,
                "Cranelift JIT return mismatch for {}",
                name
            );
        }
    }

    #[test]
    fn cranelift_aot_and_jit_compile_milestone_2d_weak_gc_and_type_meta_with_may_cycle_and_tag_weak()
    {
        let template_src = r#"
class CycleNode {
    next: CycleNode?
    peer: CycleNode?
    val: int
}
"#;
        let (template_mir, _) = crate::lower_source_to_mir(
            template_src,
            None,
            crate::hir::ModuleResolutionContext::new(None),
            crate::CompilationOptions::build_defaults(),
        )
        .unwrap();

        let mut cyclic_layout = template_mir
            .type_layouts
            .get("CycleNode")
            .expect("CycleNode layout")
            .clone();
        cyclic_layout.type_id = 2026;
        cyclic_layout.is_structure = false;
        cyclic_layout.flags = runtime::META_MAY_CYCLE;
        cyclic_layout.slot_tags = vec![runtime::TAG_OBJECT, runtime::TAG_WEAK, runtime::TAG_INT];

        assert_eq!(
            build_type_meta_words(&cyclic_layout),
            vec![
                2026,
                3,
                runtime::META_MAY_CYCLE,
                0,
                runtime::TAG_OBJECT,
                runtime::TAG_WEAK,
                runtime::TAG_INT,
            ]
        );

        let mut weak_only_layout = cyclic_layout.clone();
        weak_only_layout.type_id = 2027;
        weak_only_layout.flags = 0;
        weak_only_layout.slot_tags = vec![runtime::TAG_WEAK, runtime::TAG_INT];
        assert_eq!(
            build_type_meta_words(&weak_only_layout),
            vec![2027, 2, 0, 0, runtime::TAG_WEAK, runtime::TAG_INT]
        );

        let node_ty = TyKind::Class("CycleNode".into());
        let nullable_node_ty = TyKind::nullable(node_ty.clone());

        let m2d_fn = MirFunction {
            name: "exercise_m2d_weak_and_gc".into(),
            sig: MirFuncSig {
                params: vec![],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "node_a".into(),
                    ty: node_ty.clone(),
                },
                MirLocal {
                    id: 1,
                    name: "node_b".into(),
                    ty: node_ty.clone(),
                },
                MirLocal {
                    id: 2,
                    name: "weak_cb".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 3,
                    name: "upgraded_a".into(),
                    ty: nullable_node_ty.clone(),
                },
                MirLocal {
                    id: 4,
                    name: "tmp_void".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 5,
                    name: "loaded_peer".into(),
                    ty: nullable_node_ty.clone(),
                },
                MirLocal {
                    id: 6,
                    name: "field_val".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 7,
                    name: "eq_a".into(),
                    ty: TyKind::Bool,
                },
                MirLocal {
                    id: 8,
                    name: "eq_b".into(),
                    ty: TyKind::Bool,
                },
                MirLocal {
                    id: 9,
                    name: "gc_count".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 10,
                    name: "gc_ok".into(),
                    ty: TyKind::Bool,
                },
                MirLocal {
                    id: 11,
                    name: "acc1".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 12,
                    name: "acc2".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 13,
                    name: "out".into(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(
                        0,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_obj_alloc_fixed".into(),
                            args: vec![MirOperand::ConstInt(2026), MirOperand::ConstInt(3)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: node_ty.clone(),
                        },
                    ),
                    MirStmt::Assign(
                        1,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_obj_alloc_fixed".into(),
                            args: vec![MirOperand::ConstInt(2026), MirOperand::ConstInt(3)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: node_ty.clone(),
                        },
                    ),
                    MirStmt::Assign(
                        2,
                        MirRValue::RuntimeCall {
                            func: "talqor_weak_downgrade".into(),
                            args: vec![MirOperand::Local(0)],
                            arg_types: vec![node_ty.clone()],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        3,
                        MirRValue::RuntimeCall {
                            func: "talqor_weak_load".into(),
                            args: vec![MirOperand::Local(2)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: nullable_node_ty.clone(),
                        },
                    ),
                    MirStmt::Assign(
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_store_weak".into(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt(32),
                                MirOperand::Local(1),
                                MirOperand::ConstInt(1),
                            ],
                            arg_types: vec![
                                node_ty.clone(),
                                TyKind::Int64,
                                node_ty.clone(),
                                TyKind::Int64,
                            ],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        5,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_load_weak".into(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt(32),
                                MirOperand::ConstInt(1),
                            ],
                            arg_types: vec![node_ty.clone(), TyKind::Int64, TyKind::Int64],
                            ret_ty: nullable_node_ty,
                        },
                    ),
                    MirStmt::Assign(
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_mem_store_i64".into(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt(40),
                                MirOperand::ConstInt(39),
                                MirOperand::ConstInt(1),
                            ],
                            arg_types: vec![
                                node_ty.clone(),
                                TyKind::Int64,
                                TyKind::Int64,
                                TyKind::Int64,
                            ],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        6,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_mem_load_i64".into(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt(40),
                                MirOperand::ConstInt(1),
                            ],
                            arg_types: vec![node_ty, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        7,
                        MirRValue::BinaryOp(
                            BinaryOp::Eq,
                            MirOperand::Local(3),
                            MirOperand::Local(0),
                            TyKind::Bool,
                        ),
                    ),
                    MirStmt::Assign(
                        8,
                        MirRValue::BinaryOp(
                            BinaryOp::Eq,
                            MirOperand::Local(5),
                            MirOperand::Local(1),
                            TyKind::Bool,
                        ),
                    ),
                    MirStmt::Assign(
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_arc_release".into(),
                            args: vec![
                                MirOperand::ConstInt(runtime::TAG_WEAK),
                                MirOperand::Local(2),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        9,
                        MirRValue::RuntimeCall {
                            func: "talqor_gc_collect".into(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        10,
                        MirRValue::BinaryOp(
                            BinaryOp::Ge,
                            MirOperand::Local(9),
                            MirOperand::ConstInt(0),
                            TyKind::Bool,
                        ),
                    ),
                    MirStmt::Assign(
                        11,
                        MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(6),
                            MirOperand::Local(7),
                            TyKind::Int64,
                        ),
                    ),
                    MirStmt::Assign(
                        12,
                        MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(11),
                            MirOperand::Local(8),
                            TyKind::Int64,
                        ),
                    ),
                    MirStmt::Assign(
                        13,
                        MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(12),
                            MirOperand::Local(10),
                            TyKind::Int64,
                        ),
                    ),
                ],
                terminator: Some(MirTerminator::Return(MirOperand::Local(13))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: Default::default(),
        };

        let mut type_layouts = template_mir.type_layouts.clone();
        type_layouts.clear();
        type_layouts.insert("CycleNode".into(), cyclic_layout);

        let mir = MirModule {
            externs: vec![],
            type_layouts,
            functions: vec![
                m2d_fn,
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

        // 1. Cranelift JIT symbol resolution, TalqorTypeMeta emission, & runtime execution
        let mut jit = JitCompiler::new().unwrap();
        jit.compile_and_run(&mir).unwrap();
        assert!(jit.inner.type_meta.contains_key(&2026));
        let fid = jit.inner.compiled_funcs["exercise_m2d_weak_and_gc"];
        let fptr = jit.inner.module.get_finalized_function(fid);
        let run_fn: extern "C" fn() -> i64 = unsafe { std::mem::transmute(fptr) };
        assert_eq!(run_fn(), 42);
        assert!(runtime::talqor_gc_collect() >= 0);

        // 2. Cranelift AOT object emission
        let nonce = std::process::id();
        let clif_obj = std::env::temp_dir().join(format!("talqor-m2d-rt-{nonce}-clif.o"));
        AotCompiler::new()
            .unwrap()
            .compile_to_object(&mir, &clif_obj)
            .unwrap();
        assert!(std::fs::metadata(&clif_obj).unwrap().len() > 0);
        let _ = std::fs::remove_file(&clif_obj);
    }

    #[test]
    fn cranelift_inlines_hardware_math_intrinsics_with_ieee754_and_i64_min_edge_cases() {
        assert_eq!(
            backend_runtime_fast_path("talqor_math_sqrt"),
            Some(BackendRuntimeFastPath::MathSqrt)
        );
        assert_eq!(
            backend_runtime_fast_path("talqor_math_abs_f64"),
            Some(BackendRuntimeFastPath::MathAbsF64)
        );
        assert_eq!(
            backend_runtime_fast_path("talqor_math_abs_i64"),
            Some(BackendRuntimeFastPath::MathAbsI64)
        );
        assert_eq!(
            backend_runtime_fast_path("talqor_math_floor"),
            Some(BackendRuntimeFastPath::MathFloor)
        );
        assert_eq!(
            backend_runtime_fast_path("talqor_math_ceil"),
            Some(BackendRuntimeFastPath::MathCeil)
        );
        assert_eq!(
            backend_runtime_fast_path("talqor_math_min_i64"),
            Some(BackendRuntimeFastPath::MathMinI64)
        );
        assert_eq!(
            backend_runtime_fast_path("talqor_math_max_i64"),
            Some(BackendRuntimeFastPath::MathMaxI64)
        );
        assert_eq!(
            backend_runtime_fast_path("talqor_arc_release"),
            Some(BackendRuntimeFastPath::ArcRelease)
        );

        let unary_math_fn = |name: &str, callee: &str, ty: TyKind| -> MirFunction {
            MirFunction {
                name: name.into(),
                sig: MirFuncSig {
                    params: vec![ty.clone()],
                    return_ty: ty.clone(),
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "x".into(),
                        ty: ty.clone(),
                    },
                    MirLocal {
                        id: 1,
                        name: "out".into(),
                        ty: ty.clone(),
                    },
                ],
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: vec![MirStmt::Assign(
                        1,
                        MirRValue::RuntimeCall {
                            func: callee.into(),
                            args: vec![MirOperand::Local(0)],
                            arg_types: vec![ty.clone()],
                            ret_ty: ty,
                        },
                    )],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(1))),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: Default::default(),
            }
        };

        let binary_i64_math_fn = |name: &str, callee: &str| -> MirFunction {
            MirFunction {
                name: name.into(),
                sig: MirFuncSig {
                    params: vec![TyKind::Int64, TyKind::Int64],
                    return_ty: TyKind::Int64,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "a".into(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 1,
                        name: "b".into(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 2,
                        name: "out".into(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: vec![MirStmt::Assign(
                        2,
                        MirRValue::RuntimeCall {
                            func: callee.into(),
                            args: vec![MirOperand::Local(0), MirOperand::Local(1)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    )],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(2))),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: Default::default(),
            }
        };

        let mir = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![
                unary_math_fn("cl_sqrt", "talqor_math_sqrt", TyKind::Float64),
                unary_math_fn("cl_abs_f64", "talqor_math_abs_f64", TyKind::Float64),
                unary_math_fn("cl_floor", "talqor_math_floor", TyKind::Float64),
                unary_math_fn("cl_ceil", "talqor_math_ceil", TyKind::Float64),
                unary_math_fn("cl_abs_i64", "talqor_math_abs_i64", TyKind::Int64),
                binary_i64_math_fn("cl_min_i64", "talqor_math_min_i64"),
                binary_i64_math_fn("cl_max_i64", "talqor_math_max_i64"),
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
        jit.compile_and_run(&mir).unwrap();
        let fn_ptr = |name: &str| -> *const u8 {
            let fid = jit.inner.compiled_funcs[name];
            jit.inner.module.get_finalized_function(fid)
        };

        let sqrt_fn: extern "C" fn(f64) -> f64 = unsafe { std::mem::transmute(fn_ptr("cl_sqrt")) };
        let abs_f64_fn: extern "C" fn(f64) -> f64 =
            unsafe { std::mem::transmute(fn_ptr("cl_abs_f64")) };
        let floor_fn: extern "C" fn(f64) -> f64 =
            unsafe { std::mem::transmute(fn_ptr("cl_floor")) };
        let ceil_fn: extern "C" fn(f64) -> f64 = unsafe { std::mem::transmute(fn_ptr("cl_ceil")) };
        let abs_i64_fn: extern "C" fn(i64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("cl_abs_i64")) };
        let min_i64_fn: extern "C" fn(i64, i64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("cl_min_i64")) };
        let max_i64_fn: extern "C" fn(i64, i64) -> i64 =
            unsafe { std::mem::transmute(fn_ptr("cl_max_i64")) };

        for x in [
            0.0_f64,
            -0.0_f64,
            1.0_f64,
            2.25_f64,
            9.0_f64,
            f64::INFINITY,
        ] {
            assert_eq!(sqrt_fn(x).to_bits(), x.sqrt().to_bits());
        }
        assert!(sqrt_fn(-1.0).is_nan());
        assert!(sqrt_fn(f64::NAN).is_nan());

        for x in [
            0.0_f64,
            -0.0_f64,
            -3.75_f64,
            3.75_f64,
            f64::NEG_INFINITY,
            f64::INFINITY,
        ] {
            assert_eq!(abs_f64_fn(x).to_bits(), x.abs().to_bits());
            assert_eq!(floor_fn(x).to_bits(), x.floor().to_bits());
            assert_eq!(ceil_fn(x).to_bits(), x.ceil().to_bits());
        }
        assert_eq!(ceil_fn(-0.5).to_bits(), (-0.5_f64).ceil().to_bits());
        assert_eq!(floor_fn(-1.2), -2.0);
        assert_eq!(ceil_fn(1.2), 2.0);

        for x in [i64::MIN, i64::MIN + 1, -42, -1, 0, 1, 42, i64::MAX] {
            assert_eq!(abs_i64_fn(x), x.wrapping_abs());
        }
        assert_eq!(abs_i64_fn(i64::MIN), i64::MIN);

        for (a, b) in [
            (i64::MIN, i64::MAX),
            (i64::MAX, i64::MIN),
            (-17, -5),
            (0, -1),
            (42, 42),
        ] {
            assert_eq!(min_i64_fn(a, b), a.min(b));
            assert_eq!(max_i64_fn(a, b), a.max(b));
        }

        let nonce = std::process::id();
        let clif_obj = std::env::temp_dir().join(format!("talqor-math-fast-{nonce}-clif.o"));
        AotCompiler::new()
            .unwrap()
            .compile_to_object(&mir, &clif_obj)
            .unwrap();
        assert!(std::fs::metadata(&clif_obj).unwrap().len() > 0);
        let _ = std::fs::remove_file(&clif_obj);
    }

    #[test]
    fn cranelift_jit_preserves_arc_release_calls_while_aot_inlines_tag_object_fast_path() {
        assert_eq!(TALQOR_OBJ_VTABLE_PTR_OFFSET, 16);
        assert_eq!(runtime::HDR_VTABLE_FLAG_ACYCLIC, 4);
        assert_eq!(runtime::HDR_VTABLE_FAST_DEC_MASK, 5);

        let node_ty = TyKind::Class("BoxedNode".into());
        let mir = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![
                MirFunction {
                    name: "release_three_sites".into(),
                    sig: MirFuncSig {
                        params: vec![TyKind::Int64, TyKind::Int64],
                        return_ty: TyKind::Int64,
                    },
                    locals: vec![
                        MirLocal {
                            id: 0,
                            name: "holder".into(),
                            ty: TyKind::Int64,
                        },
                        MirLocal {
                            id: 1,
                            name: "target".into(),
                            ty: TyKind::Int64,
                        },
                        MirLocal {
                            id: 2,
                            name: "cleanup_alias".into(),
                            ty: node_ty,
                        },
                        MirLocal {
                            id: 3,
                            name: "tmp".into(),
                            ty: TyKind::Int64,
                        },
                    ],
                    blocks: vec![MirBlock {
                        id: 0,
                        stmts: vec![
                            MirStmt::Assign(
                                3,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_obj_store_ptr".into(),
                                    args: vec![
                                        MirOperand::Local(0),
                                        MirOperand::ConstInt(24),
                                        MirOperand::ConstInt(runtime::TAG_OBJECT),
                                        MirOperand::ConstInt(0),
                                        MirOperand::ConstInt(0),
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
                                3,
                                MirRValue::RuntimeCall {
                                    func: "talqor_arc_release".into(),
                                    args: vec![
                                        MirOperand::ConstInt(runtime::TAG_OBJECT),
                                        MirOperand::Local(1),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Void,
                                },
                            ),
                            MirStmt::Assign(2, MirRValue::Use(MirOperand::Local(1))),
                        ],
                        terminator: Some(MirTerminator::Return(MirOperand::ConstInt(0))),
                    }],
                    is_closure_body: false,
                    is_async_resume: false,
                    moved_locals: HashSet::from([0, 1]),
                },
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
        assert!(jit.inner.is_jit);
        jit.compile_and_run(&mir).unwrap();
        let jit_fn: extern "C" fn(i64, i64) -> i64 = unsafe {
            let fid = jit.inner.compiled_funcs["release_three_sites"];
            std::mem::transmute(jit.inner.module.get_finalized_function(fid))
        };

        let mut aot_sim = JitCompiler::new().unwrap();
        aot_sim.inner.is_jit = false;
        aot_sim.compile_and_run(&mir).unwrap();
        let aot_fn: extern "C" fn(i64, i64) -> i64 = unsafe {
            let fid = aot_sim.inner.compiled_funcs["release_three_sites"];
            std::mem::transmute(aot_sim.inner.module.get_finalized_function(fid))
        };

        let acyc_meta: [i64; 5] = [
            3101,
            1,
            runtime::META_NO_ARC_SLOTS,
            0,
            runtime::TAG_INT,
        ];
        let holder_meta: [i64; 5] = [3102, 1, 0, 0, runtime::TAG_OBJECT];
        let cyc_meta: [i64; 5] = [3103, 1, runtime::META_MAY_CYCLE, 0, runtime::TAG_OBJECT];

        let _guard = runtime::runtime_counter_test_lock();
        runtime::runtime_counters_reset();
        runtime::runtime_counters_set_enabled(true);

        // 1. JIT (`is_jit == true`) preserves exact `arc_release_calls` counts across all 3 sites.
        let holder_jit = runtime::talqor_obj_alloc_meta(holder_meta.as_ptr() as i64);
        let target_jit = runtime::talqor_obj_alloc_meta(acyc_meta.as_ptr() as i64);
        unsafe {
            (*(target_jit as *mut runtime::TalqorObjectHeader)).ref_count = 4;
            *((holder_jit as *mut u8).add(24) as *mut i64) = target_jit;
        }
        let before_jit = runtime::runtime_counters_snapshot();
        assert_eq!(jit_fn(holder_jit, target_jit), 0);
        let after_jit = runtime::runtime_counters_snapshot();
        assert_eq!(
            after_jit.arc_release_calls - before_jit.arc_release_calls,
            3
        );
        assert_eq!(
            unsafe { (*(target_jit as *const runtime::TalqorObjectHeader)).ref_count },
            1
        );

        // 2. AOT (`!is_jit`) decrements acyclic `rc > 1` inline at all 3 sites with zero C calls.
        let holder_aot = runtime::talqor_obj_alloc_meta(holder_meta.as_ptr() as i64);
        let target_aot = runtime::talqor_obj_alloc_meta(acyc_meta.as_ptr() as i64);
        assert_ne!(
            unsafe { (*(target_aot as *const runtime::TalqorObjectHeader)).vtable_ptr }
                & runtime::HDR_VTABLE_FLAG_ACYCLIC,
            0
        );
        unsafe {
            (*(target_aot as *mut runtime::TalqorObjectHeader)).ref_count = 4;
            *((holder_aot as *mut u8).add(24) as *mut i64) = target_aot;
        }
        let before_aot = runtime::runtime_counters_snapshot();
        assert_eq!(aot_fn(holder_aot, target_aot), 0);
        let after_aot = runtime::runtime_counters_snapshot();
        assert_eq!(
            after_aot.arc_release_calls - before_aot.arc_release_calls,
            0
        );
        assert_eq!(
            unsafe { (*(target_aot as *const runtime::TalqorObjectHeader)).ref_count },
            1
        );

        // 3. AOT (`!is_jit`) on an unbuffered cycle-capable object takes slow release ONCE to set
        //    HDR_VTABLE_FLAG_PURPLE, then takes inline fast_dec on the remaining 2 releases!
        let target_cyc = runtime::talqor_obj_alloc_meta(cyc_meta.as_ptr() as i64);
        assert_eq!(
            unsafe { (*(target_cyc as *const runtime::TalqorObjectHeader)).vtable_ptr }
                & runtime::HDR_VTABLE_FAST_DEC_MASK,
            0
        );
        unsafe {
            (*(target_cyc as *mut runtime::TalqorObjectHeader)).ref_count = 4;
            *((holder_aot as *mut u8).add(24) as *mut i64) = target_cyc;
        }
        let before_cyc = runtime::runtime_counters_snapshot();
        assert_eq!(aot_fn(holder_aot, target_cyc), 0);
        let after_cyc = runtime::runtime_counters_snapshot();
        assert_eq!(
            after_cyc.arc_release_calls - before_cyc.arc_release_calls,
            1
        );
        assert_eq!(
            unsafe { (*(target_cyc as *const runtime::TalqorObjectHeader)).ref_count },
            1
        );
        assert_ne!(
            unsafe { (*(target_cyc as *const runtime::TalqorObjectHeader)).vtable_ptr }
                & runtime::HDR_VTABLE_FLAG_PURPLE,
            0
        );

        runtime::runtime_counters_set_enabled(false);
        drop(_guard);

        runtime::talqor_arc_release(runtime::TAG_OBJECT, target_jit);
        runtime::talqor_arc_release(runtime::TAG_OBJECT, holder_jit);
        runtime::talqor_arc_release(runtime::TAG_OBJECT, target_aot);
        runtime::talqor_arc_release(runtime::TAG_OBJECT, target_cyc);
        runtime::talqor_arc_release(runtime::TAG_OBJECT, holder_aot);

        let nonce = std::process::id();
        let clif_obj = std::env::temp_dir().join(format!("talqor-arc-fast-{nonce}-clif.o"));
        AotCompiler::new()
            .unwrap()
            .compile_to_object(&mir, &clif_obj)
            .unwrap();
        assert!(std::fs::metadata(&clif_obj).unwrap().len() > 0);
        let _ = std::fs::remove_file(&clif_obj);
    }

    #[test]
    fn cranelift_aot_inlines_tag_list_fast_release_and_honors_ablation_and_now_ns() {
        assert_eq!(TALQOR_LIST_FLAGS_OFFSET, 40);
        assert_eq!(runtime::LIST_FLAG_FAST_DEC_MASK as i64, 66);

        let release_list_fn = MirFunction {
            name: "release_list_three_sites".into(),
            sig: MirFuncSig {
                params: vec![TyKind::Int64, TyKind::Int64],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "holder".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 1,
                    name: "target_list".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 2,
                    name: "cleanup_list".into(),
                    ty: TyKind::list_of(TyKind::Int64),
                },
                MirLocal {
                    id: 3,
                    name: "tmp".into(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(
                        3,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_obj_store_ptr".into(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt(24),
                                MirOperand::ConstInt(runtime::TAG_LIST),
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(0),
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
                        3,
                        MirRValue::RuntimeCall {
                            func: "talqor_arc_release".into(),
                            args: vec![
                                MirOperand::ConstInt(runtime::TAG_LIST),
                                MirOperand::Local(1),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(2, MirRValue::Use(MirOperand::Local(1))),
                ],
                terminator: Some(MirTerminator::Return(MirOperand::ConstInt(0))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::from([0, 1]),
        };

        let now_ns_fn = MirFunction {
            name: "read_now_ns".into(),
            sig: MirFuncSig {
                params: vec![],
                return_ty: TyKind::Int64,
            },
            locals: vec![MirLocal {
                id: 0,
                name: "t".into(),
                ty: TyKind::Int64,
            }],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![MirStmt::Assign(
                    0,
                    MirRValue::RuntimeCall {
                        func: "talqor_time_now_ns".into(),
                        args: vec![],
                        arg_types: vec![],
                        ret_ty: TyKind::Int64,
                    },
                )],
                terminator: Some(MirTerminator::Return(MirOperand::Local(0))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: Default::default(),
        };

        let mir = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![
                release_list_fn,
                now_ns_fn,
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

        let mut aot_sim = JitCompiler::new().unwrap();
        aot_sim.inner.is_jit = false;
        aot_sim.compile_and_run(&mir).unwrap();
        let aot_fn: extern "C" fn(i64, i64) -> i64 = unsafe {
            let fid = aot_sim.inner.compiled_funcs["release_list_three_sites"];
            std::mem::transmute(aot_sim.inner.module.get_finalized_function(fid))
        };
        let now_fn: extern "C" fn() -> i64 = unsafe {
            let fid = aot_sim.inner.compiled_funcs["read_now_ns"];
            std::mem::transmute(aot_sim.inner.module.get_finalized_function(fid))
        };

        // Monotonic nanosecond clock via JIT intrinsic symbol resolution
        let t0 = now_fn();
        let t1 = now_fn();
        assert!(t0 >= 0 && t1 >= t0, "now_ns must be monotonic: t0={t0}, t1={t1}");

        // Ablation (`inline_list_release = false`): all 3 TAG_LIST releases must hit C slow path
        let mut ablated_sim = JitCompiler::new_with_config(crate::CodegenRuntimeConfig {
            inline_list_release: false,
            ..Default::default()
        })
        .unwrap();
        ablated_sim.inner.is_jit = false;
        ablated_sim.compile_and_run(&mir).unwrap();
        let ablated_fn: extern "C" fn(i64, i64) -> i64 = unsafe {
            let fid = ablated_sim.inner.compiled_funcs["release_list_three_sites"];
            std::mem::transmute(ablated_sim.inner.module.get_finalized_function(fid))
        };

        let holder_meta: [i64; 5] = [3201, 1, 0, 0, runtime::TAG_LIST];
        let _guard = runtime::runtime_counter_test_lock();
        runtime::runtime_counters_reset();
        runtime::runtime_counters_set_enabled(true);

        let holder = runtime::talqor_obj_alloc_meta(holder_meta.as_ptr() as i64);

        // 1. Static scalar list (`list[int]`) carries LIST_FLAG_ACYCLIC -> 0 C calls on 3x rc>1 dec
        let scalar_list = runtime::talqor_typed_list_with_capacity(runtime::TAG_INT, 4);
        unsafe {
            (*(scalar_list as *mut runtime::TalqorList)).ref_count = 4;
            *((holder as *mut u8).add(24) as *mut i64) = scalar_list;
        }
        let before_scalar = runtime::runtime_counters_snapshot();
        assert_eq!(aot_fn(holder, scalar_list), 0);
        let after_scalar = runtime::runtime_counters_snapshot();
        assert_eq!(
            after_scalar.arc_release_calls - before_scalar.arc_release_calls,
            0
        );
        assert_eq!(
            unsafe { (*(scalar_list as *const runtime::TalqorList)).ref_count },
            1
        );

        // 2. Dynamic list (`list[any]`) has flags & 66 == 0 initially -> 1 slow call to buffer
        //    purple (sets LIST_FLAG_GC_BUFFERED), then 2 inline fast decrements!
        let dyn_list = runtime::talqor_list_new();
        unsafe {
            (*(dyn_list as *mut runtime::TalqorList)).ref_count = 4;
            *((holder as *mut u8).add(24) as *mut i64) = dyn_list;
        }
        let before_dyn = runtime::runtime_counters_snapshot();
        assert_eq!(aot_fn(holder, dyn_list), 0);
        let after_dyn = runtime::runtime_counters_snapshot();
        assert_eq!(
            after_dyn.arc_release_calls - before_dyn.arc_release_calls,
            1
        );
        assert_eq!(
            unsafe { (*(dyn_list as *const runtime::TalqorList)).ref_count },
            1
        );
        assert_ne!(
            unsafe { (*(dyn_list as *const runtime::TalqorList)).flags as u64 }
                & (runtime::LIST_FLAG_GC_BUFFERED as u64),
            0
        );

        // 3. Ablated (`--no-inline-list-release`): even scalar list hits C path all 3 times
        unsafe {
            (*(scalar_list as *mut runtime::TalqorList)).ref_count = 4;
            *((holder as *mut u8).add(24) as *mut i64) = scalar_list;
        }
        let before_abl = runtime::runtime_counters_snapshot();
        assert_eq!(ablated_fn(holder, scalar_list), 0);
        let after_abl = runtime::runtime_counters_snapshot();
        assert_eq!(
            after_abl.arc_release_calls - before_abl.arc_release_calls,
            3
        );
        assert_eq!(
            unsafe { (*(scalar_list as *const runtime::TalqorList)).ref_count },
            1
        );

        runtime::runtime_counters_set_enabled(false);
        drop(_guard);

        runtime::talqor_arc_release(runtime::TAG_LIST, scalar_list);
        runtime::talqor_arc_release(runtime::TAG_LIST, dyn_list);
        runtime::talqor_arc_release(runtime::TAG_OBJECT, holder);
    }

    #[test]
    fn cranelift_arc_store_flags_bitmask_null_drop_and_sscc_compile_stats() {
        let obj_store_fn = MirFunction {
            name: "obj_store_flags2".into(),
            sig: MirFuncSig {
                params: vec![TyKind::Int64, TyKind::Int64],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "base".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 1,
                    name: "new_val".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 2,
                    name: "tmp".into(),
                    ty: TyKind::Void,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_obj_store_ptr".into(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(24),
                            MirOperand::ConstInt(runtime::TAG_OBJECT),
                            MirOperand::Local(1),
                            MirOperand::ConstInt(runtime::ARC_STORE_FLAG_SKIP_RELEASE_OLD),
                            MirOperand::ConstInt(2),
                        ],
                        arg_types: vec![TyKind::Int64; 6],
                        ret_ty: TyKind::Void,
                    },
                )],
                terminator: Some(MirTerminator::Return(MirOperand::ConstInt(0))),
            }],
            moved_locals: HashSet::new(),
            is_closure_body: false,
            is_async_resume: false,
        };

        let list_store_fn = MirFunction {
            name: "list_store_flags2".into(),
            sig: MirFuncSig {
                params: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "xs".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 1,
                    name: "idx".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 2,
                    name: "new_val".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 3,
                    name: "tmp".into(),
                    ty: TyKind::Void,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_typed_list_store_ptr".into(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::Local(1),
                            MirOperand::ConstInt(runtime::TAG_OBJECT),
                            MirOperand::Local(2),
                            MirOperand::ConstInt(runtime::ARC_STORE_FLAG_SKIP_RELEASE_OLD),
                            MirOperand::ConstInt(2),
                        ],
                        arg_types: vec![TyKind::Int64; 6],
                        ret_ty: TyKind::Void,
                    },
                )],
                terminator: Some(MirTerminator::Return(MirOperand::ConstInt(0))),
            }],
            moved_locals: HashSet::new(),
            is_closure_body: false,
            is_async_resume: false,
        };

        let main_fn = MirFunction {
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
            moved_locals: HashSet::new(),
            is_closure_body: false,
            is_async_resume: false,
        };

        let mir = MirModule {
            functions: vec![obj_store_fn, list_store_fn, main_fn],
            externs: vec![],
            type_layouts: Default::default(),
        };

        let stats = crate::mir::low::SsccCompileStats {
            emitted: 3,
            eliminated_diffscc: 7,
            eliminated_fresh: 5,
            eliminated_unique: 2,
            eliminated_leaf: 11,
        };
        let meta = CodegenModuleMetadata {
            call_abis: None,
            sscc_compile_stats: stats,
        };

        let mut jit = JitCompiler::new_with_config(crate::CodegenRuntimeConfig {
            inline_arc_fast_paths: false,
            inline_list_release: false,
            ..crate::CodegenRuntimeConfig::default()
        })
        .unwrap();

        let _guard = runtime::runtime_counter_test_lock();
        runtime::runtime_counters_reset();
        runtime::runtime_counters_set_enabled(true);
        jit.compile_and_run_with_metadata(&mir, meta).unwrap();

        let after_main = runtime::runtime_counters_snapshot();
        assert_eq!(after_main.sscc_barriers_emitted, 3);
        assert_eq!(after_main.sscc_barriers_eliminated_diffscc, 7);
        assert_eq!(after_main.sscc_barriers_eliminated_fresh, 5);
        assert_eq!(after_main.sscc_barriers_eliminated_unique, 2);
        assert_eq!(after_main.sscc_barriers_eliminated_leaf, 11);

        let obj_store: extern "C" fn(i64, i64) -> i64 = unsafe {
            let fid = jit.inner.compiled_funcs["obj_store_flags2"];
            std::mem::transmute(jit.inner.module.get_finalized_function(fid))
        };
        let list_store: extern "C" fn(i64, i64, i64) -> i64 = unsafe {
            let fid = jit.inner.compiled_funcs["list_store_flags2"];
            std::mem::transmute(jit.inner.module.get_finalized_function(fid))
        };

        // 1. ObjStorePtr flags=2 (SKIP_RELEASE_OLD + moved new_val): old not released, new not retained.
        let holder_meta: [i64; 5] = [3301, 1, 0, 0, runtime::TAG_OBJECT];
        let leaf_meta: [i64; 4] = [3302, 0, runtime::META_NO_ARC_SLOTS, 0];
        let holder = runtime::talqor_obj_alloc_meta(holder_meta.as_ptr() as i64);
        let old_obj = runtime::talqor_obj_alloc_meta(leaf_meta.as_ptr() as i64);
        let new_obj = runtime::talqor_obj_alloc_meta(leaf_meta.as_ptr() as i64);
        unsafe {
            *((holder as *mut u8).add(24) as *mut i64) = old_obj;
        }
        assert_eq!(obj_store(holder, new_obj), 0);
        unsafe {
            assert_eq!((*(old_obj as *const runtime::TalqorObjectHeader)).ref_count, 1);
            assert_eq!((*(new_obj as *const runtime::TalqorObjectHeader)).ref_count, 1);
            assert_eq!(*((holder as *const u8).add(24) as *const i64), new_obj);
        }

        // 2. ObjStorePtr flags=2 on null base (check_null=2): moved new_val MUST be released!
        // Snapshot counters BEFORE `talqor_clear_exception()`, which also releases the exception
        // message string (`TAG_STRING`) and would otherwise add +1 to `arc_deallocations`.
        let moved_null_obj = runtime::talqor_obj_alloc_meta(leaf_meta.as_ptr() as i64);
        let before_null = runtime::runtime_counters_snapshot();
        assert_eq!(obj_store(0, moved_null_obj), 0);
        assert_eq!(runtime::talqor_has_exception(), 1);
        let after_null = runtime::runtime_counters_snapshot();
        assert_eq!(after_null.arc_deallocations - before_null.arc_deallocations, 1);
        runtime::talqor_clear_exception();

        // 3. TypedListStorePtr flags=2: in-bounds skips old release + new retain; OOB drops moved new_val.
        let xs = runtime::talqor_typed_list_with_capacity(runtime::TAG_OBJECT, 2);
        let list_old = runtime::talqor_obj_alloc_meta(leaf_meta.as_ptr() as i64);
        let list_new = runtime::talqor_obj_alloc_meta(leaf_meta.as_ptr() as i64);
        runtime::talqor_typed_list_push_ptr(xs, runtime::TAG_OBJECT, list_old, 0);
        assert_eq!(list_store(xs, 0, list_new), 0);
        unsafe {
            assert_eq!((*(list_old as *const runtime::TalqorObjectHeader)).ref_count, 1);
            assert_eq!((*(list_new as *const runtime::TalqorObjectHeader)).ref_count, 1);
        }
        let oob_moved = runtime::talqor_obj_alloc_meta(leaf_meta.as_ptr() as i64);
        let before_oob = runtime::runtime_counters_snapshot();
        assert_eq!(list_store(xs, 99, oob_moved), 0);
        let after_oob = runtime::runtime_counters_snapshot();
        assert_eq!(after_oob.arc_deallocations - before_oob.arc_deallocations, 1);

        runtime::runtime_counters_set_enabled(false);
        drop(_guard);

        runtime::talqor_arc_release(runtime::TAG_OBJECT, old_obj);
        runtime::talqor_arc_release(runtime::TAG_OBJECT, list_old);
        runtime::talqor_arc_release(runtime::TAG_OBJECT, holder);
        runtime::talqor_arc_release(runtime::TAG_LIST, xs);
    }
}
