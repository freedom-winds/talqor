//! LLVM backend — alternative object-file emitter for Talqor MIR.
//!
//! Gated behind the `llvm` cargo feature (ADR 0002). Semantics are fixed at
//! MIR; this module is only responsible for translating MIR into LLVM IR and
//! printing LLVM IR and asking the host `clang` to assemble it into a native
//! object file. It shares the same runtime ABI as the Cranelift AOT backend,
//! so the downstream linker step (driven by `talqor-cli`) is unchanged.
//!
//! Structural correspondence to `codegen::mod.rs` is intentional — every
//! MIR rvalue / terminator / runtime function has a 1:1 mapping so the two
//! backends stay in lockstep as MIR evolves.

#![cfg(feature = "llvm")]

use std::collections::HashMap;
use std::env;
use std::path::{Path, PathBuf};
use std::process::Command;

use inkwell::attributes::{Attribute, AttributeLoc};
use inkwell::context::Context;
use inkwell::module::{Linkage, Module};
use inkwell::types::{BasicMetadataTypeEnum, FunctionType};
use inkwell::values::FunctionValue;

use crate::mir::MirModule;
use crate::{LlvmCodegenOptions, LlvmCpuTarget};

// ---------------------------------------------------------------------------
// Public entry point
// ---------------------------------------------------------------------------

pub struct LlvmCompiler;

impl LlvmCompiler {
    /// Compile `mir` to an object file at `output`.
    ///
    /// The object file exports `__talqor_main` with `external` linkage and
    /// imports all `talqor_*` runtime symbols + any user-declared
    /// `extern "C"` functions — identical to the Cranelift AOT contract so
    /// the same linker wrapper handles both.
    pub fn compile_to_object(
        mir: &MirModule,
        output: &Path,
        options: &LlvmCodegenOptions,
    ) -> Result<(), String> {
        Self::compile_to_object_with_config(
            mir,
            output,
            options,
            crate::CodegenRuntimeConfig::default(),
        )
    }

    pub fn compile_to_object_with_config(
        mir: &MirModule,
        output: &Path,
        options: &LlvmCodegenOptions,
        codegen_cfg: crate::CodegenRuntimeConfig,
    ) -> Result<(), String> {
        Self::compile_to_object_with_metadata(
            mir,
            output,
            options,
            codegen_cfg,
            super::CodegenModuleMetadata::default(),
        )
    }

    pub fn compile_to_object_with_metadata(
        mir: &MirModule,
        output: &Path,
        options: &LlvmCodegenOptions,
        codegen_cfg: crate::CodegenRuntimeConfig,
        metadata: super::CodegenModuleMetadata<'_>,
    ) -> Result<(), String> {
        let context = Context::create();
        compile_in_context(&context, mir, output, options, codegen_cfg, metadata)
    }
}

fn compile_in_context<'ctx>(
    context: &'ctx Context,
    mir: &MirModule,
    output: &Path,
    options: &LlvmCodegenOptions,
    codegen_cfg: crate::CodegenRuntimeConfig,
    metadata: super::CodegenModuleMetadata<'_>,
) -> Result<(), String> {
    let module = lower_module_in_context_with_metadata(context, mir, codegen_cfg, metadata)?;
    emit_object(&module, output, options)
}

#[cfg(test)]
pub(super) fn lower_module_in_context<'ctx>(
    context: &'ctx Context,
    mir: &MirModule,
) -> Result<Module<'ctx>, String> {
    lower_module_in_context_with_metadata(
        context,
        mir,
        crate::CodegenRuntimeConfig::default(),
        super::CodegenModuleMetadata::default(),
    )
}

#[cfg(test)]
pub(super) fn lower_module_in_context_with_config<'ctx>(
    context: &'ctx Context,
    mir: &MirModule,
    codegen_cfg: crate::CodegenRuntimeConfig,
) -> Result<Module<'ctx>, String> {
    lower_module_in_context_with_metadata(
        context,
        mir,
        codegen_cfg,
        super::CodegenModuleMetadata::default(),
    )
}

pub(super) fn lower_module_in_context_with_metadata<'ctx>(
    context: &'ctx Context,
    mir: &MirModule,
    codegen_cfg: crate::CodegenRuntimeConfig,
    metadata: super::CodegenModuleMetadata<'_>,
) -> Result<Module<'ctx>, String> {
    let (mut low_mod, mut low_timings) =
        crate::mir::low::prepare_low_module_with_hazards_and_timings(
            mir,
            metadata.call_abis,
            None,
            crate::mir::low::LowPrepareOptions {
                sscc_elision_mode: metadata.effective_sscc_elision_mode(),
                collect_all_witness_sites: codegen_cfg.sscc_site_profile
                    || codegen_cfg.sscc_hazard_shadow,
                attach_bce_proofs: true,
            },
            crate::mir::low::LowPrepareHazardOptions {
                sscc_unsafe_hazard: codegen_cfg.sscc_unsafe_hazard,
                sscc_hazard_shadow: codegen_cfg.sscc_hazard_shadow,
            },
            codegen_cfg.skip_low_verifier,
        )?;
    if codegen_cfg.br_live_root_filter && !codegen_cfg.cycle_collector.is_sscc_family() {
        let (_, br_us, br_verify_us) = crate::mir::low::apply_br_live_root_filter_with_options(
            &mut low_mod,
            metadata.call_abis,
            codegen_cfg.skip_low_verifier,
        )?;
        low_timings.br_filter_us = low_timings.br_filter_us.saturating_add(br_us);
        low_timings.low_verify_us = low_timings.low_verify_us.saturating_add(br_verify_us);
        low_timings.total_us = low_timings
            .total_us
            .saturating_add(br_us)
            .saturating_add(br_verify_us);
    }
    crate::mir::low::record_codegen_low_prepare_timings(low_timings);
    if metadata.sscc_compile_stats.total() > 0 {
        low_mod.sscc_compile_stats = metadata.sscc_compile_stats;
    }
    crate::mir::low::record_low_codegen_counts(low_mod.functions.len(), 0);
    super::report_low_codegen_selection(low_mod.functions.len());
    let sscc_flags = super::low_clif::LowSsccCodegenFlags {
        compress_scc: codegen_cfg.sscc_compress_scc,
        diag_cycles: codegen_cfg.sscc_diag_cycles,
        site_profile: codegen_cfg.sscc_site_profile,
        hazard_shadow: codegen_cfg.sscc_hazard_shadow,
    };
    super::low_llvm::lower_low_module_in_context(context, &low_mod, codegen_cfg, sscc_flags)
}


// ---------------------------------------------------------------------------
// Shared LLVM Runtime Function Declarations (used by low_llvm)
// ---------------------------------------------------------------------------

pub(super) fn declare_standard_runtime_functions<'ctx>(
    ctx: &'ctx Context,
    module: &Module<'ctx>,
    runtime_funcs: &mut HashMap<String, FunctionValue<'ctx>>,
) {
    // (name, param tys, optional return ty). Keep this list in sync with
    // the Cranelift rt_sigs table in `codegen::mod`; both backends
    // declare the same runtime surface.
    #[derive(Copy, Clone)]
    enum RtTy {
        I64,
        F64,
    }

    let i64t = ctx.i64_type();
    let f64t = ctx.f64_type();
    let to_param = |t: RtTy| -> BasicMetadataTypeEnum<'ctx> {
        match t {
            RtTy::I64 => BasicMetadataTypeEnum::IntType(i64t),
            RtTy::F64 => BasicMetadataTypeEnum::FloatType(f64t),
        }
    };

    let full: &[(&str, &[RtTy], Option<RtTy>)] = &[
        // Object operations
        ("talqor_obj_new", &[RtTy::I64, RtTy::I64], Some(RtTy::I64)),
        (
            "talqor_struct_new",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        ("talqor_obj_alloc_meta", &[RtTy::I64], Some(RtTy::I64)),
        (
            "talqor_struct_box_meta",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_struct_unbox_meta",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        ("talqor_null_obj_error", &[], None),
        ("talqor_obj_get", &[RtTy::I64, RtTy::I64], Some(RtTy::I64)),
        (
            "talqor_obj_get_f64",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::F64),
        ),
        (
            "talqor_obj_get_tag",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        ("talqor_obj_set", &[RtTy::I64, RtTy::I64, RtTy::I64], None),
        (
            "talqor_obj_set_f64",
            &[RtTy::I64, RtTy::I64, RtTy::F64],
            None,
        ),
        (
            "talqor_obj_set_tag",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        ("talqor_obj_clone", &[RtTy::I64], Some(RtTy::I64)),
        // Milestone 2A fixed-layout object & stack-struct intrinsic fallbacks
        (
            "talqor_intrinsic_obj_alloc_fixed",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_struct_stack_alloc",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_mem_load_i64",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_mem_load_f64",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            Some(RtTy::F64),
        ),
        (
            "talqor_intrinsic_mem_store_i64",
            &[RtTy::I64, RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_intrinsic_mem_store_f64",
            &[RtTy::I64, RtTy::I64, RtTy::F64, RtTy::I64],
            None,
        ),
        (
            "talqor_intrinsic_obj_load_ptr",
            &[RtTy::I64, RtTy::I64, RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_obj_store_ptr",
            &[
                RtTy::I64,
                RtTy::I64,
                RtTy::I64,
                RtTy::I64,
                RtTy::I64,
                RtTy::I64,
            ],
            None,
        ),
        (
            "talqor_intrinsic_obj_store_any",
            &[
                RtTy::I64,
                RtTy::I64,
                RtTy::I64,
                RtTy::I64,
                RtTy::I64,
                RtTy::I64,
            ],
            None,
        ),
        (
            "talqor_intrinsic_struct_box",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_struct_unbox",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_intrinsic_ptr_offset",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        // List operations
        ("talqor_list_new", &[], Some(RtTy::I64)),
        ("talqor_list_with_capacity", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_list_push", &[RtTy::I64, RtTy::I64, RtTy::I64], None),
        ("talqor_list_push_f64", &[RtTy::I64, RtTy::F64], None),
        ("talqor_list_len", &[RtTy::I64], Some(RtTy::I64)),
        (
            "talqor_list_get_tag",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_list_get_data",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_list_get_data_f64",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::F64),
        ),
        (
            "talqor_list_set",
            &[RtTy::I64, RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_list_set_f64",
            &[RtTy::I64, RtTy::I64, RtTy::F64],
            None,
        ),
        (
            "talqor_list_slice",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        // Milestone 2B unboxed typed list runtime & intrinsic fallbacks
        (
            "talqor_typed_list_with_capacity",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_typed_list_fill_i64",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_typed_list_fill_f64",
            &[RtTy::F64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_list_fill_dynamic",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        ("talqor_typed_list_push_i64", &[RtTy::I64, RtTy::I64], None),
        ("talqor_typed_list_push_f64", &[RtTy::I64, RtTy::F64], None),
        (
            "talqor_typed_list_push_ptr",
            &[RtTy::I64, RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_list_clone_to_dynamic",
            &[RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_list_clone_to_typed",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_list_cast_from_tagged",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_infer_erased_any_tag",
            &[RtTy::I64],
            Some(RtTy::I64),
        ),
        ("talqor_negative_repeat_error", &[], None),
        (
            "talqor_intrinsic_typed_list_load_i64",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_typed_list_load_f64",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            Some(RtTy::F64),
        ),
        (
            "talqor_intrinsic_typed_list_load_ptr",
            &[RtTy::I64, RtTy::I64, RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_typed_list_store_i64",
            &[RtTy::I64, RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_intrinsic_typed_list_store_f64",
            &[RtTy::I64, RtTy::I64, RtTy::F64, RtTy::I64],
            None,
        ),
        (
            "talqor_intrinsic_typed_list_store_ptr",
            &[
                RtTy::I64,
                RtTy::I64,
                RtTy::I64,
                RtTy::I64,
                RtTy::I64,
                RtTy::I64,
            ],
            None,
        ),
        // Tuple operations
        ("talqor_tuple_new", &[RtTy::I64], Some(RtTy::I64)),
        (
            "talqor_tuple_set",
            &[RtTy::I64, RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_tuple_set_f64",
            &[RtTy::I64, RtTy::I64, RtTy::F64],
            None,
        ),
        (
            "talqor_tuple_get_tag",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_tuple_get_data",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_tuple_get_data_f64",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::F64),
        ),
        ("talqor_tuple_len", &[RtTy::I64], Some(RtTy::I64)),
        // Dict operations
        ("talqor_dict_new", &[], Some(RtTy::I64)),
        (
            "talqor_dict_set",
            &[RtTy::I64, RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_dict_set_f64",
            &[RtTy::I64, RtTy::I64, RtTy::F64],
            None,
        ),
        (
            "talqor_dict_get_tag",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_dict_get_data",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_dict_get_data_f64",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::F64),
        ),
        ("talqor_dict_len", &[RtTy::I64], Some(RtTy::I64)),
        // Vector operations
        ("talqor_vec_new", &[], Some(RtTy::I64)),
        ("talqor_vec_with_capacity", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_vec_push", &[RtTy::I64, RtTy::F64], None),
        ("talqor_vec_get", &[RtTy::I64, RtTy::I64], Some(RtTy::F64)),
        ("talqor_vec_set", &[RtTy::I64, RtTy::I64, RtTy::F64], None),
        ("talqor_vec_len", &[RtTy::I64], Some(RtTy::I64)),
        // v1.4 runtime intrinsic fallbacks
        (
            "talqor_intrinsic_list_len_known",
            &[RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_list_push_reserved",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_intrinsic_list_iter_next_fast",
            &[RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_list_get_data_fused_i64",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_buffer_i64_new",
            &[RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_buffer_i64_push_unchecked",
            &[RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_intrinsic_buffer_i64_load_unchecked",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_buffer_i64_clear",
            &[RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_buffer_f64_new",
            &[RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_buffer_f64_push_unchecked",
            &[RtTy::I64, RtTy::F64],
            None,
        ),
        (
            "talqor_intrinsic_buffer_f64_load_unchecked",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::F64),
        ),
        (
            "talqor_intrinsic_buffer_bool_new",
            &[RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_buffer_bool_push_unchecked",
            &[RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_intrinsic_buffer_bool_load_unchecked",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_list_pipeline_fusion_hit",
            &[RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_vector_len_known",
            &[RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_vector_get_unchecked_guarded",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::F64),
        ),
        (
            "talqor_intrinsic_vector_load_unchecked",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::F64),
        ),
        (
            "talqor_intrinsic_string_builder_new",
            &[RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_string_builder_append_literal",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_string_builder_append_value",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_string_builder_append_int",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_string_builder_append_decorated_int",
            &[
                RtTy::I64,
                RtTy::I64,
                RtTy::I64,
                RtTy::I64,
                RtTy::I64,
                RtTy::I64,
            ],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_string_builder_append_float",
            &[RtTy::I64, RtTy::F64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_string_builder_append_bool",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_string_builder_len",
            &[RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_string_builder_clear",
            &[RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_string_builder_finish",
            &[RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_task_elision_hit",
            &[RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_intrinsic_json_literal_specialization_hit",
            &[RtTy::I64],
            Some(RtTy::I64),
        ),
        ("talqor_task_note_await_ready", &[], None),
        ("talqor_task_note_await_pending", &[], None),
        ("talqor_task_note_await_error", &[], None),
        // Closure operations
        (
            "talqor_closure_new",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        ("talqor_closure_get_func", &[RtTy::I64], Some(RtTy::I64)),
        (
            "talqor_closure_get_env",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_closure_set_env",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_closure_set_env_tag",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        // Iterator operations
        ("talqor_iter_begin", &[], None),
        ("talqor_iter_yield", &[RtTy::I64, RtTy::I64], None),
        ("talqor_iter_yield_f64", &[RtTy::F64], None),
        ("talqor_iter_end", &[], Some(RtTy::I64)),
        ("talqor_iter_from_list", &[RtTy::I64], Some(RtTy::I64)),
        (
            "talqor_iter_from_range",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        ("talqor_iter_has_next", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_iter_next_tag", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_iter_next_data", &[RtTy::I64], Some(RtTy::I64)),
        // Exception operations
        ("talqor_raise", &[RtTy::I64], None),
        ("talqor_has_exception", &[], Some(RtTy::I64)),
        ("talqor_get_exception", &[], Some(RtTy::I64)),
        ("talqor_clear_exception", &[], None),
        ("talqor_giveup", &[RtTy::I64], None),
        // Print operations (Phase 1 legacy)
        ("talqor_print_int", &[RtTy::I64], None),
        ("talqor_print_float", &[RtTy::F64], None),
        ("talqor_print_bool", &[RtTy::I64], None),
        ("talqor_print_str", &[RtTy::I64], None),
        // Write operations (Phase 2 multi-arg print)
        ("talqor_write_int", &[RtTy::I64], None),
        ("talqor_write_float", &[RtTy::F64], None),
        ("talqor_write_bool", &[RtTy::I64], None),
        ("talqor_write_str", &[RtTy::I64], None),
        ("talqor_write_obj", &[RtTy::I64], None),
        ("talqor_write_tagged", &[RtTy::I64, RtTy::I64], None),
        ("talqor_write_list", &[RtTy::I64], None),
        ("talqor_write_tuple", &[RtTy::I64], None),
        ("talqor_write_dict", &[RtTy::I64], None),
        ("talqor_write_vec", &[RtTy::I64], None),
        ("talqor_write_tensor", &[RtTy::I64], None),
        ("talqor_write_space", &[], None),
        ("talqor_write_newline", &[], None),
        // String operations
        ("talqor_str_from_int", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_str_from_float", &[RtTy::F64], Some(RtTy::I64)),
        ("talqor_str_from_bool", &[RtTy::I64], Some(RtTy::I64)),
        (
            "talqor_str_concat",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        ("talqor_str_lit", &[RtTy::I64, RtTy::I64], Some(RtTy::I64)),
        (
            "talqor_str_lit_immortal",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        ("talqor_str_eq", &[RtTy::I64, RtTy::I64], Some(RtTy::I64)),
        ("talqor_str_len", &[RtTy::I64], Some(RtTy::I64)),
        // Milestone 2C module constants & string byte/char operations (ADR 0013 §4.1–§4.3)
        (
            "talqor_module_const_set",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        ("talqor_module_const_get", &[RtTy::I64], Some(RtTy::I64)),
        (
            "talqor_module_const_get_tag",
            &[RtTy::I64],
            Some(RtTy::I64),
        ),
        ("talqor_str_byte_len", &[RtTy::I64], Some(RtTy::I64)),
        (
            "talqor_str_byte_at",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_str_byte_slice",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_str_byte_slice_checked",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_str_char_at",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_set_any_arg_tag",
            &[RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_take_any_arg_tag",
            &[RtTy::I64],
            Some(RtTy::I64),
        ),
        ("talqor_set_any_ret_tag", &[RtTy::I64], None),
        ("talqor_take_any_ret_tag", &[], Some(RtTy::I64)),
        // Milestone 2D weak references & trial-deletion cycle collector (ADR 0013 §5.1–§5.2)
        (
            "talqor_weak_downgrade",
            &[RtTy::I64],
            Some(RtTy::I64),
        ),
        ("talqor_weak_load", &[RtTy::I64], Some(RtTy::I64)),
        (
            "talqor_obj_load_weak",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_obj_store_weak",
            &[RtTy::I64, RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        ("talqor_gc_collect", &[], Some(RtTy::I64)),
        ("talqor_gc_collect_if_pending", &[], Some(RtTy::I64)),
        ("talqor_sscc_oracle_bind", &[RtTy::I64, RtTy::I64], None),
        ("talqor_sscc_oracle_snapshot", &[RtTy::I64], None),
        // Milestone 3A/3C runtime configuration, counters & SSCC hooks (ADR 0014)
        (
            "talqor_rt_configure",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        ("talqor_rt_configure_sscc", &[RtTy::I64, RtTy::I64], None),
        ("talqor_rt_configure_sscc_ext", &[RtTy::I64, RtTy::I64], None),
        (
            "talqor_rt_configure_sscc_schedule",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_rt_configure_gc_budget",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        ("talqor_rt_apply_env_overrides", &[], None),
        ("talqor_runtime_counters_enable", &[RtTy::I64], None),
        ("talqor_runtime_counters_reset", &[], None),
        ("talqor_runtime_counters_print_json", &[], None),
        (
            "talqor_rt_configure_sscc_total_alloc_backstop",
            &[RtTy::I64],
            None,
        ),
        ("talqor_rt_configure_sscc_hazard", &[RtTy::I64], None),
        ("talqor_rt_finalize", &[], None),
        (
            "talqor_sscc_register_witness_sites",
            &[RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_sscc_register_site_profile",
            &[RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_sscc_site_profile_dump",
            &[RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_sscc_register_hazard_sites",
            &[RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_sscc_hazard_shadow_probe",
            &[
                RtTy::I64,
                RtTy::I64,
                RtTy::I64,
                RtTy::I64,
                RtTy::I64,
                RtTy::I64,
            ],
            None,
        ),
        ("talqor_sscc_record_witness", &[RtTy::I64, RtTy::I64], None),
        (
            "talqor_sscc_record_witness_site",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_sscc_record_witness_deferred",
            &[RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_sscc_release_and_guard_compressed",
            &[RtTy::I64, RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_sscc_enter_inline_mut",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        ("talqor_sscc_exit_inline_mut", &[], None),
        (
            "talqor_rt_record_sscc_compile_stats",
            &[RtTy::I64, RtTy::I64, RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        // Math / builtins
        ("talqor_pow_int", &[RtTy::I64, RtTy::I64], Some(RtTy::I64)),
        ("talqor_int_decimal_len", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_pow_float", &[RtTy::F64, RtTy::F64], Some(RtTy::F64)),
        ("talqor_fmod", &[RtTy::F64, RtTy::F64], Some(RtTy::F64)),
        (
            "talqor_range",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        ("talqor_len", &[RtTy::I64, RtTy::I64], Some(RtTy::I64)),
        ("talqor_type_of", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_int_cast", &[RtTy::I64, RtTy::I64], Some(RtTy::I64)),
        (
            "talqor_float_cast",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::F64),
        ),
        ("talqor_append", &[RtTy::I64, RtTy::I64, RtTy::I64], None),
        ("talqor_arc_retain", &[RtTy::I64, RtTy::I64], None),
        ("talqor_arc_release", &[RtTy::I64, RtTy::I64], None),
        (
            "talqor_arc_release_live_root_filtered",
            &[RtTy::I64, RtTy::I64],
            None,
        ),
        ("talqor_flush", &[], None),
        // Stdlib: math
        ("talqor_math_sqrt", &[RtTy::F64], Some(RtTy::F64)),
        ("talqor_math_sin", &[RtTy::F64], Some(RtTy::F64)),
        ("talqor_math_cos", &[RtTy::F64], Some(RtTy::F64)),
        ("talqor_math_tan", &[RtTy::F64], Some(RtTy::F64)),
        ("talqor_math_asin", &[RtTy::F64], Some(RtTy::F64)),
        ("talqor_math_acos", &[RtTy::F64], Some(RtTy::F64)),
        ("talqor_math_atan", &[RtTy::F64], Some(RtTy::F64)),
        (
            "talqor_math_atan2",
            &[RtTy::F64, RtTy::F64],
            Some(RtTy::F64),
        ),
        ("talqor_math_log", &[RtTy::F64], Some(RtTy::F64)),
        ("talqor_math_log10", &[RtTy::F64], Some(RtTy::F64)),
        ("talqor_math_log2", &[RtTy::F64], Some(RtTy::F64)),
        ("talqor_math_exp", &[RtTy::F64], Some(RtTy::F64)),
        ("talqor_math_floor", &[RtTy::F64], Some(RtTy::F64)),
        ("talqor_math_ceil", &[RtTy::F64], Some(RtTy::F64)),
        ("talqor_math_round", &[RtTy::F64], Some(RtTy::F64)),
        ("talqor_math_abs_f64", &[RtTy::F64], Some(RtTy::F64)),
        ("talqor_math_abs_i64", &[RtTy::I64], Some(RtTy::I64)),
        (
            "talqor_math_min_i64",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_math_max_i64",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_math_min_f64",
            &[RtTy::F64, RtTy::F64],
            Some(RtTy::F64),
        ),
        (
            "talqor_math_max_f64",
            &[RtTy::F64, RtTy::F64],
            Some(RtTy::F64),
        ),
        // Stdlib: string
        ("talqor_str_upper", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_str_lower", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_str_trim", &[RtTy::I64], Some(RtTy::I64)),
        (
            "talqor_str_contains",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_str_starts_with",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_str_ends_with",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_str_replace",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        ("talqor_str_split", &[RtTy::I64, RtTy::I64], Some(RtTy::I64)),
        // Stdlib: io
        ("talqor_io_read_line", &[], Some(RtTy::I64)),
        ("talqor_io_read_file", &[RtTy::I64], Some(RtTy::I64)),
        (
            "talqor_io_write_file",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        ("talqor_io_file_exists", &[RtTy::I64], Some(RtTy::I64)),
        // Stdlib: json / sys / path / scientific kernels / brook
        ("talqor_json_loads_object", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_json_loads_array", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_json_dumps_dict", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_json_dumps_list", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_json_pretty_dict", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_json_pretty_list", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_sys_arg_count", &[], Some(RtTy::I64)),
        ("talqor_sys_arg_at", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_sys_cwd", &[], Some(RtTy::I64)),
        ("talqor_sys_env", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_path_join", &[RtTy::I64, RtTy::I64], Some(RtTy::I64)),
        ("talqor_path_basename", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_path_dirname", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_path_stem", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_path_extension", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_path_normalize", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_time_now_ns", &[], Some(RtTy::I64)),
        ("talqor_time_now_ms", &[], Some(RtTy::I64)),
        ("talqor_time_now_unix", &[], Some(RtTy::F64)),
        ("talqor_time_sleep_ms", &[RtTy::I64], None),
        ("talqor_hash_sha1", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_hash_sha256", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_vec_from_list", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_vec_sum", &[RtTy::I64], Some(RtTy::F64)),
        ("talqor_vec_mean", &[RtTy::I64], Some(RtTy::F64)),
        ("talqor_vec_dot", &[RtTy::I64, RtTy::I64], Some(RtTy::F64)),
        ("talqor_vec_add", &[RtTy::I64, RtTy::I64], Some(RtTy::I64)),
        ("talqor_vec_sub", &[RtTy::I64, RtTy::I64], Some(RtTy::I64)),
        ("talqor_vec_scale", &[RtTy::I64, RtTy::F64], Some(RtTy::I64)),
        ("talqor_vec_std", &[RtTy::I64], Some(RtTy::F64)),
        (
            "talqor_tensor_from_list",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_tensor_from_list_grad",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        ("talqor_tensor_zeros", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_tensor_ones", &[RtTy::I64], Some(RtTy::I64)),
        (
            "talqor_tensor_randn",
            &[RtTy::I64, RtTy::I64, RtTy::F64],
            Some(RtTy::I64),
        ),
        ("talqor_tensor_data", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_tensor_shape", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_tensor_rank", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_tensor_numel", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_tensor_item", &[RtTy::I64], Some(RtTy::F64)),
        (
            "talqor_tensor_reshape",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_tensor_view",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_tensor_transpose",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_tensor_slice",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_tensor_broadcast_to",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        ("talqor_tensor_contiguous", &[RtTy::I64], Some(RtTy::I64)),
        (
            "talqor_tensor_add",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_tensor_sub",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_tensor_mul",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_tensor_div",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_tensor_scale",
            &[RtTy::I64, RtTy::F64],
            Some(RtTy::I64),
        ),
        (
            "talqor_tensor_matmul",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        ("talqor_tensor_mean", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_tensor_relu", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_tensor_sigmoid", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_tensor_softmax", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_tensor_gelu", &[RtTy::I64], Some(RtTy::I64)),
        (
            "talqor_tensor_conv2d_valid",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_tensor_embedding",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_tensor_layernorm",
            &[RtTy::I64, RtTy::I64, RtTy::I64, RtTy::F64],
            Some(RtTy::I64),
        ),
        (
            "talqor_tensor_rmsnorm",
            &[RtTy::I64, RtTy::I64, RtTy::F64],
            Some(RtTy::I64),
        ),
        (
            "talqor_tensor_dropout",
            &[RtTy::I64, RtTy::F64, RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        ("talqor_tensor_requires_grad", &[RtTy::I64], Some(RtTy::I64)),
        (
            "talqor_tensor_set_requires_grad",
            &[RtTy::I64, RtTy::I64],
            None,
        ),
        ("talqor_tensor_parameter", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_tensor_module_new", &[], Some(RtTy::I64)),
        (
            "talqor_tensor_module_add_parameter",
            &[RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_tensor_module_parameters",
            &[RtTy::I64],
            Some(RtTy::I64),
        ),
        ("talqor_tensor_backward", &[RtTy::I64], None),
        ("talqor_tensor_zero_grad", &[RtTy::I64], None),
        ("talqor_tensor_grad", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_tensor_sgd_step", &[RtTy::I64, RtTy::F64], None),
        (
            "talqor_tensor_momentum_step",
            &[RtTy::I64, RtTy::I64, RtTy::F64, RtTy::F64],
            None,
        ),
        (
            "talqor_tensor_adam_step",
            &[
                RtTy::I64,
                RtTy::I64,
                RtTy::I64,
                RtTy::F64,
                RtTy::F64,
                RtTy::F64,
                RtTy::F64,
                RtTy::I64,
            ],
            None,
        ),
        (
            "talqor_tensor_adamw_step",
            &[
                RtTy::I64,
                RtTy::I64,
                RtTy::I64,
                RtTy::F64,
                RtTy::F64,
                RtTy::F64,
                RtTy::F64,
                RtTy::F64,
                RtTy::I64,
            ],
            None,
        ),
        (
            "talqor_tensor_mse",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_tensor_bce",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_tensor_cross_entropy",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        ("talqor_tensor_set_backend", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_tensor_get_backend", &[], Some(RtTy::I64)),
        ("talqor_tensor_backend_of", &[RtTy::I64], Some(RtTy::I64)),
        (
            "talqor_tensor_to_device",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        ("talqor_tensor_device_of", &[RtTy::I64], Some(RtTy::I64)),
        // Async task runtime
        (
            "talqor_task_new",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_task_new_with_ptrs",
            &[RtTy::I64, RtTy::I64, RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        ("talqor_task_get_state", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_task_set_state", &[RtTy::I64, RtTy::I64], None),
        (
            "talqor_task_set_local_i64",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_task_set_local_ptr",
            &[RtTy::I64, RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_task_get_local_ptr",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_task_get_local_i64",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_task_set_local_f64",
            &[RtTy::I64, RtTy::I64, RtTy::F64],
            None,
        ),
        (
            "talqor_task_get_local_f64",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::F64),
        ),
        ("talqor_task_set_awaiting", &[RtTy::I64, RtTy::I64], None),
        ("talqor_task_get_awaiting", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_task_propagate_error", &[RtTy::I64], None),
        (
            "talqor_task_await_result",
            &[RtTy::I64, RtTy::I64],
            Some(RtTy::I64),
        ),
        (
            "talqor_task_set_result_i64",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        ("talqor_task_set_result_f64", &[RtTy::I64, RtTy::F64], None),
        ("talqor_task_get_result_i64", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_task_get_result_f64", &[RtTy::I64], Some(RtTy::F64)),
        ("talqor_task_get_status", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_task_poll", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_task_cancel", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_task_run", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_timer_new", &[RtTy::I64], Some(RtTy::I64)),
        ("talqor_io_read_line_async", &[], Some(RtTy::I64)),
        ("talqor_brook_new", &[RtTy::I64], Some(RtTy::I64)),
        (
            "talqor_brook_text",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_brook_text_method",
            &[RtTy::I64, RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_brook_html_method",
            &[RtTy::I64, RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_brook_json_object",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_brook_json_object_method",
            &[RtTy::I64, RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_brook_json_array",
            &[RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        (
            "talqor_brook_json_array_method",
            &[RtTy::I64, RtTy::I64, RtTy::I64, RtTy::I64],
            None,
        ),
        ("talqor_brook_run", &[RtTy::I64], None),
    ];

    let nounwind_attr =
        ctx.create_enum_attribute(Attribute::get_named_enum_kind_id("nounwind"), 0);
    let cold_attr = ctx.create_enum_attribute(Attribute::get_named_enum_kind_id("cold"), 0);
    let noinline_attr =
        ctx.create_enum_attribute(Attribute::get_named_enum_kind_id("noinline"), 0);
    let apply_rt_attrs = |name: &str, fn_val: FunctionValue<'ctx>| {
        fn_val.add_attribute(AttributeLoc::Function, nounwind_attr);
        if matches!(
            name,
            "talqor_sscc_record_witness"
                | "talqor_sscc_record_witness_site"
                | "talqor_sscc_record_witness_deferred"
                | "talqor_arc_release"
                | "talqor_arc_release_live_root_filtered"
                | "talqor_raise"
                | "talqor_giveup"
                | "talqor_null_obj_error"
        ) {
            fn_val.add_attribute(AttributeLoc::Function, cold_attr);
            fn_val.add_attribute(AttributeLoc::Function, noinline_attr);
        }
    };

    for (name, params, ret) in full {
        let param_tys: Vec<BasicMetadataTypeEnum<'ctx>> =
            params.iter().copied().map(to_param).collect();
        let fn_ty: FunctionType<'ctx> = match ret {
            Some(RtTy::I64) => i64t.fn_type(&param_tys, false),
            Some(RtTy::F64) => f64t.fn_type(&param_tys, false),
            None => ctx.void_type().fn_type(&param_tys, false),
        };
        let fn_val = module.add_function(name, fn_ty, Some(Linkage::External));
        apply_rt_attrs(name, fn_val);
        runtime_funcs.insert((*name).to_string(), fn_val);
    }

    #[cfg(feature = "python")]
    {
        let py_full: &[(&str, &[RtTy], Option<RtTy>)] = &[
            ("talqor_py_import", &[RtTy::I64], Some(RtTy::I64)),
            (
                "talqor_py_call",
                &[RtTy::I64, RtTy::I64, RtTy::I64],
                Some(RtTy::I64),
            ),
            (
                "talqor_py_call_func",
                &[RtTy::I64, RtTy::I64],
                Some(RtTy::I64),
            ),
            (
                "talqor_py_getattr",
                &[RtTy::I64, RtTy::I64],
                Some(RtTy::I64),
            ),
            (
                "talqor_py_setattr",
                &[RtTy::I64, RtTy::I64, RtTy::I64],
                Some(RtTy::I64),
            ),
            ("talqor_py_to_int", &[RtTy::I64], Some(RtTy::I64)),
            ("talqor_py_to_float", &[RtTy::I64], Some(RtTy::F64)),
            ("talqor_py_to_str", &[RtTy::I64], Some(RtTy::I64)),
            ("talqor_py_to_bool", &[RtTy::I64], Some(RtTy::I64)),
            ("talqor_py_to_list", &[RtTy::I64], Some(RtTy::I64)),
            ("talqor_py_to_dict", &[RtTy::I64], Some(RtTy::I64)),
            ("talqor_py_from_int", &[RtTy::I64], Some(RtTy::I64)),
            ("talqor_py_from_float", &[RtTy::F64], Some(RtTy::I64)),
            ("talqor_py_from_str", &[RtTy::I64], Some(RtTy::I64)),
            ("talqor_py_from_bool", &[RtTy::I64], Some(RtTy::I64)),
            ("talqor_py_from_list", &[RtTy::I64], Some(RtTy::I64)),
            ("talqor_py_from_dict", &[RtTy::I64], Some(RtTy::I64)),
        ];

        for (name, params, ret) in py_full {
            let param_tys: Vec<BasicMetadataTypeEnum<'ctx>> =
                params.iter().copied().map(to_param).collect();
            let fn_ty: FunctionType<'ctx> = match ret {
                Some(RtTy::I64) => i64t.fn_type(&param_tys, false),
                Some(RtTy::F64) => f64t.fn_type(&param_tys, false),
                None => ctx.void_type().fn_type(&param_tys, false),
            };
            let fn_val = module.add_function(name, fn_ty, Some(Linkage::External));
            apply_rt_attrs(name, fn_val);
            runtime_funcs.insert((*name).to_string(), fn_val);
        }
    }
}

// ---------------------------------------------------------------------------
// Object file emission via clang
// ---------------------------------------------------------------------------

fn emit_object(
    module: &Module<'_>,
    output: &Path,
    options: &LlvmCodegenOptions,
) -> Result<(), String> {
    let ir_path = output.with_extension("ll");
    module
        .print_to_file(&ir_path)
        .map_err(|e| format!("write llvm ir: {}", e.to_string()))?;

    let clang = find_clang().ok_or_else(|| {
        "cannot find clang for LLVM backend; set LLVM_SYS_180_PREFIX or put clang in PATH"
            .to_string()
    })?;

    let mut command = Command::new(&clang);
    command.args(clang_args_for_object_emission(&ir_path, output, options));
    let result = command
        .output()
        .map_err(|e| format!("invoke clang '{}': {}", clang.display(), e))?;

    if result.status.success() {
        if std::env::var_os("TALQOR_KEEP_LLVM_IR").is_none() {
            let _ = std::fs::remove_file(&ir_path);
        }
        return Ok(());
    }

    Err(format!(
        "clang object emission failed:\n{}{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    ))
}

/// Resolve the `clang` executable used for LLVM ThinLTO / object linking, honoring
/// the `TALQOR_LLVM_CLANG` override when set to an existing file.
pub fn resolve_llvm_clang_path() -> Option<PathBuf> {
    find_clang()
}

fn find_clang() -> Option<PathBuf> {
    if let Some(override_clang) = env::var_os("TALQOR_LLVM_CLANG") {
        let candidate = PathBuf::from(override_clang);
        if candidate.exists() {
            return Some(candidate);
        }
    }
    let prefix = PathBuf::from(env!("TALQOR_LLVM_PREFIX"));
    let candidate = if cfg!(windows) {
        prefix.join("bin").join("clang.exe")
    } else {
        prefix.join("bin").join("clang")
    };
    if candidate.exists() {
        return Some(candidate);
    }

    let path_var = env::var_os("PATH")?;
    for dir in env::split_paths(&path_var) {
        let candidate = if cfg!(windows) {
            dir.join("clang.exe")
        } else {
            dir.join("clang")
        };
        if candidate.exists() {
            return Some(candidate);
        }
    }

    None
}

fn clang_args_for_object_emission(
    ir_path: &Path,
    output: &Path,
    options: &LlvmCodegenOptions,
) -> Vec<String> {
    let mut args = vec![
        options.opt_level.as_flag().to_string(),
        "-c".to_string(),
        "-x".to_string(),
        "ir".to_string(),
        ir_path.display().to_string(),
    ];

    match &options.cpu {
        LlvmCpuTarget::Generic => {}
        LlvmCpuTarget::Native => {
            args.push("-march=native".to_string());
            args.push("-mtune=native".to_string());
        }
        LlvmCpuTarget::Named(name) => {
            args.push(format!("-mcpu={}", name));
        }
    }

    if options.fast_math {
        args.push("-ffast-math".to_string());
    }

    if let Some(flag) = options.lto.clang_flag() {
        args.push(flag.to_string());
    }

    if let Some(path) = &options.pgo_generate {
        if path.is_empty() {
            args.push("-fprofile-generate".to_string());
        } else {
            args.push(format!("-fprofile-generate={}", path));
        }
    }

    if let Some(path) = &options.pgo_use {
        args.push(format!("-fprofile-use={}", path));
    }

    args.push("-o".to_string());
    args.push(output.display().to_string());
    args
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use crate::{LlvmCodegenOptions, LlvmCpuTarget, LlvmLtoMode, LlvmOptLevel};

    use super::clang_args_for_object_emission;

    #[test]
    fn llvm_clang_args_stay_conservative_by_default() {
        let args = clang_args_for_object_emission(
            Path::new("input.ll"),
            Path::new("out.o"),
            &LlvmCodegenOptions::default(),
        );
        assert!(args.contains(&"-O2".to_string()));
        assert!(!args.iter().any(|arg| arg.contains("native")));
        assert!(!args.iter().any(|arg| arg == "-ffast-math"));
    }

    #[test]
    fn llvm_clang_args_support_native_and_fast_math() {
        let args = clang_args_for_object_emission(
            Path::new("input.ll"),
            Path::new("out.o"),
            &LlvmCodegenOptions {
                opt_level: LlvmOptLevel::O3,
                cpu: LlvmCpuTarget::Native,
                fast_math: true,
                ..LlvmCodegenOptions::default()
            },
        );
        assert!(args.contains(&"-O3".to_string()));
        assert!(args.contains(&"-march=native".to_string()));
        assert!(args.contains(&"-mtune=native".to_string()));
        assert!(args.contains(&"-ffast-math".to_string()));
    }

    #[test]
    fn llvm_clang_args_support_named_cpu_targets() {
        let args = clang_args_for_object_emission(
            Path::new("input.ll"),
            Path::new("out.o"),
            &LlvmCodegenOptions {
                opt_level: LlvmOptLevel::O3,
                cpu: LlvmCpuTarget::Named("x86-64-v3".to_string()),
                fast_math: false,
                ..LlvmCodegenOptions::default()
            },
        );
        assert!(args.contains(&"-mcpu=x86-64-v3".to_string()));
    }

    #[test]
    fn llvm_clang_args_support_lto_and_pgo_controls() {
        let args = clang_args_for_object_emission(
            Path::new("input.ll"),
            Path::new("out.o"),
            &LlvmCodegenOptions {
                opt_level: LlvmOptLevel::O3,
                cpu: LlvmCpuTarget::Native,
                lto: LlvmLtoMode::Thin,
                pgo_generate: Some("target/profiles/%m.profraw".to_string()),
                pgo_use: Some("target/profiles/merged.profdata".to_string()),
                ..LlvmCodegenOptions::default()
            },
        );
        assert!(args.contains(&"-flto=thin".to_string()));
        assert!(args.contains(&"-fprofile-generate=target/profiles/%m.profraw".to_string()));
        assert!(args.contains(&"-fprofile-use=target/profiles/merged.profdata".to_string()));
    }

    #[test]
    fn llvm_clang_args_support_fat_lto() {
        let args = clang_args_for_object_emission(
            Path::new("input.ll"),
            Path::new("out.o"),
            &LlvmCodegenOptions {
                lto: LlvmLtoMode::Fat,
                ..LlvmCodegenOptions::default()
            },
        );
        assert!(args.contains(&"-flto".to_string()));
    }

    fn lower_mir_to_ir(mir: &crate::mir::MirModule) -> String {
        let ctx = inkwell::context::Context::create();
        let module = super::lower_module_in_context(&ctx, mir).expect("lower to verified llvm ir");
        module.print_to_string().to_string()
    }

    fn extract_llvm_fn<'a>(ir: &'a str, fn_name: &str) -> &'a str {
        let needle = format!("@{}(", fn_name);
        let mut offset = 0usize;
        let mut found_start = None;
        for line in ir.split_inclusive('\n') {
            if line.starts_with("define ") && line.contains(&needle) {
                found_start = Some(offset);
                break;
            }
            offset += line.len();
        }
        let start =
            found_start.unwrap_or_else(|| panic!("missing function {} in IR:\n{}", fn_name, ir));
        let rest = &ir[start..];
        let end = rest
            .find("\n}\n")
            .or_else(|| rest.find("\r\n}\r\n"))
            .or_else(|| rest.rfind('}'))
            .expect("closing brace of llvm function");
        &rest[..=end]
    }

    fn binop_function(
        name: &str,
        op: crate::ast::BinaryOp,
        lhs_ty: crate::hir::TyKind,
        rhs_ty: crate::hir::TyKind,
        ret_ty: crate::hir::TyKind,
    ) -> crate::mir::MirFunction {
        use crate::mir::*;
        MirFunction {
            name: name.into(),
            sig: MirFuncSig {
                params: vec![lhs_ty.clone(), rhs_ty.clone()],
                return_ty: ret_ty.clone(),
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "a".into(),
                    ty: lhs_ty,
                },
                MirLocal {
                    id: 1,
                    name: "b".into(),
                    ty: rhs_ty,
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
    fn llvm_lowers_typed_list_fast_paths_list_set_f64_and_nominal_arc_cleanup() {
        use crate::hir::TyKind;
        use crate::mir::*;

        let mir = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
                name: "typed_helper".into(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Int64,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "xs".into(),
                        ty: TyKind::list_of(TyKind::Int64),
                    },
                    MirLocal {
                        id: 1,
                        name: "node".into(),
                        ty: TyKind::Class("Node".into()),
                    },
                    MirLocal {
                        id: 2,
                        name: "maybe_node".into(),
                        ty: TyKind::nullable(TyKind::Class("Node".into())),
                    },
                    MirLocal {
                        id: 3,
                        name: "maybe_int".into(),
                        ty: TyKind::nullable(TyKind::Int64),
                    },
                    MirLocal {
                        id: 4,
                        name: "len".into(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 5,
                        name: "tmp".into(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign(
                            0,
                            MirRValue::RuntimeCall {
                                func: "talqor_list_new".into(),
                                args: vec![],
                                arg_types: vec![],
                                ret_ty: TyKind::list_of(TyKind::Int64),
                            },
                        ),
                        MirStmt::Assign(
                            1,
                            MirRValue::RuntimeCall {
                                func: "talqor_obj_new".into(),
                                args: vec![MirOperand::ConstInt(1), MirOperand::ConstInt(0)],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Class("Node".into()),
                            },
                        ),
                        MirStmt::Assign(
                            2,
                            MirRValue::RuntimeCall {
                                func: "talqor_obj_new".into(),
                                args: vec![MirOperand::ConstInt(1), MirOperand::ConstInt(0)],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::nullable(TyKind::Class("Node".into())),
                            },
                        ),
                        MirStmt::Assign(
                            3,
                            MirRValue::RuntimeCall {
                                func: "talqor_time_now_ns".into(),
                                args: vec![],
                                arg_types: vec![],
                                ret_ty: TyKind::nullable(TyKind::Int64),
                            },
                        ),
                        MirStmt::Assign(
                            4,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_list_len_known".into(),
                                args: vec![MirOperand::Local(0)],
                                arg_types: vec![TyKind::list_of(TyKind::Int64)],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            5,
                            MirRValue::RuntimeCall {
                                func: "talqor_list_set_f64".into(),
                                args: vec![
                                    MirOperand::Local(0),
                                    MirOperand::ConstInt(0),
                                    MirOperand::ConstFloat(2.5),
                                ],
                                arg_types: vec![
                                    TyKind::list_of(TyKind::Float64),
                                    TyKind::Int64,
                                    TyKind::Float64,
                                ],
                                ret_ty: TyKind::Void,
                            },
                        ),
                    ],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(4))),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: Default::default(),
            }],
        };

        let ir = lower_mir_to_ir(&mir);
        let body = extract_llvm_fn(&ir, "typed_helper");
        assert!(
            !body.contains("call i64 @talqor_intrinsic_list_len_known"),
            "expected typed list_len_known fast path to inline without runtime call:\n{}",
            body
        );
        assert!(
            body.contains("call void @talqor_list_set_f64(i64 "),
            "expected call to talqor_list_set_f64 in IR:\n{}",
            body
        );
        assert_eq!(
            body.matches("call void @talqor_arc_release(").count(),
            3,
            "expected ARC release for list[int], Class(Node), and Class(Node)? (excluding int?):\n{}",
            body
        );
    }

    #[test]
    fn llvm_lowers_io_read_line_async_runtime_call() {
        use crate::hir::TyKind;
        use crate::mir::*;

        let mir = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
                name: "__talqor_main".into(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Void,
                },
                locals: vec![MirLocal {
                    id: 0,
                    name: "task".into(),
                    ty: TyKind::Task,
                }],
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: vec![MirStmt::Assign(
                        0,
                        MirRValue::RuntimeCall {
                            func: "talqor_io_read_line_async".into(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::Task,
                        },
                    )],
                    terminator: Some(MirTerminator::ReturnVoid),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: Default::default(),
            }],
        };

        let ir = lower_mir_to_ir(&mir);
        assert!(
            ir.contains("call i64 @talqor_io_read_line_async()"),
            "expected call to talqor_io_read_line_async in IR:\n{}",
            ir
        );
    }

    #[test]
    fn llvm_float_ne_emits_unordered_une_predicate() {
        use crate::ast::BinaryOp;
        use crate::hir::TyKind;
        use crate::mir::MirModule;

        let mir = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![binop_function(
                "float_ne",
                BinaryOp::Ne,
                TyKind::Float64,
                TyKind::Float64,
                TyKind::Bool,
            )],
        };

        let ir = lower_mir_to_ir(&mir);
        let body = extract_llvm_fn(&ir, "float_ne");
        assert!(
            body.contains("fcmp une double"),
            "expected `fcmp une double` for IEEE-754 NaN != semantics:\n{}",
            body
        );
        assert!(
            !body.contains("fcmp one double"),
            "must not emit ordered `fcmp one double` for float !=:\n{}",
            body
        );
    }

    #[test]
    fn llvm_integer_shifts_mask_shift_amount_mod_64() {
        use crate::ast::BinaryOp;
        use crate::hir::TyKind;
        use crate::mir::MirModule;

        let mir = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![
                binop_function(
                    "int_shl",
                    BinaryOp::Shl,
                    TyKind::Int64,
                    TyKind::Int64,
                    TyKind::Int64,
                ),
                binop_function(
                    "int_shr",
                    BinaryOp::Shr,
                    TyKind::Int64,
                    TyKind::Int64,
                    TyKind::Int64,
                ),
            ],
        };

        let ir = lower_mir_to_ir(&mir);
        let shl_body = extract_llvm_fn(&ir, "int_shl");
        assert!(
            shl_body.contains("= and i64 ") && shl_body.contains(", 63"),
            "expected shift amount mask `and i64 ..., 63` before shl:\n{}",
            shl_body
        );
        assert!(
            shl_body.contains("= shl i64 ") && shl_body.contains(", %shamt"),
            "expected masked shift amount `%shamt` in shl:\n{}",
            shl_body
        );

        let shr_body = extract_llvm_fn(&ir, "int_shr");
        assert!(
            shr_body.contains("= and i64 ") && shr_body.contains(", 63"),
            "expected shift amount mask `and i64 ..., 63` before ashr:\n{}",
            shr_body
        );
        assert!(
            shr_body.contains("= ashr i64 ") && shr_body.contains(", %shamt"),
            "expected masked shift amount `%shamt` in ashr:\n{}",
            shr_body
        );
    }

    #[test]
    fn llvm_checked_sdiv_and_srem_guard_zero_and_min_neg1() {
        use crate::ast::BinaryOp;
        use crate::hir::TyKind;
        use crate::mir::*;

        let chained = MirFunction {
            name: "int_div_and_rem".into(),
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
                    name: "q".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 3,
                    name: "r".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 4,
                    name: "sum".into(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(
                        2,
                        MirRValue::BinaryOp(
                            BinaryOp::Div,
                            MirOperand::Local(0),
                            MirOperand::Local(1),
                            TyKind::Int64,
                        ),
                    ),
                    MirStmt::Assign(
                        3,
                        MirRValue::BinaryOp(
                            BinaryOp::Mod,
                            MirOperand::Local(0),
                            MirOperand::Local(1),
                            TyKind::Int64,
                        ),
                    ),
                    MirStmt::Assign(
                        4,
                        MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(2),
                            MirOperand::Local(3),
                            TyKind::Int64,
                        ),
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
                binop_function(
                    "int_sdiv",
                    BinaryOp::Div,
                    TyKind::Int64,
                    TyKind::Int64,
                    TyKind::Int64,
                ),
                binop_function(
                    "int_srem",
                    BinaryOp::Mod,
                    TyKind::Int64,
                    TyKind::Int64,
                    TyKind::Int64,
                ),
                chained,
            ],
        };

        let ir = lower_mir_to_ir(&mir);
        assert!(
            ir.contains("@llvm.trap()"),
            "expected @llvm.trap() declaration/call in IR:\n{}",
            ir
        );
        assert!(
            !ir.contains("@llvm.trap.1"),
            "must reuse single @llvm.trap intrinsic declaration:\n{}",
            ir
        );

        let sdiv_body = extract_llvm_fn(&ir, "int_sdiv");
        assert!(
            sdiv_body.contains("icmp eq i64") && sdiv_body.contains(", 0"),
            "expected zero-divisor check in checked sdiv:\n{}",
            sdiv_body
        );
        assert!(
            sdiv_body.contains("-9223372036854775808") && sdiv_body.contains(", -1"),
            "expected i64::MIN / -1 overflow check in checked sdiv:\n{}",
            sdiv_body
        );
        assert!(
            sdiv_body.contains("call void @llvm.trap()") && sdiv_body.contains("unreachable"),
            "expected @llvm.trap + unreachable in checked sdiv:\n{}",
            sdiv_body
        );
        assert!(
            sdiv_body.contains("= sdiv i64 "),
            "expected sdiv i64 in sdiv_ok block:\n{}",
            sdiv_body
        );

        let srem_body = extract_llvm_fn(&ir, "int_srem");
        assert!(
            srem_body.contains("icmp eq i64") && srem_body.contains(", 0"),
            "expected zero-divisor check in checked srem:\n{}",
            srem_body
        );
        assert!(
            srem_body.contains("call void @llvm.trap()") && srem_body.contains("unreachable"),
            "expected @llvm.trap + unreachable on srem division by zero:\n{}",
            srem_body
        );
        assert!(
            srem_body.contains(", -1"),
            "expected -1 divisor guard in checked srem:\n{}",
            srem_body
        );
        assert!(
            srem_body.contains("= srem i64 "),
            "expected srem i64 in srem_div block:\n{}",
            srem_body
        );
        assert!(
            srem_body.contains("= phi i64 ") && srem_body.contains("[ 0, %srem_nonzero ]"),
            "expected phi returning 0 when divisor is -1 in checked srem:\n{}",
            srem_body
        );
    }

    #[test]
    fn llvm_unescaped_stack_struct_avoids_ptrtoint_and_inlines_object_intrinsics() {
        use crate::hir::TyKind;
        use crate::mir::*;
        use crate::runtime;

        let unescaped_fn = MirFunction {
            name: "unescaped_struct_fn".into(),
            sig: MirFuncSig {
                params: vec![TyKind::Int64, TyKind::Float64],
                return_ty: TyKind::Float64,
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
                    name: "s0".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 3,
                    name: "s1".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 4,
                    name: "tmp".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 5,
                    name: "x_read".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 6,
                    name: "y_read".into(),
                    ty: TyKind::Float64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(
                        2,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_struct_stack_alloc".into(),
                            args: vec![
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(700),
                                MirOperand::ConstInt(16),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(3, MirRValue::Use(MirOperand::Local(2))),
                    MirStmt::Assign(
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_mem_store_i64".into(),
                            args: vec![
                                MirOperand::Local(2),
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
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_mem_store_f64".into(),
                            args: vec![
                                MirOperand::Local(3),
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
                        5,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_mem_load_i64".into(),
                            args: vec![
                                MirOperand::Local(3),
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(0),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        6,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_mem_load_f64".into(),
                            args: vec![
                                MirOperand::Local(2),
                                MirOperand::ConstInt(8),
                                MirOperand::ConstInt(0),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Float64,
                        },
                    ),
                ],
                terminator: Some(MirTerminator::Return(MirOperand::Local(6))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: Default::default(),
        };

        let heap_fn = MirFunction {
            name: "heap_obj_fast_paths".into(),
            sig: MirFuncSig {
                params: vec![TyKind::Int64, TyKind::Int64],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "obj_ptr".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 1,
                    name: "child_ptr".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 2,
                    name: "tmp".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 3,
                    name: "loaded".into(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(
                        2,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_mem_store_i64".into(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt(24),
                                MirOperand::ConstInt(99),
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
                            func: "talqor_intrinsic_obj_store_ptr".into(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt(32),
                                MirOperand::ConstInt(runtime::TAG_OBJECT),
                                MirOperand::Local(1),
                                MirOperand::ConstInt(1),
                                MirOperand::ConstInt(2),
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
                            func: "talqor_intrinsic_obj_load_ptr".into(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt(32),
                                MirOperand::ConstInt(runtime::TAG_OBJECT),
                                MirOperand::ConstInt(0),
                            ],
                            arg_types: vec![
                                TyKind::Int64,
                                TyKind::Int64,
                                TyKind::Int64,
                                TyKind::Int64,
                            ],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                ],
                terminator: Some(MirTerminator::Return(MirOperand::Local(3))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: Default::default(),
        };

        let mut type_layouts = std::collections::BTreeMap::new();
        type_layouts.insert(
            "Pair700".into(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Pair700".into(),
                type_id: 700,
                is_structure: true,
                header_bytes: 0,
                num_slots: 2,
                byte_size: 16,
                flags: runtime::META_IS_STRUCTURE | runtime::META_NO_ARC_SLOTS,
                slot_tags: vec![runtime::TAG_INT, runtime::TAG_FLOAT],
                fields: vec![
                    MirFieldLayout {
                        name: "x".into(),
                        ty: TyKind::Int64,
                        field_idx: 0,
                        slot_offset: 0,
                        num_slots: 1,
                        byte_offset: 0,
                        storage: MirFieldStorageKind::ScalarI64,
                    },
                    MirFieldLayout {
                        name: "y".into(),
                        ty: TyKind::Float64,
                        field_idx: 1,
                        slot_offset: 1,
                        num_slots: 1,
                        byte_offset: 8,
                        storage: MirFieldStorageKind::ScalarF64,
                    },
                ],
            },
        );

        let mir = MirModule {
            externs: vec![],
            type_layouts,
            functions: vec![unescaped_fn, heap_fn],
        };

        let ir = lower_mir_to_ir(&mir);

        let unescaped_body = extract_llvm_fn(&ir, "unescaped_struct_fn");
        let alloc_pos = unescaped_body
            .find("%struct_slot_0 = alloca [2 x i64], align 8")
            .unwrap_or_else(|| panic!("expected 8-byte aligned [2 x i64] alloca:\n{}", unescaped_body));
        let memset_pos = unescaped_body
            .find("@llvm.memset")
            .unwrap_or_else(|| panic!("expected entry memset zero-init:\n{}", unescaped_body));
        let br_b0_pos = unescaped_body
            .find("br label %b0")
            .unwrap_or_else(|| panic!("expected entry br label %b0:\n{}", unescaped_body));
        assert!(
            alloc_pos < memset_pos && memset_pos < br_b0_pos,
            "stack struct alloca and zero-init must run once in entry before br label %b0:\n{}",
            unescaped_body
        );
        assert!(
            !unescaped_body.contains("ptrtoint"),
            "unescaped stack struct must stay in LLVM ptr domain with zero ptrtoint:\n{}",
            unescaped_body
        );
        assert!(
            unescaped_body.contains("getelementptr inbounds i8, ptr %struct_slot_0"),
            "expected direct inbounds i8 GEP on %struct_slot_0:\n{}",
            unescaped_body
        );
        assert!(
            !unescaped_body.contains("@talqor_intrinsic_"),
            "expected all Milestone 2A memory/struct intrinsics to lower inline:\n{}",
            unescaped_body
        );

        let heap_body = extract_llvm_fn(&ir, "heap_obj_fast_paths");
        assert!(
            !heap_body.contains("@talqor_intrinsic_"),
            "expected heap object intrinsics to lower inline:\n{}",
            heap_body
        );
        assert!(
            heap_body.contains("call void @llvm.trap()") && heap_body.contains("unreachable"),
            "expected cold @llvm.trap + unreachable for check_null == 1:\n{}",
            heap_body
        );
        assert!(
            heap_body.contains("call void @talqor_null_obj_error()"),
            "expected recoverable talqor_null_obj_error() diamond for check_null == 2:\n{}",
            heap_body
        );
        assert!(
            heap_body.contains("inttoptr i64") && heap_body.contains("getelementptr inbounds i8, ptr"),
            "expected inttoptr followed by inbounds i8 GEP for heap bases:\n{}",
            heap_body
        );
        assert!(
            !heap_body.contains("@talqor_arc_retain"),
            "expected inline ref_count += 1 retain for TAG_OBJECT without C call:\n{}",
            heap_body
        );
        assert!(
            heap_body.contains("call void @talqor_arc_release("),
            "expected talqor_arc_release for old pointer in ObjStorePtr:\n{}",
            heap_body
        );
    }

    #[test]
    fn llvm_ptr_offset_marks_stack_slot_escaped_and_inlines_add() {
        use crate::hir::TyKind;
        use crate::mir::*;
        use crate::runtime;

        let mut type_layouts = std::collections::BTreeMap::new();
        type_layouts.insert(
            "Outer901".into(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Outer901".into(),
                type_id: 901,
                is_structure: true,
                header_bytes: 0,
                num_slots: 3,
                byte_size: 24,
                flags: runtime::META_IS_STRUCTURE | runtime::META_NO_ARC_SLOTS,
                slot_tags: vec![runtime::TAG_INT, runtime::TAG_INT, runtime::TAG_INT],
                fields: vec![
                    MirFieldLayout {
                        name: "a".into(),
                        ty: TyKind::Int64,
                        field_idx: 0,
                        slot_offset: 0,
                        num_slots: 1,
                        byte_offset: 0,
                        storage: MirFieldStorageKind::ScalarI64,
                    },
                    MirFieldLayout {
                        name: "b".into(),
                        ty: TyKind::Int64,
                        field_idx: 1,
                        slot_offset: 1,
                        num_slots: 1,
                        byte_offset: 8,
                        storage: MirFieldStorageKind::ScalarI64,
                    },
                    MirFieldLayout {
                        name: "c".into(),
                        ty: TyKind::Int64,
                        field_idx: 2,
                        slot_offset: 2,
                        num_slots: 1,
                        byte_offset: 16,
                        storage: MirFieldStorageKind::ScalarI64,
                    },
                ],
            },
        );

        let mir = MirModule {
            externs: vec![],
            type_layouts,
            functions: vec![MirFunction {
                name: "ptr_offset_struct_fn".into(),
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
                                    MirOperand::ConstInt(901),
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
            }],
        };

        let ir = lower_mir_to_ir(&mir);
        assert!(
            ir.contains("declare i64 @talqor_intrinsic_ptr_offset(i64, i64)"),
            "expected runtime declaration for talqor_intrinsic_ptr_offset:\n{}",
            ir
        );
        let body = extract_llvm_fn(&ir, "ptr_offset_struct_fn");
        assert!(
            body.contains("ptrtoint ptr %struct_slot_0 to i64"),
            "expected stack slot passed to ptr_offset to materialize ptrtoint:\n{}",
            body
        );
        assert!(
            body.contains("%ptr_offset = add i64 "),
            "expected inline integer add for ptr_offset:\n{}",
            body
        );
        assert!(
            !body.contains("call i64 @talqor_intrinsic_ptr_offset"),
            "expected ptr_offset fast path to inline without runtime call:\n{}",
            body
        );
    }

    #[test]
    fn llvm_declares_milestone_2b_typed_list_runtime_and_intrinsic_symbols() {
        use crate::hir::TyKind;
        use crate::mir::*;

        let mir = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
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
            }],
        };

        let ir = lower_mir_to_ir(&mir);
        let expected_decls = [
            "declare i64 @talqor_typed_list_with_capacity(i64, i64)",
            "declare i64 @talqor_typed_list_fill_i64(i64, i64, i64)",
            "declare i64 @talqor_typed_list_fill_f64(double, i64)",
            "declare i64 @talqor_list_fill_dynamic(i64, i64, i64)",
            "declare void @talqor_typed_list_push_i64(i64, i64)",
            "declare void @talqor_typed_list_push_f64(i64, double)",
            "declare void @talqor_typed_list_push_ptr(i64, i64, i64, i64)",
            "declare i64 @talqor_list_clone_to_dynamic(i64)",
            "declare i64 @talqor_list_clone_to_typed(i64, i64)",
            "declare i64 @talqor_list_cast_from_tagged(i64, i64, i64)",
            "declare i64 @talqor_intrinsic_typed_list_load_i64(i64, i64, i64)",
            "declare double @talqor_intrinsic_typed_list_load_f64(i64, i64, i64)",
            "declare i64 @talqor_intrinsic_typed_list_load_ptr(i64, i64, i64, i64)",
            "declare void @talqor_intrinsic_typed_list_store_i64(i64, i64, i64, i64)",
            "declare void @talqor_intrinsic_typed_list_store_f64(i64, i64, double, i64)",
            "declare void @talqor_intrinsic_typed_list_store_ptr(i64, i64, i64, i64, i64, i64)",
        ];
        for decl in expected_decls {
            assert!(
                ir.contains(decl),
                "missing expected Milestone 2B runtime declaration `{}` in IR:\n{}",
                decl,
                ir
            );
        }
    }

    #[test]
    fn llvm_typed_list_fast_paths_emit_3_tier_checks_gep_idiom_and_4_region_tbaa() {
        use crate::hir::TyKind;
        use crate::mir::opt::MirRuntimeIntrinsic;
        use crate::mir::*;
        use crate::runtime;

        let unchecked_fn = MirFunction {
            name: "unchecked_i64_f64".into(),
            sig: MirFuncSig {
                params: vec![
                    TyKind::Int64,
                    TyKind::Int64,
                    TyKind::Int64,
                    TyKind::Int64,
                    TyKind::Float64,
                ],
                return_ty: TyKind::Float64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "xs".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 1,
                    name: "fs".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 2,
                    name: "idx".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 3,
                    name: "vi".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 4,
                    name: "vf".into(),
                    ty: TyKind::Float64,
                },
                MirLocal {
                    id: 5,
                    name: "tmp".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 6,
                    name: "ri".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 7,
                    name: "rf".into(),
                    ty: TyKind::Float64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(
                        5,
                        MirRValue::RuntimeCall {
                            func: MirRuntimeIntrinsic::TypedListStoreI64
                                .runtime_name()
                                .into(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::Local(2),
                                MirOperand::Local(3),
                                MirOperand::ConstInt(0),
                            ],
                            arg_types: vec![
                                TyKind::list_of(TyKind::Int64),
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
                            func: MirRuntimeIntrinsic::TypedListLoadI64
                                .runtime_name()
                                .into(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::Local(2),
                                MirOperand::ConstInt(0),
                            ],
                            arg_types: vec![
                                TyKind::list_of(TyKind::Int64),
                                TyKind::Int64,
                                TyKind::Int64,
                            ],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        5,
                        MirRValue::RuntimeCall {
                            func: MirRuntimeIntrinsic::TypedListStoreF64
                                .runtime_name()
                                .into(),
                            args: vec![
                                MirOperand::Local(1),
                                MirOperand::Local(6),
                                MirOperand::Local(4),
                                MirOperand::ConstInt(0),
                            ],
                            arg_types: vec![
                                TyKind::list_of(TyKind::Float64),
                                TyKind::Int64,
                                TyKind::Float64,
                                TyKind::Int64,
                            ],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        7,
                        MirRValue::RuntimeCall {
                            func: MirRuntimeIntrinsic::TypedListLoadF64
                                .runtime_name()
                                .into(),
                            args: vec![
                                MirOperand::Local(1),
                                MirOperand::Local(2),
                                MirOperand::ConstInt(0),
                            ],
                            arg_types: vec![
                                TyKind::list_of(TyKind::Float64),
                                TyKind::Int64,
                                TyKind::Int64,
                            ],
                            ret_ty: TyKind::Float64,
                        },
                    ),
                ],
                terminator: Some(MirTerminator::Return(MirOperand::Local(7))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: Default::default(),
        };

        let checked_scalars_fn = MirFunction {
            name: "checked_mode1_and_mode2_scalars".into(),
            sig: MirFuncSig {
                params: vec![
                    TyKind::Int64,
                    TyKind::Int64,
                    TyKind::Int64,
                    TyKind::Int64,
                    TyKind::Float64,
                ],
                return_ty: TyKind::Float64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "xs".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 1,
                    name: "fs".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 2,
                    name: "idx".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 3,
                    name: "vi".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 4,
                    name: "vf".into(),
                    ty: TyKind::Float64,
                },
                MirLocal {
                    id: 5,
                    name: "tmp".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 6,
                    name: "ri".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 7,
                    name: "rf".into(),
                    ty: TyKind::Float64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(
                        5,
                        MirRValue::RuntimeCall {
                            func: MirRuntimeIntrinsic::TypedListStoreI64
                                .runtime_name()
                                .into(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::Local(2),
                                MirOperand::Local(3),
                                MirOperand::ConstInt(1),
                            ],
                            arg_types: vec![
                                TyKind::list_of(TyKind::Int64),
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
                            func: MirRuntimeIntrinsic::TypedListLoadI64
                                .runtime_name()
                                .into(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::Local(2),
                                MirOperand::ConstInt(1),
                            ],
                            arg_types: vec![
                                TyKind::list_of(TyKind::Int64),
                                TyKind::Int64,
                                TyKind::Int64,
                            ],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        5,
                        MirRValue::RuntimeCall {
                            func: MirRuntimeIntrinsic::TypedListStoreF64
                                .runtime_name()
                                .into(),
                            args: vec![
                                MirOperand::Local(1),
                                MirOperand::Local(6),
                                MirOperand::Local(4),
                                MirOperand::ConstInt(2),
                            ],
                            arg_types: vec![
                                TyKind::list_of(TyKind::Float64),
                                TyKind::Int64,
                                TyKind::Float64,
                                TyKind::Int64,
                            ],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        7,
                        MirRValue::RuntimeCall {
                            func: MirRuntimeIntrinsic::TypedListLoadF64
                                .runtime_name()
                                .into(),
                            args: vec![
                                MirOperand::Local(1),
                                MirOperand::Local(2),
                                MirOperand::ConstInt(2),
                            ],
                            arg_types: vec![
                                TyKind::list_of(TyKind::Float64),
                                TyKind::Int64,
                                TyKind::Int64,
                            ],
                            ret_ty: TyKind::Float64,
                        },
                    ),
                ],
                terminator: Some(MirTerminator::Return(MirOperand::Local(7))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: Default::default(),
        };

        let ptr_load_mode0_fn = MirFunction {
            name: "ptr_load_mode0".into(),
            sig: MirFuncSig {
                params: vec![TyKind::Int64, TyKind::Int64],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "objs".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 1,
                    name: "idx".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 2,
                    name: "elem".into(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: MirRuntimeIntrinsic::TypedListLoadPtr
                            .runtime_name()
                            .into(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::Local(1),
                            MirOperand::ConstInt(runtime::TAG_OBJECT),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![
                            TyKind::Int64,
                            TyKind::Int64,
                            TyKind::Int64,
                            TyKind::Int64,
                        ],
                        ret_ty: TyKind::Int64,
                    },
                )],
                terminator: Some(MirTerminator::Return(MirOperand::Local(2))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: Default::default(),
        };

        let ptr_store_and_obj_field_fn = MirFunction {
            name: "ptr_store_mode2_and_obj_field".into(),
            sig: MirFuncSig {
                params: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "objs".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 1,
                    name: "idx".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 2,
                    name: "obj".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 3,
                    name: "tmp".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 4,
                    name: "field_val".into(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(
                        3,
                        MirRValue::RuntimeCall {
                            func: MirRuntimeIntrinsic::TypedListStorePtr
                                .runtime_name()
                                .into(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::Local(1),
                                MirOperand::ConstInt(runtime::TAG_OBJECT),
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
                        3,
                        MirRValue::RuntimeCall {
                            func: MirRuntimeIntrinsic::TypedListStorePtr
                                .runtime_name()
                                .into(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::Local(1),
                                MirOperand::ConstInt(runtime::TAG_OBJECT),
                                MirOperand::Local(2),
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(2),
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
                        4,
                        MirRValue::RuntimeCall {
                            func: MirRuntimeIntrinsic::MemLoadI64.runtime_name().into(),
                            args: vec![
                                MirOperand::Local(2),
                                MirOperand::ConstInt(24),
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
                unchecked_fn,
                checked_scalars_fn,
                ptr_load_mode0_fn,
                ptr_store_and_obj_field_fn,
            ],
        };

        // lower_mir_to_ir runs `module.verify()` (including LLVM 18 TBAAVerifier).
        let ir = lower_mir_to_ir(&mir);

        // 1. check_mode == 0 scalar loads/stores: single basic block b0, zero branches, zero C calls,
        //    zero bitcasts, and inttoptr(%data_i64) BEFORE shl + inbounds i8 GEP.
        let unchecked_body = extract_llvm_fn(&ir, "unchecked_i64_f64");
        assert!(
            !unchecked_body.contains("icmp")
                && !unchecked_body.contains("select ")
                && !unchecked_body.contains("tlist_load_hit")
                && !unchecked_body.contains("tlist_store_hit")
                && !unchecked_body.contains("tlist_load_bounds")
                && !unchecked_body.contains("tlist_store_bounds"),
            "check_mode == 0 must emit single-block unchecked IR with zero branches or compares:\n{}",
            unchecked_body
        );
        assert!(
            !unchecked_body
                .lines()
                .any(|line| line.contains("call ") && !line.contains("@llvm.assume("))
                && !unchecked_body.contains("bitcast"),
            "check_mode == 0 scalar i64/f64 must emit zero C calls and zero bitcasts:\n{}",
            unchecked_body
        );
        assert!(
            unchecked_body.contains("store double ") && unchecked_body.contains("load double, ptr "),
            "TypedListStoreF64 / TypedListLoadF64 must load/store `double` directly:\n{}",
            unchecked_body
        );
        let inttoptr_pos = unchecked_body
            .find("%tlist_data_ptr = inttoptr i64 %tlist_data_i64 to ptr")
            .unwrap_or_else(|| {
                panic!(
                    "expected `%tlist_data_ptr = inttoptr i64 %tlist_data_i64 to ptr`:\n{}",
                    unchecked_body
                )
            });
        let shl_pos = unchecked_body
            .find("%tlist_byte_off = shl i64 ")
            .unwrap_or_else(|| panic!("expected `%tlist_byte_off = shl i64`:\n{}", unchecked_body));
        let gep_pos = unchecked_body
            .find("%tlist_elem_ptr = getelementptr inbounds i8, ptr %tlist_data_ptr, i64 %tlist_byte_off")
            .unwrap_or_else(|| {
                panic!(
                    "expected inbounds i8 GEP on `%tlist_data_ptr` with `%tlist_byte_off`:\n{}",
                    unchecked_body
                )
            });
        assert!(
            inttoptr_pos < shl_pos && shl_pos < gep_pos,
            "data_ptr inttoptr must precede shl + inbounds GEP for LICM/SCEV/LoopVectorize:\n{}",
            unchecked_body
        );

        // 2. check_mode == 1 & check_mode == 2 scalar loads/stores: zero C calls, zero bitcasts,
        //    negative index `select` + single unsigned `icmp ult i64` + soft default phi.
        let checked_body = extract_llvm_fn(&ir, "checked_mode1_and_mode2_scalars");
        assert!(
            !checked_body
                .lines()
                .any(|line| line.contains("call ") && !line.contains("@llvm.assume("))
                && !checked_body.contains("bitcast"),
            "checked scalar TypedList* fast paths must emit zero C calls and zero bitcasts even on OOB/null:\n{}",
            checked_body
        );
        assert!(
            checked_body.contains("tlist_is_null = icmp eq i64")
                && checked_body.contains("select i1")
                && checked_body.contains("icmp ult i64"),
            "expected null guard (mode 2), negative-index select, and single unsigned ult bounds check:\n{}",
            checked_body
        );

        // 3. TypedListLoadPtr (TAG_OBJECT, check_mode == 0): inline ref_count += 1 retain, zero C calls!
        let ptr_load_body = extract_llvm_fn(&ir, "ptr_load_mode0");
        assert!(
            !ptr_load_body
                .lines()
                .any(|line| line.contains("call ") && !line.contains("@llvm.assume("))
                && !ptr_load_body.contains("@talqor_arc_retain")
                && ptr_load_body.contains("arc_ret_body:")
                && ptr_load_body.contains("add i64 %arc_rc, 1"),
            "TypedListLoadPtr(TAG_OBJECT, mode 0) must inline ref_count += 1 with zero C calls:\n{}",
            ptr_load_body
        );

        // 4. TypedListStorePtr: inline retain-before-release + cold tlist_oob_drop when retain_new == 0.
        let ptr_store_body = extract_llvm_fn(&ir, "ptr_store_mode2_and_obj_field");
        assert!(
            !ptr_store_body.contains("@talqor_arc_retain")
                && ptr_store_body.contains("tlist_oob_drop:")
                && ptr_store_body.contains("call void @talqor_arc_release("),
            "TypedListStorePtr must inline TAG_OBJECT retain and emit cold tlist_oob_drop for moved values:\n{}",
            ptr_store_body
        );

        // 5. 4-region struct-path TBAA hierarchy under root "Talqor TBAA".
        assert!(ir.contains("!\"Talqor TBAA\""), "missing TBAA root:\n{}", ir);
        for region in [
            "!\"talqor_arc_rc\"",
            "!\"talqor_list_hdr\"",
            "!\"talqor_list_data\"",
            "!\"talqor_obj_field\"",
        ] {
            assert!(
                ir.contains(region),
                "missing disjoint struct-path TBAA region {} in IR:\n{}",
                region,
                ir
            );
        }
        assert!(
            unchecked_body.matches("!tbaa !").count() >= 8,
            "expected !tbaa metadata on both list_hdr data_ptr loads and list_data element loads/stores:\n{}",
            unchecked_body
        );
    }

    #[test]
    fn llvm_declares_milestone_2c_module_const_and_string_runtime_symbols() {
        use crate::hir::TyKind;
        use crate::mir::*;
        use inkwell::types::BasicTypeEnum;

        let mir = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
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
            }],
        };

        let ctx = inkwell::context::Context::create();
        let module =
            super::lower_module_in_context(&ctx, &mir).expect("lower to verified llvm ir");
        let i64_ty: BasicTypeEnum<'_> = ctx.i64_type().into();

        let expected_abi: &[(&str, usize, bool)] = &[
            ("talqor_module_const_set", 3, false),
            ("talqor_module_const_get", 1, true),
            ("talqor_module_const_get_tag", 1, true),
            ("talqor_str_byte_len", 1, true),
            ("talqor_str_byte_at", 2, true),
            ("talqor_str_byte_slice", 3, true),
            ("talqor_str_byte_slice_checked", 3, true),
            ("talqor_str_char_at", 2, true),
            ("talqor_set_any_arg_tag", 2, false),
            ("talqor_take_any_arg_tag", 1, true),
            ("talqor_set_any_ret_tag", 1, false),
            ("talqor_take_any_ret_tag", 0, true),
        ];

        for &(name, arity, returns_i64) in expected_abi {
            let fn_val = module
                .get_function(name)
                .unwrap_or_else(|| panic!("missing LLVM declaration for {}", name));
            let fn_ty = fn_val.get_type();
            let params: Vec<BasicTypeEnum<'_>> = fn_ty.get_param_types().into_iter().collect();
            assert_eq!(params, vec![i64_ty; arity], "param ABI mismatch for {}", name);
            if returns_i64 {
                assert_eq!(
                    fn_ty.get_return_type(),
                    Some(i64_ty),
                    "return ABI mismatch for {}",
                    name
                );
            } else {
                assert_eq!(
                    fn_ty.get_return_type(),
                    None,
                    "expected void return ABI for {}",
                    name
                );
            }
        }

        let ir = module.print_to_string().to_string();
        let expected_decls = [
            "declare void @talqor_module_const_set(i64, i64, i64)",
            "declare i64 @talqor_module_const_get(i64)",
            "declare i64 @talqor_module_const_get_tag(i64)",
            "declare i64 @talqor_str_byte_len(i64)",
            "declare i64 @talqor_str_byte_at(i64, i64)",
            "declare i64 @talqor_str_byte_slice(i64, i64, i64)",
            "declare i64 @talqor_str_byte_slice_checked(i64, i64, i64)",
            "declare i64 @talqor_str_char_at(i64, i64)",
            "declare void @talqor_set_any_arg_tag(i64, i64)",
            "declare i64 @talqor_take_any_arg_tag(i64)",
            "declare void @talqor_set_any_ret_tag(i64)",
            "declare i64 @talqor_take_any_ret_tag()",
        ];
        for decl in expected_decls {
            assert!(
                ir.contains(decl),
                "missing expected Milestone 2C runtime declaration `{}` in IR:\n{}",
                decl,
                ir
            );
        }
    }

    #[test]
    fn llvm_class_and_nullable_class_eq_ne_lower_to_direct_icmp_without_runtime_calls() {
        use std::collections::HashSet;

        use crate::ast::BinaryOp;
        use crate::hir::TyKind;
        use crate::mir::*;

        let with_borrowed_params = |mut f: MirFunction| -> MirFunction {
            f.moved_locals = HashSet::from([0, 1]);
            f
        };

        let node_ty = TyKind::Class("Node".into());
        let nullable_node_ty = TyKind::nullable(node_ty.clone());

        let nullable_eq_const_null = MirFunction {
            name: "nullable_class_eq_const_null".into(),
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
                with_borrowed_params(binop_function(
                    "class_eq",
                    BinaryOp::Eq,
                    node_ty.clone(),
                    node_ty.clone(),
                    TyKind::Bool,
                )),
                with_borrowed_params(binop_function(
                    "class_ne",
                    BinaryOp::Ne,
                    node_ty.clone(),
                    node_ty.clone(),
                    TyKind::Bool,
                )),
                with_borrowed_params(binop_function(
                    "nullable_class_eq",
                    BinaryOp::Eq,
                    nullable_node_ty.clone(),
                    nullable_node_ty.clone(),
                    TyKind::Bool,
                )),
                with_borrowed_params(binop_function(
                    "nullable_class_ne",
                    BinaryOp::Ne,
                    nullable_node_ty.clone(),
                    nullable_node_ty.clone(),
                    TyKind::Bool,
                )),
                with_borrowed_params(binop_function(
                    "mixed_class_nullable_eq",
                    BinaryOp::Eq,
                    node_ty,
                    nullable_node_ty,
                    TyKind::Bool,
                )),
                nullable_eq_const_null,
            ],
        };

        let ir = lower_mir_to_ir(&mir);

        for eq_fn in [
            "class_eq",
            "nullable_class_eq",
            "mixed_class_nullable_eq",
            "nullable_class_eq_const_null",
        ] {
            let body = extract_llvm_fn(&ir, eq_fn);
            assert!(
                body.contains("icmp eq i64") && body.contains("zext i1"),
                "expected direct `icmp eq i64` + `zext i1` in {}:\n{}",
                eq_fn,
                body
            );
            assert!(
                !body.contains("call "),
                "expected zero runtime calls in {}:\n{}",
                eq_fn,
                body
            );
        }

        for ne_fn in ["class_ne", "nullable_class_ne"] {
            let body = extract_llvm_fn(&ir, ne_fn);
            assert!(
                body.contains("icmp ne i64") && body.contains("zext i1"),
                "expected direct `icmp ne i64` + `zext i1` in {}:\n{}",
                ne_fn,
                body
            );
            assert!(
                !body.contains("call "),
                "expected zero runtime calls in {}:\n{}",
                ne_fn,
                body
            );
        }
    }

    #[test]
    fn llvm_lowers_milestone_2c_string_and_module_const_runtime_calls_to_verified_ir() {
        use std::collections::HashSet;

        use crate::hir::TyKind;
        use crate::mir::*;
        use crate::runtime;

        let mir = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
                name: "m2c_runtime_calls".into(),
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
                        name: "tmp".into(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 2,
                        name: "cval".into(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 3,
                        name: "ctag".into(),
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
                        name: "slice".into(),
                        ty: TyKind::String,
                    },
                    MirLocal {
                        id: 7,
                        name: "ch".into(),
                        ty: TyKind::String,
                    },
                    MirLocal {
                        id: 8,
                        name: "checked_slice".into(),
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
                                    MirOperand::ConstInt(3),
                                    MirOperand::ConstInt(runtime::TAG_INT),
                                    MirOperand::ConstInt(42),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            2,
                            MirRValue::RuntimeCall {
                                func: "talqor_module_const_get".into(),
                                args: vec![MirOperand::ConstInt(3)],
                                arg_types: vec![TyKind::Int64],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            3,
                            MirRValue::RuntimeCall {
                                func: "talqor_module_const_get_tag".into(),
                                args: vec![MirOperand::ConstInt(3)],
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
                            8,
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
                                args: vec![MirOperand::Local(8), MirOperand::ConstInt(0)],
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
                    ],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(5))),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::from([0]),
            }],
        };

        let ir = lower_mir_to_ir(&mir);
        let body = extract_llvm_fn(&ir, "m2c_runtime_calls");
        for expected_call in [
            "call void @talqor_module_const_set(i64 3, i64 ",
            "call i64 @talqor_module_const_get(i64 3)",
            "call i64 @talqor_module_const_get_tag(i64 3)",
            "call i64 @talqor_str_byte_len(i64 ",
            "call i64 @talqor_str_byte_at(i64 ",
            "call i64 @talqor_str_byte_slice(i64 ",
            "call i64 @talqor_str_byte_slice_checked(i64 ",
            "call i64 @talqor_str_char_at(i64 ",
            "call void @talqor_set_any_arg_tag(i64 0, i64 ",
            "call i64 @talqor_take_any_arg_tag(i64 0)",
            "call void @talqor_set_any_ret_tag(i64 ",
            "call i64 @talqor_take_any_ret_tag()",
        ] {
            assert!(
                body.contains(expected_call),
                "expected `{}` in lowered LLVM IR body:\n{}",
                expected_call,
                body
            );
        }
    }

    #[test]
    fn llvm_declares_milestone_2d_weak_and_gc_runtime_symbols() {
        use crate::hir::TyKind;
        use crate::mir::*;
        use inkwell::module::Linkage;
        use inkwell::types::BasicTypeEnum;

        let mir = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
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
            }],
        };

        let ctx = inkwell::context::Context::create();
        let module =
            super::lower_module_in_context(&ctx, &mir).expect("lower to verified llvm ir");
        let i64_ty: BasicTypeEnum<'_> = ctx.i64_type().into();

        let expected_abi: &[(&str, usize, bool)] = &[
            ("talqor_weak_downgrade", 1, true),
            ("talqor_weak_load", 1, true),
            ("talqor_obj_load_weak", 3, true),
            ("talqor_obj_store_weak", 4, false),
            ("talqor_gc_collect", 0, true),
            ("talqor_gc_collect_if_pending", 0, true),
        ];

        for &(name, arity, returns_i64) in expected_abi {
            let fn_val = module
                .get_function(name)
                .unwrap_or_else(|| panic!("missing LLVM declaration for {}", name));
            assert_eq!(
                fn_val.get_linkage(),
                Linkage::External,
                "expected external linkage for {}",
                name
            );
            let fn_ty = fn_val.get_type();
            let params: Vec<BasicTypeEnum<'_>> = fn_ty.get_param_types().into_iter().collect();
            assert_eq!(params, vec![i64_ty; arity], "param ABI mismatch for {}", name);
            if returns_i64 {
                assert_eq!(
                    fn_ty.get_return_type(),
                    Some(i64_ty),
                    "return ABI mismatch for {}",
                    name
                );
            } else {
                assert_eq!(
                    fn_ty.get_return_type(),
                    None,
                    "expected void return ABI for {}",
                    name
                );
            }
        }

        let ir = module.print_to_string().to_string();
        for decl in [
            "declare i64 @talqor_weak_downgrade(i64)",
            "declare i64 @talqor_weak_load(i64)",
            "declare i64 @talqor_obj_load_weak(i64, i64, i64)",
            "declare void @talqor_obj_store_weak(i64, i64, i64, i64)",
            "declare i64 @talqor_gc_collect()",
        ] {
            assert!(
                ir.contains(decl),
                "missing expected Milestone 2D runtime declaration `{}` in IR:\n{}",
                decl,
                ir
            );
        }
    }

    #[test]
    fn llvm_emits_type_meta_with_may_cycle_and_tag_weak_and_lowers_milestone_2d_calls_to_verified_ir()
    {
        use crate::hir::TyKind;
        use crate::mir::*;
        use crate::runtime;
        use inkwell::module::Linkage;

        assert_eq!(runtime::TAG_WEAK, 15);
        assert_eq!(runtime::META_MAY_CYCLE, 1 << 3);
        assert!(runtime::is_arc_tag(runtime::TAG_WEAK));

        let template_src = r#"
class CycleNode {
    next: CycleNode?
    weak peer: CycleNode?
    val: int
}

class WeakHolder {
    weak peer: CycleNode?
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

        let mut weak_only_layout = template_mir
            .type_layouts
            .get("WeakHolder")
            .expect("WeakHolder layout")
            .clone();
        weak_only_layout.type_id = 2027;
        weak_only_layout.is_structure = false;
        weak_only_layout.flags = 0;
        weak_only_layout.slot_tags = vec![runtime::TAG_WEAK, runtime::TAG_INT];

        let mut type_layouts = template_mir.type_layouts.clone();
        type_layouts.clear();
        type_layouts.insert("CycleNode".into(), cyclic_layout);
        type_layouts.insert("WeakHolder".into(), weak_only_layout);

        let node_ty = TyKind::Class("CycleNode".into());
        let nullable_node_ty = TyKind::nullable(node_ty.clone());

        let mir = MirModule {
            externs: vec![],
            type_layouts,
            functions: vec![
                MirFunction {
                    name: "m2d_runtime_calls".into(),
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
                            name: "weak_cb".into(),
                            ty: TyKind::Int64,
                        },
                        MirLocal {
                            id: 2,
                            name: "upgraded".into(),
                            ty: nullable_node_ty.clone(),
                        },
                        MirLocal {
                            id: 3,
                            name: "peer".into(),
                            ty: nullable_node_ty.clone(),
                        },
                        MirLocal {
                            id: 4,
                            name: "tmp".into(),
                            ty: TyKind::Int64,
                        },
                        MirLocal {
                            id: 5,
                            name: "gc_count".into(),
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
                                    func: "talqor_weak_downgrade".into(),
                                    args: vec![MirOperand::Local(0)],
                                    arg_types: vec![node_ty.clone()],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                            MirStmt::Assign(
                                2,
                                MirRValue::RuntimeCall {
                                    func: "talqor_weak_load".into(),
                                    args: vec![MirOperand::Local(1)],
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
                                        MirOperand::Local(2),
                                        MirOperand::ConstInt(1),
                                    ],
                                    arg_types: vec![
                                        node_ty.clone(),
                                        TyKind::Int64,
                                        nullable_node_ty.clone(),
                                        TyKind::Int64,
                                    ],
                                    ret_ty: TyKind::Void,
                                },
                            ),
                            MirStmt::Assign(
                                3,
                                MirRValue::RuntimeCall {
                                    func: "talqor_obj_load_weak".into(),
                                    args: vec![
                                        MirOperand::Local(0),
                                        MirOperand::ConstInt(32),
                                        MirOperand::ConstInt(1),
                                    ],
                                    arg_types: vec![node_ty, TyKind::Int64, TyKind::Int64],
                                    ret_ty: nullable_node_ty,
                                },
                            ),
                            MirStmt::Assign(
                                4,
                                MirRValue::RuntimeCall {
                                    func: "talqor_arc_release".into(),
                                    args: vec![
                                        MirOperand::ConstInt(runtime::TAG_WEAK),
                                        MirOperand::Local(1),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Void,
                                },
                            ),
                            MirStmt::Assign(
                                5,
                                MirRValue::RuntimeCall {
                                    func: "talqor_gc_collect".into(),
                                    args: vec![],
                                    arg_types: vec![],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                        ],
                        terminator: Some(MirTerminator::Return(MirOperand::Local(5))),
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

        let ctx = inkwell::context::Context::create();
        let module =
            super::lower_module_in_context(&ctx, &mir).expect("lower to verified llvm ir");

        for sym in ["__talqor_type_meta_2026", "__talqor_type_meta_2027"] {
            let gv = module
                .get_global(sym)
                .unwrap_or_else(|| panic!("missing type meta global {}", sym));
            assert!(gv.is_constant(), "{} must be constant", sym);
            assert_eq!(gv.get_alignment(), 8, "{} must be 8-byte aligned", sym);
            assert_eq!(gv.get_linkage(), Linkage::Internal);
        }

        let ir = module.print_to_string().to_string();
        let expected_meta_2026 = format!(
            "[7 x i64] [i64 2026, i64 3, i64 {}, i64 0, i64 {}, i64 15, i64 {}]",
            runtime::META_MAY_CYCLE,
            runtime::TAG_OBJECT,
            runtime::TAG_INT,
        );
        assert!(
            ir.contains("@__talqor_type_meta_2026 =") && ir.contains(&expected_meta_2026),
            "expected __talqor_type_meta_2026 with META_MAY_CYCLE and TAG_WEAK (15) in IR:\n{}",
            ir
        );

        let expected_meta_2027 = format!(
            "[6 x i64] [i64 2027, i64 2, i64 0, i64 0, i64 15, i64 {}]",
            runtime::TAG_INT,
        );
        assert!(
            ir.contains("@__talqor_type_meta_2027 =") && ir.contains(&expected_meta_2027),
            "expected __talqor_type_meta_2027 without META_NO_ARC_SLOTS when TAG_WEAK (15) is present:\n{}",
            ir
        );

        let body = extract_llvm_fn(&ir, "m2d_runtime_calls");
        for expected_call in [
            "call i64 @talqor_obj_alloc_meta(i64 ",
            "call i64 @talqor_weak_downgrade(i64 ",
            "call i64 @talqor_weak_load(i64 ",
            "call void @talqor_obj_store_weak(i64 ",
            "call i64 @talqor_obj_load_weak(i64 ",
            "call void @talqor_arc_release(i64 15, i64 ",
            "call i64 @talqor_gc_collect()",
        ] {
            assert!(
                body.contains(expected_call),
                "expected `{}` in lowered LLVM IR body:\n{}",
                expected_call,
                body
            );
        }

        // Weak local `weak_cb` (Int64) is released explicitly once with TAG_WEAK (15),
        // while `node_a`, `upgraded`, and `peer` (Class / Class?) are released automatically (3x TAG_OBJECT).
        assert_eq!(
            body.matches("call void @talqor_arc_release(i64 15, ").count(),
            1,
            "expected exactly 1 TAG_WEAK (15) release in body:\n{}",
            body
        );
        assert_eq!(
            body.matches("call void @talqor_arc_release(").count(),
            4,
            "expected 1 TAG_WEAK + 3 TAG_OBJECT releases in body:\n{}",
            body
        );

        let nonce = std::process::id();
        let llvm_obj = std::env::temp_dir().join(format!("talqor-m2d-llvm-{nonce}.o"));
        super::LlvmCompiler::compile_to_object(&mir, &llvm_obj, &LlvmCodegenOptions::default())
            .expect("emit LLVM AOT object for Milestone 2D");
        assert!(std::fs::metadata(&llvm_obj).unwrap().len() > 0);
        let _ = std::fs::remove_file(&llvm_obj);
    }

    #[test]
    fn llvm_inlines_tag_object_release_fast_path_at_all_three_sites_and_hardware_math_intrinsics() {
        use std::collections::HashSet;

        use crate::hir::TyKind;
        use crate::mir::*;
        use crate::runtime;

        assert_eq!(crate::codegen::TALQOR_OBJ_VTABLE_PTR_OFFSET, 16);
        assert_eq!(runtime::HDR_VTABLE_FAST_DEC_MASK, 5);

        let node_ty = TyKind::Class("Node".into());
        let arc_fn = MirFunction {
            name: "arc_fast_release_sites".into(),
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
                    name: "cleanup_local".into(),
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
        };

        let math_fn = MirFunction {
            name: "inline_math_all_seven".into(),
            sig: MirFuncSig {
                params: vec![TyKind::Float64, TyKind::Int64, TyKind::Int64],
                return_ty: TyKind::Float64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "x".into(),
                    ty: TyKind::Float64,
                },
                MirLocal {
                    id: 1,
                    name: "a".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 2,
                    name: "b".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 3,
                    name: "f1".into(),
                    ty: TyKind::Float64,
                },
                MirLocal {
                    id: 4,
                    name: "f2".into(),
                    ty: TyKind::Float64,
                },
                MirLocal {
                    id: 5,
                    name: "f3".into(),
                    ty: TyKind::Float64,
                },
                MirLocal {
                    id: 6,
                    name: "f4".into(),
                    ty: TyKind::Float64,
                },
                MirLocal {
                    id: 7,
                    name: "i1".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 8,
                    name: "i2".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 9,
                    name: "i3".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 10,
                    name: "out".into(),
                    ty: TyKind::Float64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(
                        3,
                        MirRValue::RuntimeCall {
                            func: "talqor_math_sqrt".into(),
                            args: vec![MirOperand::Local(0)],
                            arg_types: vec![TyKind::Float64],
                            ret_ty: TyKind::Float64,
                        },
                    ),
                    MirStmt::Assign(
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_math_abs_f64".into(),
                            args: vec![MirOperand::Local(3)],
                            arg_types: vec![TyKind::Float64],
                            ret_ty: TyKind::Float64,
                        },
                    ),
                    MirStmt::Assign(
                        5,
                        MirRValue::RuntimeCall {
                            func: "talqor_math_floor".into(),
                            args: vec![MirOperand::Local(4)],
                            arg_types: vec![TyKind::Float64],
                            ret_ty: TyKind::Float64,
                        },
                    ),
                    MirStmt::Assign(
                        6,
                        MirRValue::RuntimeCall {
                            func: "talqor_math_ceil".into(),
                            args: vec![MirOperand::Local(5)],
                            arg_types: vec![TyKind::Float64],
                            ret_ty: TyKind::Float64,
                        },
                    ),
                    MirStmt::Assign(
                        7,
                        MirRValue::RuntimeCall {
                            func: "talqor_math_abs_i64".into(),
                            args: vec![MirOperand::Local(1)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        8,
                        MirRValue::RuntimeCall {
                            func: "talqor_math_min_i64".into(),
                            args: vec![MirOperand::Local(7), MirOperand::Local(2)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        9,
                        MirRValue::RuntimeCall {
                            func: "talqor_math_max_i64".into(),
                            args: vec![MirOperand::Local(8), MirOperand::Local(2)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        10,
                        MirRValue::BinaryOp(
                            crate::ast::BinaryOp::Add,
                            MirOperand::Local(6),
                            MirOperand::Local(9),
                            TyKind::Float64,
                        ),
                    ),
                ],
                terminator: Some(MirTerminator::Return(MirOperand::Local(10))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: Default::default(),
        };

        let mir = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![
                arc_fn,
                math_fn,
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

        let ir = lower_mir_to_ir(&mir);
        assert!(
            ir.contains("!\"talqor_obj_hdr\"") && ir.contains("!\"talqor_arc_rc\""),
            "expected disjoint TBAA tags for TalqorObjectHeader ref_count and vtable_ptr:\n{}",
            ir
        );

        let arc_body = extract_llvm_fn(&ir, "arc_fast_release_sites");
        assert_eq!(
            arc_body.matches("label %arc_rel_fast_dec").count(),
            3,
            "expected 3 fast_dec conditional branch targets across all 3 release sites:\n{}",
            arc_body
        );
        assert!(
            arc_body.contains("getelementptr inbounds i8, ptr %arc_rel_hdr_ptr, i64 16")
                && arc_body.contains("icmp sgt i64 %arc_rel_rc, 1")
                && arc_body.contains("and i64 %arc_rel_vt, 5")
                && arc_body.contains("sub i64 %arc_rel_rc, 1"),
            "expected inline TAG_OBJECT vtable_ptr (+16) mask-5 + rc>1 decrement diamond:\n{}",
            arc_body
        );
        assert_eq!(
            arc_body.matches("call void @talqor_arc_release(").count(),
            3,
            "expected cold slow_rel fallback call at each of the 3 TAG_OBJECT release sites:\n{}",
            arc_body
        );

        let math_body = extract_llvm_fn(&ir, "inline_math_all_seven");
        for expected_intrinsic in [
            "call double @llvm.sqrt.f64(double ",
            "call double @llvm.fabs.f64(double ",
            "call double @llvm.floor.f64(double ",
            "call double @llvm.ceil.f64(double ",
        ] {
            assert!(
                math_body.contains(expected_intrinsic),
                "expected `{}` in lowered math IR:\n{}",
                expected_intrinsic,
                math_body
            );
        }
        assert!(
            math_body.contains("icmp slt i64")
                && math_body.contains("sub i64 0,")
                && math_body.contains("icmp sgt i64")
                && math_body.matches("select i1").count() == 3,
            "expected inline wrapping abs_i64, min_i64, and max_i64 selects in IR:\n{}",
            math_body
        );
        for forbidden_rt_call in [
            "call double @talqor_math_sqrt",
            "call double @talqor_math_abs_f64",
            "call double @talqor_math_floor",
            "call double @talqor_math_ceil",
            "call i64 @talqor_math_abs_i64",
            "call i64 @talqor_math_min_i64",
            "call i64 @talqor_math_max_i64",
        ] {
            assert!(
                !math_body.contains(forbidden_rt_call),
                "unexpected external C call `{}` in lowered math IR:\n{}",
                forbidden_rt_call,
                math_body
            );
        }

        let nonce = std::process::id();
        let llvm_obj = std::env::temp_dir().join(format!("talqor-v18-p2-llvm-{nonce}.o"));
        super::LlvmCompiler::compile_to_object(&mir, &llvm_obj, &LlvmCodegenOptions::default())
            .expect("emit LLVM AOT object for v1.8 Phase 2 inline ARC & math");
        assert!(std::fs::metadata(&llvm_obj).unwrap().len() > 0);
        let _ = std::fs::remove_file(&llvm_obj);
    }

    #[test]
    fn llvm_inlines_tag_list_release_fast_path_and_honors_ablation_and_counters_and_parity() {
        use std::collections::HashSet;

        use crate::ast::BinaryOp;
        use crate::hir::TyKind;
        use crate::mir::*;
        use crate::runtime;

        assert_eq!(crate::codegen::TALQOR_LIST_FLAGS_OFFSET, 40);
        assert_eq!(runtime::LIST_FLAG_FAST_DEC_MASK as u64, 66);

        let list_arc_fn = MirFunction {
            name: "list_release_sites".into(),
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
                            func: "talqor_arc_retain".into(),
                            args: vec![
                                MirOperand::ConstInt(runtime::TAG_LIST),
                                MirOperand::Local(1),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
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

        let const_div_fn = MirFunction {
            name: "const_div_rem_and_time".into(),
            sig: MirFuncSig {
                params: vec![TyKind::Int64, TyKind::Float64, TyKind::Float64],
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
                    name: "a".into(),
                    ty: TyKind::Float64,
                },
                MirLocal {
                    id: 2,
                    name: "b".into(),
                    ty: TyKind::Float64,
                },
                MirLocal {
                    id: 3,
                    name: "d2".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 4,
                    name: "r2".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 5,
                    name: "rm1".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 6,
                    name: "fm".into(),
                    ty: TyKind::Float64,
                },
                MirLocal {
                    id: 7,
                    name: "t".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 8,
                    name: "out".into(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(
                        3,
                        MirRValue::BinaryOp(
                            BinaryOp::Div,
                            MirOperand::Local(0),
                            MirOperand::ConstInt(2),
                            TyKind::Int64,
                        ),
                    ),
                    MirStmt::Assign(
                        4,
                        MirRValue::BinaryOp(
                            BinaryOp::Mod,
                            MirOperand::Local(0),
                            MirOperand::ConstInt(2),
                            TyKind::Int64,
                        ),
                    ),
                    MirStmt::Assign(
                        5,
                        MirRValue::BinaryOp(
                            BinaryOp::Mod,
                            MirOperand::Local(0),
                            MirOperand::ConstInt(-1),
                            TyKind::Int64,
                        ),
                    ),
                    MirStmt::Assign(
                        6,
                        MirRValue::BinaryOp(
                            BinaryOp::Mod,
                            MirOperand::Local(1),
                            MirOperand::Local(2),
                            TyKind::Float64,
                        ),
                    ),
                    MirStmt::Assign(
                        7,
                        MirRValue::RuntimeCall {
                            func: "talqor_time_now_ns".into(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        8,
                        MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(3),
                            MirOperand::Local(4),
                            TyKind::Int64,
                        ),
                    ),
                    MirStmt::Assign(
                        8,
                        MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(8),
                            MirOperand::Local(5),
                            TyKind::Int64,
                        ),
                    ),
                    MirStmt::Assign(
                        8,
                        MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(8),
                            MirOperand::Local(7),
                            TyKind::Int64,
                        ),
                    ),
                ],
                terminator: Some(MirTerminator::Return(MirOperand::Local(8))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: Default::default(),
        };

        let div_zero_fn = MirFunction {
            name: "const_div_zero_guards".into(),
            sig: MirFuncSig {
                params: vec![TyKind::Int64],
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
                    name: "q".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 2,
                    name: "r".into(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(
                        1,
                        MirRValue::BinaryOp(
                            BinaryOp::Div,
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            TyKind::Int64,
                        ),
                    ),
                    MirStmt::Assign(
                        2,
                        MirRValue::BinaryOp(
                            BinaryOp::Mod,
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            TyKind::Int64,
                        ),
                    ),
                ],
                terminator: Some(MirTerminator::Return(MirOperand::Local(2))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: Default::default(),
        };

        let mir = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![
                list_arc_fn,
                const_div_fn,
                div_zero_fn,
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

        // 1. Default config: inline TAG_LIST release (+40 flags & 66) at all 3 sites,
        //    constant-divisor sdiv/srem fast-path, talqor_fmod (no frem), and talqor_time_now_ns.
        let ir = lower_mir_to_ir(&mir);
        let list_body = extract_llvm_fn(&ir, "list_release_sites");
        assert_eq!(
            list_body.matches("label %arc_rel_fast_dec").count(),
            3,
            "expected 3 TAG_LIST fast_dec sites:\n{}",
            list_body
        );
        assert!(
            list_body.contains("getelementptr inbounds i8, ptr %arc_rel_hdr_ptr, i64 40")
                && list_body.contains("and i64 %arc_rel_flags, 66")
                && list_body.contains("icmp sgt i64 %arc_rel_rc, 1")
                && !list_body.contains("!invariant.load"),
            "expected TAG_LIST +40 flags & 66 fast_dec without !invariant.load:\n{}",
            list_body
        );
        assert!(
            !list_body.contains("call void @talqor_arc_retain("),
            "expected inline TAG_LIST retain in default config:\n{}",
            list_body
        );

        let math_body = extract_llvm_fn(&ir, "const_div_rem_and_time");
        assert!(
            math_body.contains("= sdiv i64 ")
                && math_body.contains("= srem i64 ")
                && !math_body.contains("@llvm.trap()")
                && math_body.contains("call double @talqor_fmod(double ")
                && !math_body.contains("frem double")
                && math_body.contains("call i64 @talqor_time_now_ns()"),
            "expected constant-divisor fast-path, talqor_fmod, and now_ns:\n{}",
            math_body
        );

        let div0_body = extract_llvm_fn(&ir, "const_div_zero_guards");
        assert_eq!(
            div0_body.matches("call void @llvm.trap()").count(),
            2,
            "expected constant 0 divisors to still emit @llvm.trap():\n{}",
            div0_body
        );

        // 2. Ablation `--no-inline-list-release`: no TAG_LIST fast_dec, retain still inlined.
        let ctx_abl = inkwell::context::Context::create();
        let ir_abl = super::lower_module_in_context_with_config(
            &ctx_abl,
            &mir,
            crate::CodegenRuntimeConfig {
                inline_list_release: false,
                ..Default::default()
            },
        )
        .expect("lower ablated llvm ir")
        .print_to_string()
        .to_string();
        let list_body_abl = extract_llvm_fn(&ir_abl, "list_release_sites");
        assert_eq!(
            list_body_abl.matches("label %arc_rel_fast_dec").count(),
            0,
            "expected 0 TAG_LIST fast_dec sites when inline_list_release=false:\n{}",
            list_body_abl
        );
        assert!(
            !list_body_abl.contains("call void @talqor_arc_retain("),
            "retain should remain inlined when only inline_list_release is ablated:\n{}",
            list_body_abl
        );

        // 3. `--runtime-counters-json` (`inline_arc_fast_paths = false`): disables BOTH inline
        //    retain and inline release so AOT runtime counters are exact.
        let ctx_cnt = inkwell::context::Context::create();
        let ir_cnt = super::lower_module_in_context_with_config(
            &ctx_cnt,
            &mir,
            crate::CodegenRuntimeConfig {
                inline_arc_fast_paths: false,
                inline_list_release: false,
                ..Default::default()
            },
        )
        .expect("lower counter-exact llvm ir")
        .print_to_string()
        .to_string();
        let list_body_cnt = extract_llvm_fn(&ir_cnt, "list_release_sites");
        assert_eq!(
            list_body_cnt.matches("label %arc_rel_fast_dec").count(),
            0
        );
        assert!(
            list_body_cnt.contains("call void @talqor_arc_retain("),
            "expected C talqor_arc_retain when inline_arc_fast_paths=false:\n{}",
            list_body_cnt
        );
        assert_eq!(
            list_body_cnt.matches("call void @talqor_arc_release(").count(),
            3,
            "expected all 3 releases to call talqor_arc_release when inline_arc_fast_paths=false:\n{}",
            list_body_cnt
        );
    }

    #[test]
    fn llvm_milestone_3b_store_flags_ptr_abi_assume_tbaa_and_sscc_stats() {
        use std::collections::{BTreeMap, HashSet};

        use crate::hir::TyKind;
        use crate::mir::low::{
            ArgumentAccess, FunctionCallAbiSummary, ModuleCallAbiMap, ParamOwnership,
            ReturnOwnership, SsccCompileStats,
        };
        use crate::mir::*;
        use crate::runtime;

        let mut type_layouts = BTreeMap::new();
        type_layouts.insert(
            "Vec2".into(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Vec2".into(),
                type_id: 4100,
                is_structure: true,
                header_bytes: 0,
                num_slots: 2,
                byte_size: 16,
                flags: runtime::META_IS_STRUCTURE | runtime::META_NO_ARC_SLOTS,
                slot_tags: vec![runtime::TAG_INT, runtime::TAG_INT],
                fields: vec![
                    MirFieldLayout {
                        name: "x".into(),
                        ty: TyKind::Int64,
                        field_idx: 0,
                        slot_offset: 0,
                        num_slots: 1,
                        byte_offset: 0,
                        storage: MirFieldStorageKind::ScalarI64,
                    },
                    MirFieldLayout {
                        name: "y".into(),
                        ty: TyKind::Int64,
                        field_idx: 1,
                        slot_offset: 1,
                        num_slots: 1,
                        byte_offset: 8,
                        storage: MirFieldStorageKind::ScalarI64,
                    },
                ],
            },
        );
        type_layouts.insert(
            "Node".into(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Node".into(),
                type_id: 4101,
                is_structure: false,
                header_bytes: 24,
                num_slots: 3,
                byte_size: 48,
                flags: runtime::META_MAY_CYCLE,
                slot_tags: vec![runtime::TAG_OBJECT, runtime::TAG_INT, runtime::TAG_INT],
                fields: vec![
                    MirFieldLayout {
                        name: "next".into(),
                        ty: TyKind::Nullable(Box::new(TyKind::Class("Node".into()))),
                        field_idx: 0,
                        slot_offset: 0,
                        num_slots: 1,
                        byte_offset: 24,
                        storage: MirFieldStorageKind::ArcPtr {
                            tag: runtime::TAG_OBJECT,
                        },
                    },
                    MirFieldLayout {
                        name: "pos".into(),
                        ty: TyKind::Class("Vec2".into()),
                        field_idx: 1,
                        slot_offset: 1,
                        num_slots: 2,
                        byte_offset: 32,
                        storage: MirFieldStorageKind::InlineStruct {
                            struct_name: "Vec2".into(),
                            byte_size: 16,
                            num_slots: 2,
                        },
                    },
                ],
            },
        );

        let helper_ro = MirFunction {
            name: "read_node".into(),
            sig: MirFuncSig {
                params: vec![
                    TyKind::Class("Node".into()),
                    TyKind::Class("Node".into()),
                    TyKind::List(Box::new(TyKind::Class("Node".into()))),
                    TyKind::List(Box::new(TyKind::Float64)),
                ],
                return_ty: TyKind::Class("Node".into()),
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "ro".into(),
                    ty: TyKind::Class("Node".into()),
                },
                MirLocal {
                    id: 1,
                    name: "uniq".into(),
                    ty: TyKind::Class("Node".into()),
                },
                MirLocal {
                    id: 2,
                    name: "xs".into(),
                    ty: TyKind::List(Box::new(TyKind::Class("Node".into()))),
                },
                MirLocal {
                    id: 3,
                    name: "fs".into(),
                    ty: TyKind::List(Box::new(TyKind::Float64)),
                },
                MirLocal {
                    id: 4,
                    name: "taken".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 5,
                    name: "inline_x".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 6,
                    name: "fval".into(),
                    ty: TyKind::Float64,
                },
                MirLocal {
                    id: 7,
                    name: "void_tmp".into(),
                    ty: TyKind::Void,
                },
                MirLocal {
                    id: 8,
                    name: "fresh_ret".into(),
                    ty: TyKind::Class("Node".into()),
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    // T3 destructive-take pattern: MemLoadI64 + ObjStorePtr(flags=2, check_null=2)
                    // on same (Node, 24) field must share leaf TBAA & drop moved val on null base.
                    MirStmt::Assign(
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_mem_load_i64".into(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt(24),
                                MirOperand::ConstInt(1),
                            ],
                            arg_types: vec![TyKind::Int64; 3],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        7,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_obj_store_ptr".into(),
                            args: vec![
                                MirOperand::Local(1),
                                MirOperand::ConstInt(24),
                                MirOperand::ConstInt(runtime::TAG_OBJECT),
                                MirOperand::Local(4),
                                MirOperand::ConstInt(runtime::ARC_STORE_FLAG_SKIP_RELEASE_OLD),
                                MirOperand::ConstInt(2),
                            ],
                            arg_types: vec![TyKind::Int64; 6],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    // InlineStruct field offset (32 in [32, 48)) must use parent `talqor_obj_field`.
                    MirStmt::Assign(
                        5,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_mem_load_i64".into(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt(32),
                                MirOperand::ConstInt(0),
                            ],
                            arg_types: vec![TyKind::Int64; 3],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    // TypedListLoadI64 + TypedListStorePtr(flags=2) share `talqor_list_data_word`;
                    // TypedListLoadF64 uses disjoint `talqor_list_data_f64`.
                    MirStmt::Assign(
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_typed_list_load_i64".into(),
                            args: vec![
                                MirOperand::Local(2),
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(0),
                            ],
                            arg_types: vec![TyKind::Int64; 3],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        7,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_typed_list_store_ptr".into(),
                            args: vec![
                                MirOperand::Local(2),
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(runtime::TAG_OBJECT),
                                MirOperand::Local(4),
                                MirOperand::ConstInt(runtime::ARC_STORE_FLAG_SKIP_RELEASE_OLD),
                                MirOperand::ConstInt(2),
                            ],
                            arg_types: vec![TyKind::Int64; 6],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        6,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_typed_list_load_f64".into(),
                            args: vec![
                                MirOperand::Local(3),
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(0),
                            ],
                            arg_types: vec![TyKind::Int64; 3],
                            ret_ty: TyKind::Float64,
                        },
                    ),
                    MirStmt::Assign(
                        8,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_new".into(),
                            args: vec![MirOperand::ConstInt(1), MirOperand::ConstInt(3)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Class("Node".into()),
                        },
                    ),
                ],
                terminator: Some(MirTerminator::Return(MirOperand::Local(8))),
            }],
            moved_locals: HashSet::from([0, 1, 2, 3, 8]),
            is_closure_body: false,
            is_async_resume: false,
        };

        let addr_taken = MirFunction {
            name: "addr_taken_fn".into(),
            sig: MirFuncSig {
                params: vec![TyKind::Class("Node".into())],
                return_ty: TyKind::Class("Node".into()),
            },
            locals: vec![MirLocal {
                id: 0,
                name: "n".into(),
                ty: TyKind::Class("Node".into()),
            }],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![],
                terminator: Some(MirTerminator::Return(MirOperand::Local(0))),
            }],
            moved_locals: HashSet::from([0]),
            is_closure_body: false,
            is_async_resume: false,
        };

        let main_fn = MirFunction {
            name: "__talqor_main".into(),
            sig: MirFuncSig {
                params: vec![],
                return_ty: TyKind::Void,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "fp".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 1,
                    name: "res".into(),
                    ty: TyKind::Class("Node".into()),
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(0, MirRValue::FuncAddr("addr_taken_fn".into())),
                    MirStmt::Assign(
                        1,
                        MirRValue::Call {
                            func: "read_node".into(),
                            args: vec![
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(0),
                            ],
                            ret_ty: TyKind::Class("Node".into()),
                        },
                    ),
                ],
                terminator: Some(MirTerminator::ReturnVoid),
            }],
            moved_locals: HashSet::from([1]),
            is_closure_body: false,
            is_async_resume: false,
        };

        let mir = MirModule {
            functions: vec![helper_ro, addr_taken, main_fn],
            externs: vec![],
            type_layouts,
        };

        let mut call_abis = ModuleCallAbiMap::new();
        call_abis.insert(
            "read_node".into(),
            FunctionCallAbiSummary {
                param_access: vec![
                    ArgumentAccess::Read,
                    ArgumentAccess::ReadWrite,
                    ArgumentAccess::Read,
                    ArgumentAccess::Read,
                ],
                param_ownership: vec![
                    ParamOwnership::Borrowed,
                    ParamOwnership::MoveUnique,
                    ParamOwnership::Borrowed,
                    ParamOwnership::Borrowed,
                ],
                param_no_header_writes: vec![true, false, false, true],
                return_ownership: ReturnOwnership::Fresh,
                is_internal_direct_only: true,
                field_writes: crate::mir::opt::FieldWriteSummary::UNANALYZED,
            },
        );
        // Even if accidentally marked direct-only, FuncAddr target MUST NOT be promoted.
        call_abis.insert(
            "addr_taken_fn".into(),
            FunctionCallAbiSummary {
                param_access: vec![ArgumentAccess::Read],
                param_ownership: vec![ParamOwnership::Borrowed],
                param_no_header_writes: vec![true],
                return_ownership: ReturnOwnership::Owned,
                is_internal_direct_only: true,
                field_writes: crate::mir::opt::FieldWriteSummary::UNANALYZED,
            },
        );

        let stats = SsccCompileStats {
            emitted: 2,
            eliminated_diffscc: 9,
            eliminated_fresh: 4,
            eliminated_unique: 1,
            eliminated_leaf: 6,
        };
        let meta = super::super::CodegenModuleMetadata {
            call_abis: Some(&call_abis),
            sscc_compile_stats: stats,
            enable_sscc_elision: true,
            sscc_elision_mode: crate::SsccElisionMode::Full,
        };

        // 1. Default fast-path build: no sscc compile stats call; ptr promotion + attrs + assume + 2-level TBAA.
        let ctx_fast = inkwell::context::Context::create();
        let ir_fast = super::lower_module_in_context_with_metadata(
            &ctx_fast,
            &mir,
            crate::CodegenRuntimeConfig::default(),
            meta,
        )
        .expect("lower 3B llvm ir with metadata")
        .print_to_string()
        .to_string();

        let read_node_ir = extract_llvm_fn(&ir_fast, "read_node");
        let read_node_sig = read_node_ir.lines().next().unwrap_or("");
        let (ret_part, rest) = read_node_sig
            .split_once("@read_node(")
            .expect("read_node signature");
        let (params_part, _) = rest.rsplit_once(')').expect("read_node closing paren");
        let params: Vec<&str> = params_part.split(',').collect();
        assert_eq!(params.len(), 4, "expected 4 params:\n{}", read_node_sig);
        assert!(
            ret_part.contains("define internal ")
                && ret_part.contains("noalias")
                && ret_part.contains("align 8")
                && ret_part.contains("dereferenceable_or_null(48)")
                && ret_part.contains("ptr "),
            "expected promoted ptr return with noalias + align 8 + dereferenceable_or_null(48):\n{}",
            read_node_sig
        );
        // param 0: Borrowed + Read + param_no_header_writes=true -> nocapture + readonly + dereferenceable_or_null(48)
        assert!(
            params[0].contains("ptr ")
                && params[0].contains("nocapture")
                && params[0].contains("readonly")
                && params[0].contains("align 8")
                && params[0].contains("dereferenceable_or_null(48)"),
            "expected param 0 Borrowed+Read+no_header_writes attrs:\n{}",
            params[0]
        );
        // param 1: MoveUnique -> noalias + dereferenceable_or_null(48) (never readonly/nocapture/nofree)
        assert!(
            params[1].contains("ptr ")
                && params[1].contains("noalias")
                && params[1].contains("align 8")
                && params[1].contains("dereferenceable_or_null(48)")
                && !params[1].contains("readonly")
                && !params[1].contains("nocapture"),
            "expected param 1 MoveUnique attrs:\n{}",
            params[1]
        );
        // param 2: List Borrowed + Read + param_no_header_writes=false -> nocapture + dereferenceable_or_null(56), NO readonly
        assert!(
            params[2].contains("ptr ")
                && params[2].contains("nocapture")
                && !params[2].contains("readonly")
                && params[2].contains("align 8")
                && params[2].contains("dereferenceable_or_null(56)"),
            "expected param 2 List Borrowed without readonly when header writes possible:\n{}",
            params[2]
        );
        // param 3: List Borrowed + Read + param_no_header_writes=true -> nocapture + readonly + dereferenceable_or_null(56)
        assert!(
            params[3].contains("ptr ")
                && params[3].contains("nocapture")
                && params[3].contains("readonly")
                && params[3].contains("align 8")
                && params[3].contains("dereferenceable_or_null(56)"),
            "expected param 3 List Borrowed+Read+no_header_writes attrs:\n{}",
            params[3]
        );
        assert!(
            !read_node_sig.contains("nonnull")
                && !read_node_sig.contains("nofree")
                && !read_node_sig.contains("dereferenceable("),
            "forbidden UB attrs (nonnull/nofree/dereferenceable) must never appear:\n{}",
            read_node_sig
        );
        // FuncAddr target stays i64!
        let addr_taken_ir = extract_llvm_fn(&ir_fast, "addr_taken_fn");
        assert!(
            addr_taken_ir.starts_with("define internal i64 @addr_taken_fn(i64 "),
            "FuncAddr target must remain i64:\n{}",
            addr_taken_ir
        );
        // Post-null-guard @llvm.assume with dereferenceable + align bundles (both 48B Node and 56B List).
        assert!(
            read_node_ir.contains("call void @llvm.assume(i1 true) [ \"dereferenceable\"(ptr ")
                && read_node_ir.contains(", i64 48), \"align\"(ptr ")
                && read_node_ir.contains(", i64 56), \"align\"(ptr "),
            "expected post-guard @llvm.assume operand bundles for Node(48) and List(56):\n{}",
            read_node_ir
        );
        // ObjStorePtr(flags=2) & TypedListStorePtr(flags=2) omit old-value loads AND drop moved val on null/OOB.
        assert!(
            !read_node_ir.contains("%obj_old_ptr")
                && !read_node_ir.contains("%tlist_old_ptr")
                && read_node_ir.contains("obj_null_err:")
                && read_node_ir.contains("tlist_oob_drop:"),
            "flags=2 must skip old_val load/release while keeping null/OOB drop for moved value:\n{}",
            read_node_ir
        );
        // 2-level TBAA nodes: unified list_data_word, separate list_data_f64, per-field Node.24, parent for InlineStruct Node.32.
        assert!(
            ir_fast.contains("!\"talqor_list_data_word\"")
                && ir_fast.contains("!\"talqor_list_data_f64\"")
                && ir_fast.contains("!\"talqor_obj_field.Node.24\"")
                && !ir_fast.contains("!\"talqor_obj_field.Node.32\""),
            "expected 2-level TBAA with Node.24 leaf and parent fallback for InlineStruct offset 32:\n{}",
            ir_fast
        );
        let main_fast = extract_llvm_fn(&ir_fast, "__talqor_main");
        assert!(
            !main_fast.contains("talqor_rt_record_sscc_compile_stats"),
            "sscc compile stats call must be omitted when inline_arc_fast_paths=true:\n{}",
            main_fast
        );

        // 2. Counter-exact build (`--runtime-counters-json`): `__talqor_main` records SSCC stats.
        let ctx_cnt = inkwell::context::Context::create();
        let ir_cnt = super::lower_module_in_context_with_metadata(
            &ctx_cnt,
            &mir,
            crate::CodegenRuntimeConfig {
                inline_arc_fast_paths: false,
                inline_list_release: false,
                ..Default::default()
            },
            meta,
        )
        .expect("lower 3B counter llvm ir")
        .print_to_string()
        .to_string();
        let main_cnt = extract_llvm_fn(&ir_cnt, "__talqor_main");
        assert!(
            main_cnt.contains("call void @talqor_rt_record_sscc_compile_stats(i64 2, i64 9, i64 4, i64 1, i64 6)"),
            "expected __talqor_main to record SSCC compile stats when counters active:\n{}",
            main_cnt
        );
    }

    #[test]
    fn llvm_milestone_3c_sscc_pure_acyclic_decref_inline_barrier_compressed_and_diag_table() {
        use std::collections::{BTreeMap, HashSet};
        use crate::hir::TyKind;
        use crate::mir::*;
        use crate::runtime;

        let mut type_layouts = BTreeMap::new();
        type_layouts.insert(
            "Node".into(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Node".into(),
                type_id: 4101,
                is_structure: false,
                header_bytes: 24,
                flags: runtime::META_MAY_CYCLE,
                byte_size: 32,
                num_slots: 1,
                slot_tags: vec![runtime::TAG_OBJECT],
                fields: vec![MirFieldLayout {
                    name: "next".into(),
                    field_idx: 0,
                    slot_offset: 0,
                    num_slots: 1,
                    byte_offset: 24,
                    storage: MirFieldStorageKind::ArcPtr {
                        tag: runtime::TAG_OBJECT,
                    },
                    ty: TyKind::nullable(TyKind::Class("Node".into())),
                }],
            },
        );

        let link_fn = MirFunction {
            name: "link_nodes".into(),
            sig: MirFuncSig {
                params: vec![TyKind::Class("Node".into()), TyKind::Class("Node".into())],
                return_ty: TyKind::Void,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "a".into(),
                    ty: TyKind::Class("Node".into()),
                },
                MirLocal {
                    id: 1,
                    name: "b".into(),
                    ty: TyKind::Class("Node".into()),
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
                            MirOperand::ConstInt(runtime::ARC_STORE_FLAG_RETAIN_NEW),
                            MirOperand::ConstInt(1),
                        ],
                        arg_types: vec![TyKind::Int64; 6],
                        ret_ty: TyKind::Void,
                    },
                )],
                terminator: Some(MirTerminator::ReturnVoid),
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
            functions: vec![link_fn, main_fn],
            externs: vec![],
            type_layouts,
        };

        // 1. Base SSCC: pure-acyclic decref (no +16/+40 flag load) + inline-guarded barrier.
        let ctx_base = inkwell::context::Context::create();
        let ir_base = super::lower_module_in_context_with_config(
            &ctx_base,
            &mir,
            crate::CodegenRuntimeConfig {
                cycle_collector: crate::CycleCollectorMode::Sscc,
                inline_arc_fast_paths: true,
                inline_list_release: true,
                stack_scalar_lists: true,
                sscc_compress_scc: false,
                sscc_diag_cycles: false,
                sscc_site_profile: false,
                br_live_root_filter: false,
                sscc_hazard_shadow: false,
                sscc_unsafe_hazard: None,
                skip_low_verifier: false,
            },
        )
        .expect("lower 3C base SSCC llvm ir")
        .print_to_string()
        .to_string();

        let link_base = extract_llvm_fn(&ir_base, "link_nodes");
        assert!(
            link_base.contains("icmp sgt i64 %arc_rel_rc, 1")
                && !link_base.contains("%arc_rel_vt")
                && !link_base.contains("%arc_rel_flags")
                && link_base.contains("and i64 %sscc_hdr_val, 1")
                && link_base.contains("call void @talqor_sscc_record_witness(i64 5,")
                && !link_base.contains("talqor_sscc_release_and_guard_compressed"),
            "base SSCC must emit pure-acyclic decref and inline-guarded witness barrier:\n{}",
            link_base
        );

        // 2. Opt-in `--sscc-compress-scc --sscc-diag-cycles`: compressed old_val guard BEFORE
        //    store barrier + `.rodata` witness table registered in `__talqor_main`.
        let ctx_opt = inkwell::context::Context::create();
        let ir_opt = super::lower_module_in_context_with_config(
            &ctx_opt,
            &mir,
            crate::CodegenRuntimeConfig {
                cycle_collector: crate::CycleCollectorMode::Sscc,
                inline_arc_fast_paths: true,
                inline_list_release: true,
                stack_scalar_lists: true,
                sscc_compress_scc: true,
                sscc_diag_cycles: true,
                sscc_site_profile: false,
                br_live_root_filter: false,
                sscc_hazard_shadow: false,
                sscc_unsafe_hazard: None,
                skip_low_verifier: false,
            },
        )
        .expect("lower 3C opt-in SSCC llvm ir")
        .print_to_string()
        .to_string();

        assert!(
            ir_opt.contains("@__talqor_sscc_witness_sites ="),
            "expected .rodata witness site table global under --sscc-diag-cycles:\n{}",
            ir_opt
        );
        let main_opt = extract_llvm_fn(&ir_opt, "__talqor_main");
        assert!(
            main_opt.contains("call void @talqor_sscc_register_witness_sites("),
            "expected __talqor_main to register witness site table:\n{}",
            main_opt
        );
        let link_opt = extract_llvm_fn(&ir_opt, "link_nodes");
        let guard_pos = link_opt
            .find("call void @talqor_sscc_release_and_guard_compressed(")
            .unwrap_or_else(|| {
                panic!(
                    "expected compressed-SCC old_val guard under --sscc-compress-scc:\n{}",
                    link_opt
                )
            });
        let barrier_pos = link_opt
            .find("call void @talqor_sscc_record_witness_site(")
            .unwrap_or_else(|| {
                panic!(
                    "expected site-attributed store barrier under --sscc-diag-cycles:\n{}",
                    link_opt
                )
            });
        assert!(
            guard_pos < barrier_pos,
            "Guardrail C requires compressed-SCC old_val guard BEFORE store barrier:\n{}",
            link_opt
        );

        // 2b. Phase 7B `--sscc-site-profile`: emits writable `@__talqor_sscc_site_counts`,
        //     registers it in `__talqor_main`, and bumps the per-site counter BEFORE the
        //     inline witness-bit short-circuit (`and i64 %sscc_hdr_val, 1`).
        let ctx_prof = inkwell::context::Context::create();
        let ir_prof = super::lower_module_in_context_with_config(
            &ctx_prof,
            &mir,
            crate::CodegenRuntimeConfig {
                cycle_collector: crate::CycleCollectorMode::Sscc,
                inline_arc_fast_paths: true,
                inline_list_release: true,
                stack_scalar_lists: true,
                sscc_compress_scc: false,
                sscc_diag_cycles: false,
                sscc_site_profile: true,
                br_live_root_filter: false,
                sscc_hazard_shadow: false,
                sscc_unsafe_hazard: None,
                skip_low_verifier: false,
            },
        )
        .expect("lower 7B site-profile llvm ir")
        .print_to_string()
        .to_string();
        assert!(
            ir_prof.contains("@__talqor_sscc_site_counts ="),
            "expected site-profile global under --sscc-site-profile:\n{}",
            ir_prof
        );
        let main_prof = extract_llvm_fn(&ir_prof, "__talqor_main");
        assert!(
            main_prof.contains("call void @talqor_sscc_register_site_profile("),
            "expected __talqor_main to register site-profile buffer:\n{}",
            main_prof
        );
        let link_prof = extract_llvm_fn(&ir_prof, "link_nodes");
        let bump_pos = link_prof
            .find("%sscc_site_cnt_next")
            .unwrap_or_else(|| panic!("expected site-profile bump in link_nodes:\n{}", link_prof));
        let bit_pos = link_prof
            .find("and i64 %sscc_hdr_val, 1")
            .unwrap_or_else(|| panic!("expected inline witness-bit check in link_nodes:\n{}", link_prof));
        assert!(
            bump_pos < bit_pos,
            "Phase 7B site-profile bump MUST precede inline witness-bit short-circuit:\n{}",
            link_prof
        );

        // 3. `#171` B1 regression: hidden `__sret` (param 0 of struct-returning functions)
        //    must be treated as non-heap across both `ArcPtr` and `DynamicAny` stores under
        //    `--cycle-collector=sscc --sscc-compress-scc --sscc-diag-cycles` (zero heap
        //    SSCC barriers/compressed guards and `ARC_STORE_FLAG_NON_HEAP_BASE` set).
        let sret_src = r#"
class CycleNode {
    next: CycleNode? = none
    val: int = 0
    fn _init(v: int) {
        self.next = none
        self.val = v
    }
}

struct TinyRef {
    node: CycleNode? = none
    fn _init(n: CycleNode?) {
        self.node = n
    }
}

struct TinyAny {
    payload = ([0, "seed"])[0]
}

fn make_tiny_ref(n: CycleNode) -> TinyRef {
    return TinyRef(n)
}

fn make_tiny_any(n: CycleNode) -> TinyAny {
    return TinyAny { payload: n }
}

let seed = CycleNode(1)
let a = make_tiny_ref(seed)
let b = make_tiny_any(seed)
"#;
        let mut sret_opts = crate::CompilationOptions::build_defaults();
        sret_opts.runtime.cycle_collector = crate::CycleCollectorMode::Sscc;
        sret_opts.runtime.sscc_compress_scc = true;
        sret_opts.runtime.sscc_diag_cycles = true;
        let sret_codegen_cfg = sret_opts.codegen_runtime_config();
        let (sret_mir, sret_report) = crate::lower_source_to_mir(
            sret_src,
            None,
            crate::hir::ModuleResolutionContext::new(None),
            sret_opts,
        )
        .expect("lower sret regression source");
        let ctx_sret = inkwell::context::Context::create();
        let ir_sret = super::lower_module_in_context_with_metadata(
            &ctx_sret,
            &sret_mir,
            sret_codegen_cfg,
            crate::codegen::CodegenModuleMetadata {
                call_abis: Some(&sret_report.optimization.call_abis),
                sscc_compile_stats: sret_report.optimization.sscc_compile_stats,
                enable_sscc_elision: true,
                sscc_elision_mode: crate::SsccElisionMode::Full,
            },
        )
        .expect("lower sret regression llvm ir")
        .print_to_string()
        .to_string();

        for fn_name in ["make_tiny_ref", "make_tiny_any"] {
            let fn_ir = extract_llvm_fn(&ir_sret, fn_name);
            assert!(
                !fn_ir.contains("talqor_sscc_record_witness")
                    && !fn_ir.contains("talqor_sscc_release_and_guard_compressed"),
                "__sret struct-returning fn `{}` must never emit heap SSCC barriers or compressed guards:\n{}",
                fn_name,
                fn_ir
            );
        }
        let tiny_any_ir = extract_llvm_fn(&ir_sret, "make_tiny_any");
        let any_store_lines: Vec<&str> = tiny_any_ir
            .lines()
            .filter(|l| l.contains("@talqor_intrinsic_obj_store_any("))
            .collect();
        assert!(
            !any_store_lines.is_empty(),
            "expected at least one talqor_intrinsic_obj_store_any call in make_tiny_any:\n{}",
            tiny_any_ir
        );
        for line in &any_store_lines {
            let args_part = line
                .split("@talqor_intrinsic_obj_store_any(")
                .nth(1)
                .and_then(|s| s.split(')').next())
                .unwrap_or("");
            let args: Vec<&str> = args_part.split(',').map(|s| s.trim()).collect();
            assert!(args.len() >= 5, "unexpected obj_store_any call: {}", line);
            let flags_arg = args[4];
            let has_non_heap_flag = flags_arg.contains("non_heap_store_flags")
                || flags_arg
                    .strip_prefix("i64 ")
                    .and_then(|n| n.parse::<i64>().ok())
                    .is_some_and(|v| (v & runtime::ARC_STORE_FLAG_NON_HEAP_BASE) != 0);
            assert!(
                has_non_heap_flag,
                "make_tiny_any obj_store_any must set ARC_STORE_FLAG_NON_HEAP_BASE (bit 2), got `{}` in:\n{}",
                flags_arg,
                line
            );
        }
    }

    #[test]
    fn llvm_milestone_4a_payload_enum_match_lowmir_100pct_and_sscc() {
        let src = r#"
struct Vec2 { x: float, y: float }
enum RbKey { Sign(int), Voxel(Vec2) }
enum JsonVal { Null, Arr(list[JsonVal]), Obj(JsonObj) }
class JsonObj { vals: list[JsonVal] = [] }

fn score_key(k: RbKey) -> int {
    return match k {
        RbKey.Sign(i) => i,
        RbKey.Voxel(v) => int(v.x + v.y),
    }
}

fn make_tree() -> JsonVal {
    let o = JsonObj()
    let v = JsonVal.Obj(o)
    append(o.vals, JsonVal.Null)
    return v
}

let s = score_key(RbKey.Voxel(Vec2(3.0, 4.0)))
let t = make_tree()
"#;
        let mut opts = crate::CompilationOptions::build_defaults();
        opts.runtime.cycle_collector = crate::CycleCollectorMode::Sscc;
        let codegen_cfg = opts.codegen_runtime_config();
        let (mir, report) = crate::lower_source_to_mir(
            src,
            None,
            crate::hir::ModuleResolutionContext::new(None),
            opts,
        )
        .expect("lower Milestone 4A LLVM test source");

        let (before_low, before_fb) = crate::mir::low::low_codegen_counters();
        let ctx = inkwell::context::Context::create();
        let ir = super::lower_module_in_context_with_metadata(
            &ctx,
            &mir,
            codegen_cfg,
            crate::codegen::CodegenModuleMetadata {
                call_abis: Some(&report.optimization.call_abis),
                sscc_compile_stats: report.optimization.sscc_compile_stats,
                enable_sscc_elision: true,
                sscc_elision_mode: crate::SsccElisionMode::Full,
            },
        )
        .expect("LLVM 18 LowMIR lowering for Milestone 4A payload enum + match must succeed")
        .print_to_string()
        .to_string();
        let (after_low, after_fb) = crate::mir::low::low_codegen_counters();
        assert!(
            after_low > before_low && after_fb == before_fb,
            "LLVM LowMIR coverage must be 100% with 0 fallback (before={before_low}/{before_fb}, after={after_low}/{after_fb})"
        );
        assert!(
            ir.contains("define ") && ir.contains("@score_key("),
            "expected score_key LLVM function in generated IR"
        );
        // Verify closed SCC sharpening: RbKey is acyclic leaf (META_MAY_CYCLE == 0), JsonVal is cyclic.
        let sccs = crate::mir::opt::type_scc::compute_type_sccs(&mir.type_layouts);
        assert_eq!(mir.type_layouts["RbKey"].flags & crate::runtime::META_MAY_CYCLE, 0);
        assert_ne!(mir.type_layouts["JsonVal"].flags & crate::runtime::META_MAY_CYCLE, 0);
        assert_ne!(
            sccs.scc_of_enum("JsonVal").0,
            crate::mir::low::SCC_ID_UNIVERSAL
        );
    }
}
