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

use std::collections::{BTreeMap, HashMap, HashSet};
use std::env;
use std::ffi::{c_char, c_uint};
use std::path::{Path, PathBuf};
use std::process::Command;

use inkwell::attributes::{Attribute, AttributeLoc};
use inkwell::basic_block::BasicBlock;
use inkwell::builder::Builder;
use inkwell::context::Context;
use inkwell::intrinsics::Intrinsic;
use inkwell::module::{Linkage, Module};
use inkwell::types::{AsTypeRef, BasicMetadataTypeEnum, BasicTypeEnum, FunctionType};
use inkwell::values::{
    AsValueRef, BasicMetadataValueEnum, BasicValue, BasicValueEnum, FunctionValue, GlobalValue,
    IntValue, MetadataValue, PointerValue,
};
use inkwell::{AddressSpace, FloatPredicate, IntPredicate};

use crate::ast::{BinaryOp, UnaryOp};
use crate::hir::{HirExternFunction, TyKind};
use crate::mir::low::{
    ArgumentAccess, ModuleCallAbiMap, ParamOwnership, ReturnOwnership, SsccCompileStats,
};
use crate::mir::opt::MirRuntimeIntrinsic;
use crate::mir::*;
use crate::runtime;
use crate::{LlvmCodegenOptions, LlvmCpuTarget};

use super::{
    arc_cleanup_tag, backend_runtime_fast_path, build_type_meta_words, is_i64_word_ty,
    is_inline_direct_slot_base_access, is_inline_typed_list_access, runtime_signature_is,
    type_meta_symbol_name, BackendRuntimeFastPath, StackStructAnalysis, TypedBufferElement,
    TALQOR_CONTAINER_LEN_OFFSET, TALQOR_LIST_DATA_PTR_OFFSET, TALQOR_LIST_FLAGS_OFFSET,
    TALQOR_LIST_I64_ELEMENT_BYTES, TALQOR_OBJ_VTABLE_PTR_OFFSET, TALQOR_VECTOR_DATA_PTR_OFFSET,
    TALQOR_VECTOR_ELEMENT_BYTES,
};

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
    let prepared = crate::mir::low::prepare_module_for_codegen(mir);
    super::report_low_codegen_selection(&prepared);
    let mir = &prepared.module;
    let module = context.create_module("talqor_module");
    let builder = context.create_builder();

    let mut lowering = Lowering::new(context, &module, &builder, codegen_cfg, metadata);
    lowering.declare_runtime_functions();
    lowering.declare_type_metadata(mir);
    lowering.declare_extern_functions(&mir.externs);
    lowering.declare_user_functions(mir);

    for func in &mir.functions {
        lowering.define_function(func, mir)?;
    }

    // Structural sanity check before handing the IR to clang.
    module
        .verify()
        .map_err(|e| format!("llvm verify: {}", e.to_string()))?;

    Ok(module)
}

// ---------------------------------------------------------------------------
// Lowering state & LLVM 18 2-Level Struct-Path TBAA
// ---------------------------------------------------------------------------

const TALQOR_LIST_DEREF_BYTES: u64 = std::mem::size_of::<runtime::TalqorList>() as u64;

struct TalqorTbaa<'ctx> {
    kind_id: u32,
    arc_rc: MetadataValue<'ctx>,
    obj_hdr: MetadataValue<'ctx>,
    list_hdr: MetadataValue<'ctx>,
    list_data: MetadataValue<'ctx>,
    /// Unified leaf for BOTH `TypedListLoadI64`/`StoreI64` and `TypedListLoadPtr`/`StorePtr`
    /// so destructive-take (`TypedListLoadPtr -> TypedListLoadI64` + `TypedListStorePtr`)
    /// never creates cross-tag TBAA UB.
    list_data_word: MetadataValue<'ctx>,
    /// Disjoint leaf under `talqor_list_data` for `f64` list and vector elements.
    list_data_f64: MetadataValue<'ctx>,
    obj_field_ty: MetadataValue<'ctx>,
    obj_field: MetadataValue<'ctx>,
    obj_field_leaves: HashMap<(String, i64), MetadataValue<'ctx>>,
}

impl<'ctx> TalqorTbaa<'ctx> {
    fn new(ctx: &'ctx Context) -> Self {
        let kind_id = ctx.get_kind_id("tbaa");
        let root = ctx.metadata_node(&[ctx.metadata_string("Talqor TBAA").into()]);
        let zero = ctx.i64_type().const_zero();
        let make_ty = |name: &str, parent: MetadataValue<'ctx>| -> MetadataValue<'ctx> {
            ctx.metadata_node(&[ctx.metadata_string(name).into(), parent.into(), zero.into()])
        };
        let make_tag = |ty: MetadataValue<'ctx>| -> MetadataValue<'ctx> {
            ctx.metadata_node(&[ty.into(), ty.into(), zero.into()])
        };
        let list_data_ty = make_ty("talqor_list_data", root);
        let obj_field_ty = make_ty("talqor_obj_field", root);
        Self {
            kind_id,
            arc_rc: make_tag(make_ty("talqor_arc_rc", root)),
            obj_hdr: make_tag(make_ty("talqor_obj_hdr", root)),
            list_hdr: make_tag(make_ty("talqor_list_hdr", root)),
            list_data: make_tag(list_data_ty),
            list_data_word: make_tag(make_ty("talqor_list_data_word", list_data_ty)),
            list_data_f64: make_tag(make_ty("talqor_list_data_f64", list_data_ty)),
            obj_field_ty,
            obj_field: make_tag(obj_field_ty),
            obj_field_leaves: HashMap::new(),
        }
    }

    fn obj_field_leaf(
        &mut self,
        ctx: &'ctx Context,
        class_name: &str,
        byte_offset: i64,
    ) -> MetadataValue<'ctx> {
        let key = (class_name.to_string(), byte_offset);
        if let Some(&tag) = self.obj_field_leaves.get(&key) {
            return tag;
        }
        let zero = ctx.i64_type().const_zero();
        let leaf_name = format!("talqor_obj_field.{class_name}.{byte_offset}");
        let leaf_ty = ctx.metadata_node(&[
            ctx.metadata_string(&leaf_name).into(),
            self.obj_field_ty.into(),
            zero.into(),
        ]);
        let leaf_tag = ctx.metadata_node(&[leaf_ty.into(), leaf_ty.into(), zero.into()]);
        self.obj_field_leaves.insert(key, leaf_tag);
        leaf_tag
    }
}

struct Lowering<'ctx, 'a> {
    ctx: &'ctx Context,
    module: &'a Module<'ctx>,
    builder: &'a Builder<'ctx>,
    tbaa: TalqorTbaa<'ctx>,
    codegen_cfg: crate::CodegenRuntimeConfig,
    call_abis: Option<&'a ModuleCallAbiMap>,
    sscc_compile_stats: SsccCompileStats,
    runtime_funcs: HashMap<String, FunctionValue<'ctx>>,
    user_funcs: HashMap<String, FunctionValue<'ctx>>,
    type_meta: HashMap<i64, GlobalValue<'ctx>>,
}

impl<'ctx, 'a> Lowering<'ctx, 'a> {
    fn new(
        ctx: &'ctx Context,
        module: &'a Module<'ctx>,
        builder: &'a Builder<'ctx>,
        codegen_cfg: crate::CodegenRuntimeConfig,
        metadata: super::CodegenModuleMetadata<'a>,
    ) -> Self {
        Self {
            ctx,
            module,
            builder,
            tbaa: TalqorTbaa::new(ctx),
            codegen_cfg,
            call_abis: metadata.call_abis,
            sscc_compile_stats: metadata.sscc_compile_stats,
            runtime_funcs: HashMap::new(),
            user_funcs: HashMap::new(),
            type_meta: HashMap::new(),
        }
    }

    fn declare_type_metadata(&mut self, mir: &MirModule) {
        let i64t = self.ctx.i64_type();
        for layout in mir.type_layouts.values() {
            if self.type_meta.contains_key(&layout.type_id) {
                continue;
            }
            let words = build_type_meta_words(layout);
            let arr_ty = i64t.array_type(words.len() as u32);
            let word_vals: Vec<IntValue<'ctx>> = words
                .iter()
                .map(|&w| i64t.const_int(w as u64, true))
                .collect();
            let init = i64t.const_array(&word_vals);
            let sym_name = type_meta_symbol_name(layout.type_id);
            let global = self.module.add_global(arr_ty, None, &sym_name);
            global.set_linkage(Linkage::Internal);
            global.set_initializer(&init);
            global.set_constant(true);
            global.set_unnamed_addr(true);
            global.set_alignment(8);
            self.type_meta.insert(layout.type_id, global);
        }
    }

    // --- Function declaration ---

    fn declare_runtime_functions(&mut self) {
        // (name, param tys, optional return ty). Keep this list in sync with
        // the Cranelift rt_sigs table in `codegen::mod`; both backends
        // declare the same runtime surface.
        #[derive(Copy, Clone)]
        enum RtTy {
            I64,
            F64,
        }

        let i64t = self.ctx.i64_type();
        let f64t = self.ctx.f64_type();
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
            // Milestone 3A runtime configuration, counters & SSCC hooks (ADR 0014)
            (
                "talqor_rt_configure",
                &[RtTy::I64, RtTy::I64, RtTy::I64],
                None,
            ),
            ("talqor_rt_apply_env_overrides", &[], None),
            ("talqor_runtime_counters_enable", &[RtTy::I64], None),
            ("talqor_runtime_counters_reset", &[], None),
            ("talqor_runtime_counters_print_json", &[], None),
            ("talqor_sscc_record_witness", &[RtTy::I64, RtTy::I64], None),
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

        for (name, params, ret) in full {
            let param_tys: Vec<BasicMetadataTypeEnum<'ctx>> =
                params.iter().copied().map(to_param).collect();
            let fn_ty: FunctionType<'ctx> = match ret {
                Some(RtTy::I64) => i64t.fn_type(&param_tys, false),
                Some(RtTy::F64) => f64t.fn_type(&param_tys, false),
                None => self.ctx.void_type().fn_type(&param_tys, false),
            };
            let fn_val = self
                .module
                .add_function(name, fn_ty, Some(Linkage::External));
            self.runtime_funcs.insert((*name).to_string(), fn_val);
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
                    None => self.ctx.void_type().fn_type(&param_tys, false),
                };
                let fn_val = self
                    .module
                    .add_function(name, fn_ty, Some(Linkage::External));
                self.runtime_funcs.insert((*name).to_string(), fn_val);
            }
        }
    }

    /// Declare user-written `extern "C"` functions (ADR 0001).
    /// Treated identically to runtime functions from codegen's perspective —
    /// stored in `runtime_funcs` so the existing RuntimeCall path finds them.
    fn declare_extern_functions(&mut self, externs: &[HirExternFunction]) {
        for ext in externs {
            let param_tys: Vec<BasicMetadataTypeEnum<'ctx>> = ext
                .params
                .iter()
                .map(|t| ty_to_llvm_meta(self.ctx, t))
                .collect();
            let fn_ty = fn_type_for(self.ctx, &param_tys, &ext.return_ty);
            let fn_val = self
                .module
                .add_function(&ext.name, fn_ty, Some(Linkage::External));
            self.runtime_funcs.insert(ext.name.clone(), fn_val);
        }
    }

    fn add_enum_attr(&self, fn_val: FunctionValue<'ctx>, loc: AttributeLoc, name: &str, val: u64) {
        let kind_id = Attribute::get_named_enum_kind_id(name);
        if kind_id != 0 {
            let attr = self.ctx.create_enum_attribute(kind_id, val);
            fn_val.add_attribute(loc, attr);
        }
    }

    fn declare_user_functions(&mut self, mir: &MirModule) {
        let mut func_addr_targets: HashSet<&str> = HashSet::new();
        let mut sig_by_name: HashMap<&str, &MirFuncSig> = HashMap::new();
        for func in &mir.functions {
            sig_by_name.insert(func.name.as_str(), &func.sig);
            for block in &func.blocks {
                for stmt in &block.stmts {
                    let MirStmt::Assign(_, MirRValue::FuncAddr(name)) = stmt else {
                        continue;
                    };
                    func_addr_targets.insert(name.as_str());
                }
            }
        }
        let extern_names: HashSet<&str> = mir.externs.iter().map(|e| e.name.as_str()).collect();
        let mut call_incompatible: HashSet<&str> = HashSet::new();
        for func in &mir.functions {
            for block in &func.blocks {
                for stmt in &block.stmts {
                    let MirStmt::Assign(
                        _,
                        MirRValue::Call {
                            func: callee,
                            args,
                            ret_ty,
                        },
                    ) = stmt
                    else {
                        continue;
                    };
                    if let Some(sig) = sig_by_name.get(callee.as_str()) {
                        if args.len() != sig.params.len()
                            || (*ret_ty == TyKind::Void) != (sig.return_ty == TyKind::Void)
                        {
                            call_incompatible.insert(callee.as_str());
                        }
                    }
                }
            }
        }

        let ptr_ty = self.ctx.ptr_type(AddressSpace::default());
        for func in &mir.functions {
            let summary_opt = self.call_abis.and_then(|map| map.get(&func.name)).filter(|s| {
                s.is_internal_direct_only
                    && func.name != "__talqor_main"
                    && !func.is_closure_body
                    && !func.is_async_resume
                    && !func.locals.first().is_some_and(|l| l.name == "__sret")
                    && !func_addr_targets.contains(func.name.as_str())
                    && !extern_names.contains(func.name.as_str())
                    && !call_incompatible.contains(func.name.as_str())
                    && s.param_access.len() == func.sig.params.len()
                    && s.param_ownership.len() == func.sig.params.len()
                    && s.param_no_header_writes.len() == func.sig.params.len()
            });

            let param_deref: Vec<Option<u64>> = if summary_opt.is_some() {
                func.sig
                    .params
                    .iter()
                    .map(|t| llvm_promoted_ptr_deref_bytes(t, &mir.type_layouts))
                    .collect()
            } else {
                vec![None; func.sig.params.len()]
            };

            let ret_deref: Option<u64> = summary_opt.and_then(|s| {
                if func.sig.return_ty != TyKind::Void
                    && matches!(
                        s.return_ownership,
                        ReturnOwnership::Fresh
                            | ReturnOwnership::Owned
                            | ReturnOwnership::Borrowed { .. }
                    )
                {
                    llvm_promoted_ptr_deref_bytes(&func.sig.return_ty, &mir.type_layouts)
                } else {
                    None
                }
            });

            let param_tys: Vec<BasicMetadataTypeEnum<'ctx>> = func
                .sig
                .params
                .iter()
                .enumerate()
                .map(|(i, t)| {
                    if param_deref[i].is_some() {
                        BasicMetadataTypeEnum::PointerType(ptr_ty)
                    } else {
                        ty_to_llvm_meta(self.ctx, t)
                    }
                })
                .collect();

            let fn_ty = if ret_deref.is_some() {
                ptr_ty.fn_type(&param_tys, false)
            } else {
                fn_type_for(self.ctx, &param_tys, &func.sig.return_ty)
            };

            // __talqor_main is visible to the linker wrapper; everything else
            // is internal to the object file.
            let linkage = if func.name == "__talqor_main" {
                Linkage::External
            } else {
                Linkage::Internal
            };
            let fn_val = self.module.add_function(&func.name, fn_ty, Some(linkage));

            if let Some(summary) = summary_opt {
                for (i, deref_opt) in param_deref.iter().enumerate() {
                    let Some(deref_bytes) = *deref_opt else {
                        continue;
                    };
                    let loc = AttributeLoc::Param(i as u32);
                    // Always emit `dereferenceable_or_null` (NEVER `nonnull` / `dereferenceable`):
                    // ZeroInit / raise paths may pass null `0` even for non-nullable types.
                    self.add_enum_attr(fn_val, loc, "dereferenceable_or_null", deref_bytes);
                    self.add_enum_attr(fn_val, loc, "align", 8);
                    match summary.param_ownership[i] {
                        ParamOwnership::MoveUnique => {
                            // Never emit `nofree` on Move/MoveUnique (callee may deallocate).
                            self.add_enum_attr(fn_val, loc, "noalias", 0);
                        }
                        ParamOwnership::Borrowed => {
                            if summary.param_access[i] != ArgumentAccess::Capture {
                                self.add_enum_attr(fn_val, loc, "nocapture", 0);
                            }
                            if summary.param_access[i] == ArgumentAccess::Read
                                && summary.param_no_header_writes[i]
                            {
                                self.add_enum_attr(fn_val, loc, "readonly", 0);
                            }
                        }
                        ParamOwnership::Move | ParamOwnership::None => {}
                    }
                }
                if let Some(deref_bytes) = ret_deref {
                    self.add_enum_attr(
                        fn_val,
                        AttributeLoc::Return,
                        "dereferenceable_or_null",
                        deref_bytes,
                    );
                    self.add_enum_attr(fn_val, AttributeLoc::Return, "align", 8);
                    if summary.return_ownership == ReturnOwnership::Fresh {
                        self.add_enum_attr(fn_val, AttributeLoc::Return, "noalias", 0);
                    }
                }
            }

            self.user_funcs.insert(func.name.clone(), fn_val);
        }
    }

    // --- Function definition ---

    fn define_function(&mut self, func: &MirFunction, mir: &MirModule) -> Result<(), String> {
        let fn_val = *self
            .user_funcs
            .get(&func.name)
            .ok_or_else(|| format!("undeclared function: {}", func.name))?;

        let stack_analysis = StackStructAnalysis::analyze(func, mir);
        let ptr_offset_locals = collect_ptr_offset_locals(func);

        // Entry block: allocas for each MIR local.
        let entry = self.ctx.append_basic_block(fn_val, "entry");
        self.builder.position_at_end(entry);

        let mut allocas: Vec<PointerValue<'ctx>> = Vec::with_capacity(func.locals.len());
        for local in &func.locals {
            let ty = ty_to_llvm_basic(self.ctx, &local.ty);
            let slot = self
                .builder
                .build_alloca(ty, &format!("local_{}", local.id))
                .map_err(|e| format!("alloca: {}", e))?;
            allocas.push(slot);
        }

        // Store params into their allocas (converting promoted `ptr` params back to `i64`).
        for (i, param) in fn_val.get_params().iter().enumerate() {
            if i < allocas.len() {
                let stored = match *param {
                    BasicValueEnum::PointerValue(pv) => self
                        .builder
                        .build_ptr_to_int(pv, self.ctx.i64_type(), &format!("param_i64_{i}"))
                        .map_err(|e| format!("param ptrtoint: {}", e))?
                        .as_basic_value_enum(),
                    other => other,
                };
                self.builder
                    .build_store(allocas[i], stored)
                    .map_err(|e| format!("store param: {}", e))?;
            }
        }

        // Initialize non-param locals to zero so that reads before explicit
        // stores observe a deterministic value (matches the Cranelift path).
        for (i, local) in func.locals.iter().enumerate() {
            if i >= func.sig.params.len() {
                let zero = zero_value(self.ctx, &local.ty);
                self.builder
                    .build_store(allocas[i], zero)
                    .map_err(|e| format!("store zero: {}", e))?;
            }
        }

        // Allocate and zero-initialize stack-inline value-struct slots ONCE in entry block
        // before jumping to b0 (never inside loops!) so LLVM 18 SROA promotes unescaped slots.
        let mut slot_ptrs: HashMap<u32, PointerValue<'ctx>> = HashMap::new();
        for desc in &stack_analysis.slots {
            let arr_ty = self.ctx.i64_type().array_type(desc.num_words());
            let slot_ptr = self
                .builder
                .build_alloca(arr_ty, &format!("struct_slot_{}", desc.slot_id))
                .map_err(|e| format!("struct slot alloca: {}", e))?;
            if let Some(inst) = slot_ptr.as_instruction() {
                let _ = inst.set_alignment(8);
            }
            let byte_len = self
                .ctx
                .i64_type()
                .const_int(u64::from(desc.aligned_bytes()), false);
            self.builder
                .build_memset(slot_ptr, 8, self.ctx.i8_type().const_zero(), byte_len)
                .map_err(|e| format!("struct slot zeroinit: {}", e))?;
            slot_ptrs.insert(desc.slot_id, slot_ptr);
        }

        // Record compile-time SSCC witness elision stats at `__talqor_main` entry strictly
        // after AOT `main()` / JIT harness has called `talqor_runtime_counters_enable(1)`.
        if func.name == "__talqor_main"
            && !self.codegen_cfg.inline_arc_fast_paths
            && self.sscc_compile_stats.total() > 0
        {
            let i64t = self.ctx.i64_type();
            let s = self.sscc_compile_stats;
            let clamp = |v: u64| {
                basic_to_meta(
                    i64t.const_int(v.min(i64::MAX as u64), true)
                        .as_basic_value_enum(),
                )
            };
            self.call_rt(
                "talqor_rt_record_sscc_compile_stats",
                &[
                    clamp(s.emitted),
                    clamp(s.eliminated_diffscc),
                    clamp(s.eliminated_fresh),
                    clamp(s.eliminated_unique),
                    clamp(s.eliminated_leaf),
                ],
                true,
            );
        }

        // Create a LLVM basic block for every MIR block.
        let mut mir_bbs: Vec<BasicBlock<'ctx>> = Vec::with_capacity(func.blocks.len());
        for i in 0..func.blocks.len() {
            mir_bbs.push(self.ctx.append_basic_block(fn_val, &format!("b{}", i)));
        }

        // Entry jumps into the first MIR block.
        if !mir_bbs.is_empty() {
            self.builder
                .build_unconditional_branch(mir_bbs[0])
                .map_err(|e| format!("entry br: {}", e))?;
        }

        for (idx, mir_block) in func.blocks.iter().enumerate() {
            self.builder.position_at_end(mir_bbs[idx]);

            let mut stmt_idx = 0;
            while stmt_idx < mir_block.stmts.len() {
                if let Some((dst, value)) = self.try_emit_decorated_int_append(
                    &mir_block.stmts[stmt_idx..],
                    &allocas,
                    &func.locals,
                ) {
                    self.builder
                        .build_store(allocas[dst as usize], value)
                        .map_err(|e| format!("store decorated int append: {e}"))?;
                    stmt_idx += 3;
                    continue;
                }
                match &mir_block.stmts[stmt_idx] {
                    MirStmt::Assign(dst, rvalue) => {
                        let val = self.emit_rvalue(
                            rvalue,
                            &allocas,
                            &stack_analysis,
                            &slot_ptrs,
                            &ptr_offset_locals,
                            &func.locals,
                            mir,
                        );
                        // Coerce if the rvalue came back with a type that
                        // differs from the slot (can happen for int<->float
                        // reinterpretations used as a poor-man's cast).
                        let slot_ty = ty_to_llvm_basic(self.ctx, &func.locals[*dst as usize].ty);
                        let coerced = coerce_basic(self.builder, val, slot_ty);
                        self.builder
                            .build_store(allocas[*dst as usize], coerced)
                            .map_err(|e| format!("store assign: {}", e))?;
                    }
                }
                stmt_idx += 1;
            }

            if let Some(term) = &mir_block.terminator {
                match term {
                    MirTerminator::Return(op) => {
                        let val = self.load_operand(op, &allocas, &func.locals);
                        if func.name != "__talqor_main" {
                            let ret_local = if let MirOperand::Local(id) = op {
                                Some(*id)
                            } else {
                                None
                            };
                            self.emit_arc_cleanup(
                                &allocas,
                                &func.locals,
                                func.sig.params.len(),
                                ret_local,
                                &func.moved_locals,
                                mir,
                                &stack_analysis,
                                &slot_ptrs,
                            );
                        }
                        if func.sig.return_ty == TyKind::Void {
                            self.builder
                                .build_return(None)
                                .map_err(|e| format!("ret void: {}", e))?;
                        } else if fn_val
                            .get_type()
                            .get_return_type()
                            .is_some_and(|t| t.is_pointer_type())
                        {
                            let val_i64 =
                                coerce_basic(self.builder, val, self.ctx.i64_type().into())
                                    .into_int_value();
                            let ret_ptr = self.ptr_from_i64(val_i64, "ret_ptr");
                            self.builder
                                .build_return(Some(&ret_ptr))
                                .map_err(|e| format!("ret ptr: {}", e))?;
                        } else {
                            let ret_ty = ty_to_llvm_basic(self.ctx, &func.sig.return_ty);
                            let coerced = coerce_basic(self.builder, val, ret_ty);
                            self.builder
                                .build_return(Some(&coerced))
                                .map_err(|e| format!("ret: {}", e))?;
                        }
                    }
                    MirTerminator::ReturnVoid => {
                        if func.name != "__talqor_main" {
                            self.emit_arc_cleanup(
                                &allocas,
                                &func.locals,
                                func.sig.params.len(),
                                None,
                                &func.moved_locals,
                                mir,
                                &stack_analysis,
                                &slot_ptrs,
                            );
                        }
                        self.builder
                            .build_return(None)
                            .map_err(|e| format!("ret void: {}", e))?;
                    }
                    MirTerminator::Goto(target) => {
                        self.builder
                            .build_unconditional_branch(mir_bbs[*target as usize])
                            .map_err(|e| format!("goto: {}", e))?;
                    }
                    MirTerminator::Branch {
                        cond,
                        then_block,
                        else_block,
                    } => {
                        let cond_val = self.load_operand(cond, &allocas, &func.locals);
                        // MIR conditions are i64 (nonzero => true).
                        let cond_i64 = cond_val.into_int_value();
                        let zero = self.ctx.i64_type().const_int(0, false);
                        let cond_i1 = self
                            .builder
                            .build_int_compare(IntPredicate::NE, cond_i64, zero, "tobool")
                            .map_err(|e| format!("tobool: {}", e))?;
                        self.builder
                            .build_conditional_branch(
                                cond_i1,
                                mir_bbs[*then_block as usize],
                                mir_bbs[*else_block as usize],
                            )
                            .map_err(|e| format!("cbr: {}", e))?;
                    }
                }
            }
        }

        Ok(())
    }

    // --- Rvalue / operand lowering ---

    fn load_operand(
        &self,
        op: &MirOperand,
        allocas: &[PointerValue<'ctx>],
        locals: &[MirLocal],
    ) -> BasicValueEnum<'ctx> {
        match op {
            MirOperand::ConstInt(v) => self
                .ctx
                .i64_type()
                .const_int(*v as u64, true)
                .as_basic_value_enum(),
            MirOperand::ConstFloat(v) => self.ctx.f64_type().const_float(*v).as_basic_value_enum(),
            MirOperand::ConstBool(v) => self
                .ctx
                .i64_type()
                .const_int(if *v { 1 } else { 0 }, false)
                .as_basic_value_enum(),
            MirOperand::Local(id) => {
                let local = &locals[*id as usize];
                let ty = ty_to_llvm_basic(self.ctx, &local.ty);
                self.builder
                    .build_load(ty, allocas[*id as usize], &format!("l{}", id))
                    .expect("load local")
            }
        }
    }

    fn load_operand_as(
        &self,
        op: &MirOperand,
        allocas: &[PointerValue<'ctx>],
        locals: &[MirLocal],
        expected: BasicTypeEnum<'ctx>,
    ) -> BasicValueEnum<'ctx> {
        let val = self.load_operand(op, allocas, locals);
        coerce_basic(self.builder, val, expected)
    }

    #[allow(clippy::too_many_arguments)]
    fn try_emit_runtime_intrinsic_fast_path(
        &mut self,
        func: &str,
        args: &[MirOperand],
        arg_types: &[TyKind],
        ret_ty: &TyKind,
        allocas: &[PointerValue<'ctx>],
        stack_analysis: &StackStructAnalysis,
        slot_ptrs: &HashMap<u32, PointerValue<'ctx>>,
        ptr_offset_locals: &HashSet<LocalId>,
        locals: &[MirLocal],
        mir: &MirModule,
    ) -> Option<BasicValueEnum<'ctx>> {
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
                let ptr = self
                    .load_operand_as(args.first()?, allocas, locals, self.ctx.i64_type().into())
                    .into_int_value();
                Some(
                    self.emit_nullable_i64_header_load(
                        ptr,
                        TALQOR_CONTAINER_LEN_OFFSET as u64,
                        "rtfast_len",
                    )
                    .as_basic_value_enum(),
                )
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
                let ptr = self
                    .load_operand_as(args.first()?, allocas, locals, self.ctx.i64_type().into())
                    .into_int_value();
                let idx = self
                    .load_operand_as(args.get(1)?, allocas, locals, self.ctx.i64_type().into())
                    .into_int_value();
                Some(
                    self.emit_guarded_list_i64_load(ptr, idx)
                        .as_basic_value_enum(),
                )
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
                let ptr = self
                    .load_operand_as(args.first()?, allocas, locals, self.ctx.i64_type().into())
                    .into_int_value();
                let loaded = self.load_operand_as(
                    args.get(1)?,
                    allocas,
                    locals,
                    ty_to_llvm_basic(self.ctx, &element.ty()),
                );
                let value = match element {
                    TypedBufferElement::I64 => loaded.into_int_value(),
                    TypedBufferElement::Bool => {
                        let raw = loaded.into_int_value();
                        let truthy = self
                            .builder
                            .build_int_compare(
                                IntPredicate::NE,
                                raw,
                                self.ctx.i64_type().const_zero(),
                                "typed_bool_canonical",
                            )
                            .expect("bool canonical compare");
                        self.builder
                            .build_int_z_extend(truthy, self.ctx.i64_type(), "typed_bool_i64")
                            .expect("bool canonical extend")
                    }
                    TypedBufferElement::F64 => self
                        .builder
                        .build_bit_cast(loaded, self.ctx.i64_type(), "typed_f64_bits")
                        .expect("f64 bits")
                        .into_int_value(),
                };
                self.emit_buffer_i64_push_unchecked(ptr, value);
                Some(self.ctx.i64_type().const_zero().as_basic_value_enum())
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
                let ptr = self
                    .load_operand_as(args.first()?, allocas, locals, self.ctx.i64_type().into())
                    .into_int_value();
                let idx = self
                    .load_operand_as(args.get(1)?, allocas, locals, self.ctx.i64_type().into())
                    .into_int_value();
                let raw = self.emit_buffer_i64_load_unchecked(ptr, idx);
                Some(match element {
                    TypedBufferElement::I64 => raw.as_basic_value_enum(),
                    TypedBufferElement::Bool => {
                        let truthy = self
                            .builder
                            .build_int_compare(
                                IntPredicate::NE,
                                raw,
                                self.ctx.i64_type().const_zero(),
                                "typed_bool_load",
                            )
                            .expect("bool load canonical");
                        self.builder
                            .build_int_z_extend(truthy, self.ctx.i64_type(), "typed_bool_load_i64")
                            .expect("bool load extend")
                            .as_basic_value_enum()
                    }
                    TypedBufferElement::F64 => self
                        .builder
                        .build_bit_cast(raw, self.ctx.f64_type(), "typed_f64_value")
                        .expect("f64 value")
                        .as_basic_value_enum(),
                })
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
                let ptr = self
                    .load_operand_as(args.first()?, allocas, locals, self.ctx.i64_type().into())
                    .into_int_value();
                self.store_i64_at_offset(
                    ptr,
                    TALQOR_CONTAINER_LEN_OFFSET as u64,
                    self.ctx.i64_type().const_zero(),
                    self.tbaa.list_hdr,
                );
                Some(ptr.as_basic_value_enum())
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
                let ptr = self
                    .load_operand_as(args.first()?, allocas, locals, self.ctx.i64_type().into())
                    .into_int_value();
                let idx = self
                    .load_operand_as(args.get(1)?, allocas, locals, self.ctx.i64_type().into())
                    .into_int_value();
                Some(
                    self.emit_guarded_vector_load(ptr, idx)
                        .as_basic_value_enum(),
                )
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
                let ptr = self
                    .load_operand_as(args.first()?, allocas, locals, self.ctx.i64_type().into())
                    .into_int_value();
                let idx = self
                    .load_operand_as(args.get(1)?, allocas, locals, self.ctx.i64_type().into())
                    .into_int_value();
                Some(
                    self.emit_unchecked_vector_load(ptr, idx)
                        .as_basic_value_enum(),
                )
            }
            BackendRuntimeFastPath::Identity => {
                if !runtime_signature_is(
                    args,
                    arg_types,
                    ret_ty,
                    &[TyKind::String],
                    &TyKind::String,
                ) {
                    return None;
                }
                Some(self.load_operand_as(
                    args.first()?,
                    allocas,
                    locals,
                    self.ctx.i64_type().into(),
                ))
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
                if let Some(&global) = self.type_meta.get(type_id) {
                    let meta_addr = self.type_meta_addr(global);
                    Some(self.call_rt(
                        "talqor_obj_alloc_meta",
                        &[basic_to_meta(meta_addr.as_basic_value_enum())],
                        false,
                    ))
                } else {
                    let tid_val = self.ctx.i64_type().const_int(*type_id as u64, true);
                    let slots_val =
                        self.load_operand_as(num_slots, allocas, locals, self.ctx.i64_type().into());
                    Some(self.call_rt(
                        "talqor_obj_new",
                        &[
                            basic_to_meta(tid_val.as_basic_value_enum()),
                            basic_to_meta(slots_val),
                        ],
                        false,
                    ))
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
                let sid = *slot_id as u32;
                let &slot_ptr = slot_ptrs.get(&sid)?;
                if stack_analysis.escaped_i64_slots.contains(&sid) {
                    Some(
                        self.builder
                            .build_ptr_to_int(slot_ptr, self.ctx.i64_type(), "struct_slot_addr")
                            .expect("struct slot ptr_to_int")
                            .as_basic_value_enum(),
                    )
                } else {
                    Some(self.ctx.i64_type().const_zero().as_basic_value_enum())
                }
            }
            BackendRuntimeFastPath::MemLoadI64 => {
                if !is_inline_direct_slot_base_access(func, args, arg_types, ret_ty) {
                    return None;
                }
                let [base_op, MirOperand::ConstInt(offset), MirOperand::ConstInt(check_null)] =
                    args
                else {
                    return None;
                };
                let field_tbaa = self.obj_field_tbaa_for(
                    base_op,
                    *offset,
                    locals,
                    mir,
                    stack_analysis,
                    ptr_offset_locals,
                );
                let base_deref =
                    heap_base_deref_bytes(base_op, locals, mir, stack_analysis, ptr_offset_locals);
                Some(self.emit_llvm_mem_load(
                    self.ctx.i64_type().into(),
                    false,
                    base_op,
                    *offset,
                    *check_null,
                    field_tbaa,
                    base_deref,
                    allocas,
                    stack_analysis,
                    slot_ptrs,
                    locals,
                ))
            }
            BackendRuntimeFastPath::MemLoadF64 => {
                if !is_inline_direct_slot_base_access(func, args, arg_types, ret_ty) {
                    return None;
                }
                let [base_op, MirOperand::ConstInt(offset), MirOperand::ConstInt(check_null)] =
                    args
                else {
                    return None;
                };
                let field_tbaa = self.obj_field_tbaa_for(
                    base_op,
                    *offset,
                    locals,
                    mir,
                    stack_analysis,
                    ptr_offset_locals,
                );
                let base_deref =
                    heap_base_deref_bytes(base_op, locals, mir, stack_analysis, ptr_offset_locals);
                Some(self.emit_llvm_mem_load(
                    self.ctx.f64_type().into(),
                    true,
                    base_op,
                    *offset,
                    *check_null,
                    field_tbaa,
                    base_deref,
                    allocas,
                    stack_analysis,
                    slot_ptrs,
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
                let val = self.load_operand_as(val_op, allocas, locals, self.ctx.i64_type().into());
                let field_tbaa = self.obj_field_tbaa_for(
                    base_op,
                    *offset,
                    locals,
                    mir,
                    stack_analysis,
                    ptr_offset_locals,
                );
                let base_deref =
                    heap_base_deref_bytes(base_op, locals, mir, stack_analysis, ptr_offset_locals);
                Some(self.emit_llvm_mem_store(
                    val,
                    base_op,
                    *offset,
                    *check_null,
                    field_tbaa,
                    base_deref,
                    allocas,
                    stack_analysis,
                    slot_ptrs,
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
                let val = self.load_operand_as(val_op, allocas, locals, self.ctx.f64_type().into());
                let field_tbaa = self.obj_field_tbaa_for(
                    base_op,
                    *offset,
                    locals,
                    mir,
                    stack_analysis,
                    ptr_offset_locals,
                );
                let base_deref =
                    heap_base_deref_bytes(base_op, locals, mir, stack_analysis, ptr_offset_locals);
                Some(self.emit_llvm_mem_store(
                    val,
                    base_op,
                    *offset,
                    *check_null,
                    field_tbaa,
                    base_deref,
                    allocas,
                    stack_analysis,
                    slot_ptrs,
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
                let i64t = self.ctx.i64_type();
                let align = Self::slot_align(*offset);
                let field_tbaa = self.obj_field_tbaa_for(
                    base_op,
                    *offset,
                    locals,
                    mir,
                    stack_analysis,
                    ptr_offset_locals,
                );
                let base_deref =
                    heap_base_deref_bytes(base_op, locals, mir, stack_analysis, ptr_offset_locals);
                if let MirOperand::Local(base_id) = base_op {
                    if let Some(slot_id) = stack_analysis.direct_slot_of(*base_id) {
                        if let Some(&slot_ptr) = slot_ptrs.get(&slot_id) {
                            let field_ptr = self.gep_i8(slot_ptr, *offset, "struct_ptr_field");
                            let val = self
                                .build_tbaa_load(
                                    i64t.into(),
                                    field_ptr,
                                    self.tbaa.obj_field,
                                    align,
                                    "struct_ptr_val",
                                )
                                .into_int_value();
                            self.emit_retain_if_nonnull(*tag, val);
                            return Some(val.as_basic_value_enum());
                        }
                    }
                }
                let base_val = self
                    .load_operand_as(base_op, allocas, locals, i64t.into())
                    .into_int_value();
                match *check_null {
                    0 => {
                        let base_ptr = self.ptr_from_i64(base_val, "obj_base_ptr");
                        if let Some(deref_bytes) = base_deref {
                            self.emit_llvm_assume_deref_align(base_ptr, deref_bytes);
                        }
                        let field_ptr = self.gep_i8(base_ptr, *offset, "obj_field_ptr");
                        let val = self
                            .build_tbaa_load(
                                i64t.into(),
                                field_ptr,
                                field_tbaa,
                                align,
                                "obj_ptr_val",
                            )
                            .into_int_value();
                        self.emit_retain_if_nonnull(*tag, val);
                        Some(val.as_basic_value_enum())
                    }
                    1 => {
                        self.emit_llvm_nonnull_trap_guard(base_val);
                        let base_ptr = self.ptr_from_i64(base_val, "obj_base_ptr");
                        if let Some(deref_bytes) = base_deref {
                            self.emit_llvm_assume_deref_align(base_ptr, deref_bytes);
                        }
                        let field_ptr = self.gep_i8(base_ptr, *offset, "obj_field_ptr");
                        let val = self
                            .build_tbaa_load(
                                i64t.into(),
                                field_ptr,
                                field_tbaa,
                                align,
                                "obj_ptr_val",
                            )
                            .into_int_value();
                        self.emit_retain_if_nonnull(*tag, val);
                        Some(val.as_basic_value_enum())
                    }
                    _ => {
                        let function = self.current_function();
                        let zero = i64t.const_zero();
                        let is_null = self
                            .builder
                            .build_int_compare(IntPredicate::EQ, base_val, zero, "obj_is_null")
                            .expect("obj null cmp");
                        let null_bb = self.ctx.append_basic_block(function, "obj_null_err");
                        let load_bb = self.ctx.append_basic_block(function, "obj_nonnull");
                        let done_bb = self.ctx.append_basic_block(function, "obj_done");
                        self.builder
                            .build_conditional_branch(is_null, null_bb, load_bb)
                            .expect("obj null br");

                        self.builder.position_at_end(null_bb);
                        self.call_rt("talqor_null_obj_error", &[], true);
                        self.builder
                            .build_unconditional_branch(done_bb)
                            .expect("obj null done");
                        let null_end = self.builder.get_insert_block().expect("obj null end");

                        self.builder.position_at_end(load_bb);
                        let base_ptr = self.ptr_from_i64(base_val, "obj_base_ptr");
                        if let Some(deref_bytes) = base_deref {
                            self.emit_llvm_assume_deref_align(base_ptr, deref_bytes);
                        }
                        let field_ptr = self.gep_i8(base_ptr, *offset, "obj_field_ptr");
                        let val = self
                            .build_tbaa_load(
                                i64t.into(),
                                field_ptr,
                                field_tbaa,
                                align,
                                "obj_ptr_val",
                            )
                            .into_int_value();
                        self.emit_retain_if_nonnull(*tag, val);
                        self.builder
                            .build_unconditional_branch(done_bb)
                            .expect("obj load done");
                        let load_end = self.builder.get_insert_block().expect("obj load end");

                        self.builder.position_at_end(done_bb);
                        let phi = self
                            .builder
                            .build_phi(i64t, "obj_ptr_res")
                            .expect("obj ptr phi");
                        phi.add_incoming(&[(&zero, null_end), (&val, load_end)]);
                        Some(phi.as_basic_value())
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
                let i64t = self.ctx.i64_type();
                let align = Self::slot_align(*offset);
                let is_const_zero = matches!(new_val_op, MirOperand::ConstInt(0));
                let retain_bit = (*store_flags & runtime::ARC_STORE_FLAG_RETAIN_NEW) != 0;
                let should_retain_new = retain_bit && !is_const_zero;
                let should_release_old =
                    (*store_flags & runtime::ARC_STORE_FLAG_SKIP_RELEASE_OLD) == 0;
                let needs_null_drop = !retain_bit && !is_const_zero;
                let field_tbaa = self.obj_field_tbaa_for(
                    base_op,
                    *offset,
                    locals,
                    mir,
                    stack_analysis,
                    ptr_offset_locals,
                );
                let base_deref =
                    heap_base_deref_bytes(base_op, locals, mir, stack_analysis, ptr_offset_locals);
                if let MirOperand::Local(base_id) = base_op {
                    if let Some(slot_id) = stack_analysis.direct_slot_of(*base_id) {
                        if let Some(&slot_ptr) = slot_ptrs.get(&slot_id) {
                            let new_val = self
                                .load_operand_as(new_val_op, allocas, locals, i64t.into())
                                .into_int_value();
                            if should_retain_new {
                                self.emit_retain_if_nonnull(*tag, new_val);
                            }
                            let field_ptr = self.gep_i8(slot_ptr, *offset, "struct_ptr_field");
                            let old_val = should_release_old.then(|| {
                                self.build_tbaa_load(
                                    i64t.into(),
                                    field_ptr,
                                    self.tbaa.obj_field,
                                    align,
                                    "struct_old_ptr",
                                )
                                .into_int_value()
                            });
                            self.build_tbaa_store(field_ptr, new_val, self.tbaa.obj_field, align);
                            if let Some(old_val) = old_val {
                                self.emit_release_if_nonnull(*tag, old_val);
                            }
                            return Some(i64t.const_zero().as_basic_value_enum());
                        }
                    }
                }
                let base_val = self
                    .load_operand_as(base_op, allocas, locals, i64t.into())
                    .into_int_value();
                let new_val = self
                    .load_operand_as(new_val_op, allocas, locals, i64t.into())
                    .into_int_value();
                match *check_null {
                    0 => {
                        if should_retain_new {
                            self.emit_retain_if_nonnull(*tag, new_val);
                        }
                        let base_ptr = self.ptr_from_i64(base_val, "obj_base_ptr");
                        if let Some(deref_bytes) = base_deref {
                            self.emit_llvm_assume_deref_align(base_ptr, deref_bytes);
                        }
                        let field_ptr = self.gep_i8(base_ptr, *offset, "obj_field_ptr");
                        let old_val = should_release_old.then(|| {
                            self.build_tbaa_load(
                                i64t.into(),
                                field_ptr,
                                field_tbaa,
                                align,
                                "obj_old_ptr",
                            )
                            .into_int_value()
                        });
                        self.build_tbaa_store(field_ptr, new_val, field_tbaa, align);
                        if let Some(old_val) = old_val {
                            self.emit_release_if_nonnull(*tag, old_val);
                        }
                        Some(i64t.const_zero().as_basic_value_enum())
                    }
                    1 => {
                        self.emit_llvm_nonnull_trap_guard(base_val);
                        if should_retain_new {
                            self.emit_retain_if_nonnull(*tag, new_val);
                        }
                        let base_ptr = self.ptr_from_i64(base_val, "obj_base_ptr");
                        if let Some(deref_bytes) = base_deref {
                            self.emit_llvm_assume_deref_align(base_ptr, deref_bytes);
                        }
                        let field_ptr = self.gep_i8(base_ptr, *offset, "obj_field_ptr");
                        let old_val = should_release_old.then(|| {
                            self.build_tbaa_load(
                                i64t.into(),
                                field_ptr,
                                field_tbaa,
                                align,
                                "obj_old_ptr",
                            )
                            .into_int_value()
                        });
                        self.build_tbaa_store(field_ptr, new_val, field_tbaa, align);
                        if let Some(old_val) = old_val {
                            self.emit_release_if_nonnull(*tag, old_val);
                        }
                        Some(i64t.const_zero().as_basic_value_enum())
                    }
                    _ => {
                        let function = self.current_function();
                        let zero = i64t.const_zero();
                        let is_null = self
                            .builder
                            .build_int_compare(IntPredicate::EQ, base_val, zero, "obj_is_null")
                            .expect("obj null cmp");
                        let null_bb = self.ctx.append_basic_block(function, "obj_null_err");
                        let store_bb = self.ctx.append_basic_block(function, "obj_nonnull");
                        let done_bb = self.ctx.append_basic_block(function, "obj_done");
                        self.builder
                            .build_conditional_branch(is_null, null_bb, store_bb)
                            .expect("obj null br");

                        self.builder.position_at_end(null_bb);
                        if needs_null_drop {
                            self.emit_release_if_nonnull(*tag, new_val);
                        }
                        self.call_rt("talqor_null_obj_error", &[], true);
                        self.builder
                            .build_unconditional_branch(done_bb)
                            .expect("obj null done");

                        self.builder.position_at_end(store_bb);
                        if should_retain_new {
                            self.emit_retain_if_nonnull(*tag, new_val);
                        }
                        let base_ptr = self.ptr_from_i64(base_val, "obj_base_ptr");
                        if let Some(deref_bytes) = base_deref {
                            self.emit_llvm_assume_deref_align(base_ptr, deref_bytes);
                        }
                        let field_ptr = self.gep_i8(base_ptr, *offset, "obj_field_ptr");
                        let old_val = should_release_old.then(|| {
                            self.build_tbaa_load(
                                i64t.into(),
                                field_ptr,
                                field_tbaa,
                                align,
                                "obj_old_ptr",
                            )
                            .into_int_value()
                        });
                        self.build_tbaa_store(field_ptr, new_val, field_tbaa, align);
                        if let Some(old_val) = old_val {
                            self.emit_release_if_nonnull(*tag, old_val);
                        }
                        self.builder
                            .build_unconditional_branch(done_bb)
                            .expect("obj store done");

                        self.builder.position_at_end(done_bb);
                        Some(zero.as_basic_value_enum())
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
                let &global = self.type_meta.get(type_id)?;
                let src_ptr_i64 =
                    self.load_operand_as(src_ptr_op, allocas, locals, self.ctx.i64_type().into());
                let meta_addr = self.type_meta_addr(global);
                Some(self.call_rt(
                    "talqor_struct_box_meta",
                    &[
                        basic_to_meta(src_ptr_i64),
                        basic_to_meta(meta_addr.as_basic_value_enum()),
                    ],
                    false,
                ))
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
                let &global = self.type_meta.get(type_id)?;
                let dst_ptr_i64 =
                    self.load_operand_as(dst_ptr_op, allocas, locals, self.ctx.i64_type().into());
                let box_ptr_i64 =
                    self.load_operand_as(box_ptr_op, allocas, locals, self.ctx.i64_type().into());
                let meta_addr = self.type_meta_addr(global);
                Some(self.call_rt(
                    "talqor_struct_unbox_meta",
                    &[
                        basic_to_meta(dst_ptr_i64),
                        basic_to_meta(box_ptr_i64),
                        basic_to_meta(meta_addr.as_basic_value_enum()),
                    ],
                    true,
                ))
            }
            BackendRuntimeFastPath::PtrOffset => {
                if args.len() != 2
                    || arg_types != [TyKind::Int64, TyKind::Int64]
                    || *ret_ty != TyKind::Int64
                {
                    return None;
                }
                let i64t = self.ctx.i64_type();
                let base = self
                    .load_operand_as(&args[0], allocas, locals, i64t.into())
                    .into_int_value();
                let off = self
                    .load_operand_as(&args[1], allocas, locals, i64t.into())
                    .into_int_value();
                Some(
                    self.builder
                        .build_int_add(base, off, "ptr_offset")
                        .expect("ptr_offset")
                        .as_basic_value_enum(),
                )
            }
            fast_path @ (BackendRuntimeFastPath::TypedListLoadI64
            | BackendRuntimeFastPath::TypedListLoadF64) => {
                if !is_inline_typed_list_access(fast_path, args, arg_types, ret_ty) {
                    return None;
                }
                let [list_op, idx_op, MirOperand::ConstInt(check_mode)] = args else {
                    return None;
                };
                let i64t = self.ctx.i64_type();
                let is_f64 = fast_path == BackendRuntimeFastPath::TypedListLoadF64;
                let elem_ty: BasicTypeEnum<'ctx> = if is_f64 {
                    self.ctx.f64_type().into()
                } else {
                    i64t.into()
                };
                let list_val = self
                    .load_operand_as(list_op, allocas, locals, i64t.into())
                    .into_int_value();
                let idx_val = self
                    .load_operand_as(idx_op, allocas, locals, i64t.into())
                    .into_int_value();
                Some(self.emit_llvm_typed_list_load(
                    elem_ty,
                    is_f64,
                    None,
                    list_val,
                    idx_val,
                    *check_mode,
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
                let i64t = self.ctx.i64_type();
                let list_val = self
                    .load_operand_as(list_op, allocas, locals, i64t.into())
                    .into_int_value();
                let idx_val = self
                    .load_operand_as(idx_op, allocas, locals, i64t.into())
                    .into_int_value();
                Some(self.emit_llvm_typed_list_load(
                    i64t.into(),
                    false,
                    Some(*tag),
                    list_val,
                    idx_val,
                    *check_mode,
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
                let i64t = self.ctx.i64_type();
                let is_f64 = fast_path == BackendRuntimeFastPath::TypedListStoreF64;
                let elem_ty: BasicTypeEnum<'ctx> = if is_f64 {
                    self.ctx.f64_type().into()
                } else {
                    i64t.into()
                };
                let list_val = self
                    .load_operand_as(list_op, allocas, locals, i64t.into())
                    .into_int_value();
                let idx_val = self
                    .load_operand_as(idx_op, allocas, locals, i64t.into())
                    .into_int_value();
                let val = self.load_operand_as(val_op, allocas, locals, elem_ty);
                Some(self.emit_llvm_typed_list_scalar_store(
                    list_val,
                    idx_val,
                    val,
                    is_f64,
                    *check_mode,
                ))
            }
            fast_path @ BackendRuntimeFastPath::TypedListStorePtr => {
                if !is_inline_typed_list_access(fast_path, args, arg_types, ret_ty) {
                    return None;
                }
                let [list_op, idx_op, MirOperand::ConstInt(tag), new_val_op, MirOperand::ConstInt(store_flags), MirOperand::ConstInt(check_mode)] =
                    args
                else {
                    return None;
                };
                let i64t = self.ctx.i64_type();
                let is_const_zero = matches!(new_val_op, MirOperand::ConstInt(0));
                let list_val = self
                    .load_operand_as(list_op, allocas, locals, i64t.into())
                    .into_int_value();
                let idx_val = self
                    .load_operand_as(idx_op, allocas, locals, i64t.into())
                    .into_int_value();
                let new_val = self
                    .load_operand_as(new_val_op, allocas, locals, i64t.into())
                    .into_int_value();
                Some(self.emit_llvm_typed_list_store_ptr(
                    list_val,
                    idx_val,
                    *tag,
                    new_val,
                    is_const_zero,
                    *store_flags,
                    *check_mode,
                ))
            }
            BackendRuntimeFastPath::ArcRetain => {
                if !self.codegen_cfg.inline_arc_fast_paths {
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
                let i64t = self.ctx.i64_type();
                if !matches!(ptr_op, MirOperand::ConstInt(0)) {
                    let val = self
                        .load_operand_as(ptr_op, allocas, locals, i64t.into())
                        .into_int_value();
                    self.emit_retain_if_nonnull(*tag, val);
                }
                Some(i64t.const_zero().as_basic_value_enum())
            }
            BackendRuntimeFastPath::ArcRelease => {
                if !self.codegen_cfg.inline_arc_fast_paths {
                    return None;
                }
                let [MirOperand::ConstInt(tag), ptr_op] = args else {
                    return None;
                };
                let eligible = *tag == runtime::TAG_OBJECT
                    || (*tag == runtime::TAG_LIST && self.codegen_cfg.inline_list_release);
                if !eligible
                    || arg_types.len() != 2
                    || !arg_types.iter().all(is_i64_word_ty)
                    || *ret_ty != TyKind::Void
                {
                    return None;
                }
                let i64t = self.ctx.i64_type();
                if !matches!(ptr_op, MirOperand::ConstInt(0)) {
                    let val = self
                        .load_operand_as(ptr_op, allocas, locals, i64t.into())
                        .into_int_value();
                    self.emit_release_if_nonnull(*tag, val);
                }
                Some(i64t.const_zero().as_basic_value_enum())
            }
            BackendRuntimeFastPath::MathSqrt => {
                if !runtime_signature_is(
                    args,
                    arg_types,
                    ret_ty,
                    &[TyKind::Float64],
                    &TyKind::Float64,
                ) {
                    return None;
                }
                let x = self
                    .load_operand_as(args.first()?, allocas, locals, self.ctx.f64_type().into())
                    .into_float_value();
                Some(self.emit_llvm_unary_f64_intrinsic("llvm.sqrt", x, "math_sqrt"))
            }
            BackendRuntimeFastPath::MathAbsF64 => {
                if !runtime_signature_is(
                    args,
                    arg_types,
                    ret_ty,
                    &[TyKind::Float64],
                    &TyKind::Float64,
                ) {
                    return None;
                }
                let x = self
                    .load_operand_as(args.first()?, allocas, locals, self.ctx.f64_type().into())
                    .into_float_value();
                Some(self.emit_llvm_unary_f64_intrinsic("llvm.fabs", x, "math_fabs"))
            }
            BackendRuntimeFastPath::MathFloor => {
                if !runtime_signature_is(
                    args,
                    arg_types,
                    ret_ty,
                    &[TyKind::Float64],
                    &TyKind::Float64,
                ) {
                    return None;
                }
                let x = self
                    .load_operand_as(args.first()?, allocas, locals, self.ctx.f64_type().into())
                    .into_float_value();
                Some(self.emit_llvm_unary_f64_intrinsic("llvm.floor", x, "math_floor"))
            }
            BackendRuntimeFastPath::MathCeil => {
                if !runtime_signature_is(
                    args,
                    arg_types,
                    ret_ty,
                    &[TyKind::Float64],
                    &TyKind::Float64,
                ) {
                    return None;
                }
                let x = self
                    .load_operand_as(args.first()?, allocas, locals, self.ctx.f64_type().into())
                    .into_float_value();
                Some(self.emit_llvm_unary_f64_intrinsic("llvm.ceil", x, "math_ceil"))
            }
            BackendRuntimeFastPath::MathAbsI64 => {
                if !runtime_signature_is(args, arg_types, ret_ty, &[TyKind::Int64], &TyKind::Int64)
                {
                    return None;
                }
                let i64t = self.ctx.i64_type();
                let zero = i64t.const_zero();
                let x = self
                    .load_operand_as(args.first()?, allocas, locals, i64t.into())
                    .into_int_value();
                let is_neg = self
                    .builder
                    .build_int_compare(IntPredicate::SLT, x, zero, "math_abs_is_neg")
                    .expect("math_abs_i64 slt");
                let neg_x = self
                    .builder
                    .build_int_sub(zero, x, "math_abs_neg")
                    .expect("math_abs_i64 neg");
                Some(
                    self.builder
                        .build_select(is_neg, neg_x, x, "math_abs_i64")
                        .expect("math_abs_i64 select"),
                )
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
                let i64t = self.ctx.i64_type();
                let a = self
                    .load_operand_as(args.first()?, allocas, locals, i64t.into())
                    .into_int_value();
                let b = self
                    .load_operand_as(args.get(1)?, allocas, locals, i64t.into())
                    .into_int_value();
                let is_lt = self
                    .builder
                    .build_int_compare(IntPredicate::SLT, a, b, "math_min_lt")
                    .expect("math_min_i64 slt");
                Some(
                    self.builder
                        .build_select(is_lt, a, b, "math_min_i64")
                        .expect("math_min_i64 select"),
                )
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
                let i64t = self.ctx.i64_type();
                let a = self
                    .load_operand_as(args.first()?, allocas, locals, i64t.into())
                    .into_int_value();
                let b = self
                    .load_operand_as(args.get(1)?, allocas, locals, i64t.into())
                    .into_int_value();
                let is_gt = self
                    .builder
                    .build_int_compare(IntPredicate::SGT, a, b, "math_max_gt")
                    .expect("math_max_i64 sgt");
                Some(
                    self.builder
                        .build_select(is_gt, a, b, "math_max_i64")
                        .expect("math_max_i64 select"),
                )
            }
        }
    }

    fn emit_llvm_unary_f64_intrinsic(
        &self,
        intrinsic_name: &str,
        x: inkwell::values::FloatValue<'ctx>,
        call_name: &str,
    ) -> BasicValueEnum<'ctx> {
        let f64t = self.ctx.f64_type();
        let intrinsic = Intrinsic::find(intrinsic_name)
            .unwrap_or_else(|| panic!("missing LLVM intrinsic: {}", intrinsic_name));
        let decl = intrinsic
            .get_declaration(self.module, &[f64t.into()])
            .unwrap_or_else(|| panic!("missing f64 declaration for {}", intrinsic_name));
        self.builder
            .build_call(decl, &[x.into()], call_name)
            .expect("call unary f64 llvm intrinsic")
            .try_as_basic_value()
            .left()
            .expect("unary f64 llvm intrinsic returns f64")
    }

    const fn slot_align(byte_offset: i64) -> u32 {
        if byte_offset.rem_euclid(8) == 0 {
            8
        } else {
            1
        }
    }

    fn build_tbaa_load(
        &self,
        ty: BasicTypeEnum<'ctx>,
        ptr: PointerValue<'ctx>,
        tbaa_tag: MetadataValue<'ctx>,
        align: u32,
        name: &str,
    ) -> BasicValueEnum<'ctx> {
        let val = self.builder.build_load(ty, ptr, name).expect("tbaa load");
        if let Some(inst) = val.as_instruction_value() {
            let _ = inst.set_alignment(align);
            inst.set_metadata(tbaa_tag, self.tbaa.kind_id)
                .expect("set load tbaa metadata");
        }
        val
    }

    fn build_tbaa_store<V: BasicValue<'ctx>>(
        &self,
        ptr: PointerValue<'ctx>,
        val: V,
        tbaa_tag: MetadataValue<'ctx>,
        align: u32,
    ) {
        let inst = self.builder.build_store(ptr, val).expect("tbaa store");
        let _ = inst.set_alignment(align);
        inst.set_metadata(tbaa_tag, self.tbaa.kind_id)
            .expect("set store tbaa metadata");
    }

    fn obj_field_tbaa_for(
        &mut self,
        base_op: &MirOperand,
        offset: i64,
        locals: &[MirLocal],
        mir: &MirModule,
        stack_analysis: &StackStructAnalysis,
        ptr_offset_locals: &HashSet<LocalId>,
    ) -> MetadataValue<'ctx> {
        if offset < runtime::TALQOR_OBJ_HEADER_BYTES as i64 {
            return self.tbaa.obj_field;
        }
        let MirOperand::Local(base_id) = base_op else {
            return self.tbaa.obj_field;
        };
        if stack_analysis.direct_slot_of(*base_id).is_some()
            || stack_analysis.stack_addr_locals.contains(base_id)
            || ptr_offset_locals.contains(base_id)
        {
            return self.tbaa.obj_field;
        }
        let Some(local) = locals.get(*base_id as usize) else {
            return self.tbaa.obj_field;
        };
        let TyKind::Class(class_name) = local.ty.non_null() else {
            return self.tbaa.obj_field;
        };
        let Some(layout) = mir.type_layouts.get(class_name) else {
            return self.tbaa.obj_field;
        };
        if layout.is_structure {
            return self.tbaa.obj_field;
        }
        for field in &layout.fields {
            if let MirFieldStorageKind::InlineStruct { byte_size, .. } = field.storage {
                let start = field.byte_offset;
                let end = start.saturating_add(byte_size as i64);
                if offset >= start && offset < end {
                    return self.tbaa.obj_field;
                }
            }
        }
        self.tbaa.obj_field_leaf(self.ctx, class_name, offset)
    }

    fn emit_llvm_assume_deref_align(&self, ptr: PointerValue<'ctx>, deref_bytes: u64) {
        if deref_bytes == 0 {
            return;
        }
        let i1t = self.ctx.bool_type();
        let i64t = self.ctx.i64_type();
        let assume_fn = self.module.get_function("llvm.assume").unwrap_or_else(|| {
            let ty = self.ctx.void_type().fn_type(&[i1t.into()], false);
            self.module.add_function("llvm.assume", ty, None)
        });
        let fn_ty = assume_fn.get_type();
        let mut call_args = [i1t.const_int(1, false).as_value_ref()];
        let mut deref_args = [
            ptr.as_value_ref(),
            i64t.const_int(deref_bytes, false).as_value_ref(),
        ];
        let mut align_args = [
            ptr.as_value_ref(),
            i64t.const_int(8, false).as_value_ref(),
        ];
        let deref_tag = b"dereferenceable";
        let align_tag = b"align";
        unsafe {
            let deref_bundle = llvm_sys::core::LLVMCreateOperandBundle(
                deref_tag.as_ptr() as *const c_char,
                deref_tag.len(),
                deref_args.as_mut_ptr(),
                deref_args.len() as c_uint,
            );
            let align_bundle = llvm_sys::core::LLVMCreateOperandBundle(
                align_tag.as_ptr() as *const c_char,
                align_tag.len(),
                align_args.as_mut_ptr(),
                align_args.len() as c_uint,
            );
            let mut bundles = [deref_bundle, align_bundle];
            llvm_sys::core::LLVMBuildCallWithOperandBundles(
                self.builder.as_mut_ptr(),
                fn_ty.as_type_ref(),
                assume_fn.as_value_ref(),
                call_args.as_mut_ptr(),
                call_args.len() as c_uint,
                bundles.as_mut_ptr(),
                bundles.len() as c_uint,
                b"\0".as_ptr() as *const c_char,
            );
            llvm_sys::core::LLVMDisposeOperandBundle(deref_bundle);
            llvm_sys::core::LLVMDisposeOperandBundle(align_bundle);
        }
    }

    fn emit_llvm_typed_list_elem_ptr(
        &self,
        list_val: IntValue<'ctx>,
        norm_idx: IntValue<'ctx>,
        assume_nonnull_hdr: bool,
    ) -> PointerValue<'ctx> {
        let i64t = self.ctx.i64_type();
        let list_ptr = self.ptr_from_i64(list_val, "tlist_ptr");
        if assume_nonnull_hdr {
            self.emit_llvm_assume_deref_align(list_ptr, TALQOR_LIST_DEREF_BYTES);
        }
        let data_slot_ptr = self.gep_i8(
            list_ptr,
            i64::from(TALQOR_LIST_DATA_PTR_OFFSET),
            "tlist_data_slot",
        );
        let data_i64 = self
            .build_tbaa_load(
                i64t.into(),
                data_slot_ptr,
                self.tbaa.list_hdr,
                8,
                "tlist_data_i64",
            )
            .into_int_value();
        let data_ptr = self.ptr_from_i64(data_i64, "tlist_data_ptr");
        let byte_off = self
            .builder
            .build_left_shift(norm_idx, i64t.const_int(3, false), "tlist_byte_off")
            .expect("tlist byte offset shl");
        unsafe {
            self.builder
                .build_in_bounds_gep(self.ctx.i8_type(), data_ptr, &[byte_off], "tlist_elem_ptr")
                .expect("tlist elem inbounds i8 gep")
        }
    }

    fn emit_llvm_typed_list_bounds_check(
        &self,
        list_val: IntValue<'ctx>,
        idx_val: IntValue<'ctx>,
    ) -> (IntValue<'ctx>, IntValue<'ctx>) {
        let i64t = self.ctx.i64_type();
        let zero = i64t.const_zero();
        let list_ptr = self.ptr_from_i64(list_val, "tlist_hdr_ptr");
        self.emit_llvm_assume_deref_align(list_ptr, TALQOR_LIST_DEREF_BYTES);
        let len_ptr = self.gep_i8(
            list_ptr,
            i64::from(TALQOR_CONTAINER_LEN_OFFSET),
            "tlist_len_ptr",
        );
        let len = self
            .build_tbaa_load(i64t.into(), len_ptr, self.tbaa.list_hdr, 8, "tlist_len")
            .into_int_value();
        let is_neg = self
            .builder
            .build_int_compare(IntPredicate::SLT, idx_val, zero, "tlist_idx_neg")
            .expect("tlist idx neg");
        let idx_plus_len = self
            .builder
            .build_int_add(idx_val, len, "tlist_idx_add_len")
            .expect("tlist idx + len");
        let norm = self
            .builder
            .build_select(is_neg, idx_plus_len, idx_val, "tlist_idx_norm")
            .expect("tlist idx select")
            .into_int_value();
        let ok = self
            .builder
            .build_int_compare(IntPredicate::ULT, norm, len, "tlist_in_bounds")
            .expect("tlist ult len");
        (norm, ok)
    }

    fn emit_llvm_typed_list_load(
        &self,
        elem_ty: BasicTypeEnum<'ctx>,
        is_f64: bool,
        retain_tag: Option<i64>,
        list_val: IntValue<'ctx>,
        idx_val: IntValue<'ctx>,
        check_mode: i64,
    ) -> BasicValueEnum<'ctx> {
        let data_tbaa = if is_f64 {
            self.tbaa.list_data_f64
        } else {
            self.tbaa.list_data_word
        };
        let zero_val: BasicValueEnum<'ctx> = if is_f64 {
            self.ctx.f64_type().const_float(0.0).as_basic_value_enum()
        } else {
            self.ctx.i64_type().const_zero().as_basic_value_enum()
        };
        match check_mode {
            0 => {
                let elem_ptr = self.emit_llvm_typed_list_elem_ptr(list_val, idx_val, true);
                let loaded =
                    self.build_tbaa_load(elem_ty, elem_ptr, data_tbaa, 8, "tlist_val");
                if let Some(tag) = retain_tag {
                    self.emit_retain_if_nonnull(tag, loaded.into_int_value());
                }
                loaded
            }
            1 => {
                let function = self.current_function();
                let (norm, ok) = self.emit_llvm_typed_list_bounds_check(list_val, idx_val);
                let start_end = self.builder.get_insert_block().expect("tlist load start");
                let hit_bb = self.ctx.append_basic_block(function, "tlist_load_hit");
                let done_bb = self.ctx.append_basic_block(function, "tlist_load_done");
                self.builder
                    .build_conditional_branch(ok, hit_bb, done_bb)
                    .expect("tlist load bounds br");

                self.builder.position_at_end(hit_bb);
                let elem_ptr = self.emit_llvm_typed_list_elem_ptr(list_val, norm, false);
                let loaded =
                    self.build_tbaa_load(elem_ty, elem_ptr, data_tbaa, 8, "tlist_val");
                if let Some(tag) = retain_tag {
                    self.emit_retain_if_nonnull(tag, loaded.into_int_value());
                }
                let hit_end = self.builder.get_insert_block().expect("tlist load hit end");
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("tlist load hit done");

                self.builder.position_at_end(done_bb);
                let phi = self
                    .builder
                    .build_phi(elem_ty, "tlist_load_res")
                    .expect("tlist load phi");
                phi.add_incoming(&[(&zero_val, start_end), (&loaded, hit_end)]);
                phi.as_basic_value()
            }
            _ => {
                let function = self.current_function();
                let zero_i64 = self.ctx.i64_type().const_zero();
                let is_null = self
                    .builder
                    .build_int_compare(IntPredicate::EQ, list_val, zero_i64, "tlist_is_null")
                    .expect("tlist null cmp");
                let start_end = self.builder.get_insert_block().expect("tlist load start");
                let bounds_bb = self.ctx.append_basic_block(function, "tlist_load_bounds");
                let hit_bb = self.ctx.append_basic_block(function, "tlist_load_hit");
                let done_bb = self.ctx.append_basic_block(function, "tlist_load_done");
                self.builder
                    .build_conditional_branch(is_null, done_bb, bounds_bb)
                    .expect("tlist load null br");

                self.builder.position_at_end(bounds_bb);
                let (norm, ok) = self.emit_llvm_typed_list_bounds_check(list_val, idx_val);
                let bounds_end = self.builder.get_insert_block().expect("tlist bounds end");
                self.builder
                    .build_conditional_branch(ok, hit_bb, done_bb)
                    .expect("tlist load bounds br");

                self.builder.position_at_end(hit_bb);
                let elem_ptr = self.emit_llvm_typed_list_elem_ptr(list_val, norm, false);
                let loaded =
                    self.build_tbaa_load(elem_ty, elem_ptr, data_tbaa, 8, "tlist_val");
                if let Some(tag) = retain_tag {
                    self.emit_retain_if_nonnull(tag, loaded.into_int_value());
                }
                let hit_end = self.builder.get_insert_block().expect("tlist load hit end");
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("tlist load hit done");

                self.builder.position_at_end(done_bb);
                let phi = self
                    .builder
                    .build_phi(elem_ty, "tlist_load_res")
                    .expect("tlist load phi");
                phi.add_incoming(&[
                    (&zero_val, start_end),
                    (&zero_val, bounds_end),
                    (&loaded, hit_end),
                ]);
                phi.as_basic_value()
            }
        }
    }

    fn emit_llvm_typed_list_scalar_store(
        &self,
        list_val: IntValue<'ctx>,
        idx_val: IntValue<'ctx>,
        val: BasicValueEnum<'ctx>,
        is_f64: bool,
        check_mode: i64,
    ) -> BasicValueEnum<'ctx> {
        let data_tbaa = if is_f64 {
            self.tbaa.list_data_f64
        } else {
            self.tbaa.list_data_word
        };
        let zero_i64 = self.ctx.i64_type().const_zero();
        match check_mode {
            0 => {
                let elem_ptr = self.emit_llvm_typed_list_elem_ptr(list_val, idx_val, true);
                self.build_tbaa_store(elem_ptr, val, data_tbaa, 8);
                zero_i64.as_basic_value_enum()
            }
            1 => {
                let function = self.current_function();
                let (norm, ok) = self.emit_llvm_typed_list_bounds_check(list_val, idx_val);
                let hit_bb = self.ctx.append_basic_block(function, "tlist_store_hit");
                let done_bb = self.ctx.append_basic_block(function, "tlist_store_done");
                self.builder
                    .build_conditional_branch(ok, hit_bb, done_bb)
                    .expect("tlist store bounds br");

                self.builder.position_at_end(hit_bb);
                let elem_ptr = self.emit_llvm_typed_list_elem_ptr(list_val, norm, false);
                self.build_tbaa_store(elem_ptr, val, data_tbaa, 8);
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("tlist store hit done");

                self.builder.position_at_end(done_bb);
                zero_i64.as_basic_value_enum()
            }
            _ => {
                let function = self.current_function();
                let is_null = self
                    .builder
                    .build_int_compare(IntPredicate::EQ, list_val, zero_i64, "tlist_is_null")
                    .expect("tlist null cmp");
                let bounds_bb = self.ctx.append_basic_block(function, "tlist_store_bounds");
                let hit_bb = self.ctx.append_basic_block(function, "tlist_store_hit");
                let done_bb = self.ctx.append_basic_block(function, "tlist_store_done");
                self.builder
                    .build_conditional_branch(is_null, done_bb, bounds_bb)
                    .expect("tlist store null br");

                self.builder.position_at_end(bounds_bb);
                let (norm, ok) = self.emit_llvm_typed_list_bounds_check(list_val, idx_val);
                self.builder
                    .build_conditional_branch(ok, hit_bb, done_bb)
                    .expect("tlist store bounds br");

                self.builder.position_at_end(hit_bb);
                let elem_ptr = self.emit_llvm_typed_list_elem_ptr(list_val, norm, false);
                self.build_tbaa_store(elem_ptr, val, data_tbaa, 8);
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("tlist store hit done");

                self.builder.position_at_end(done_bb);
                zero_i64.as_basic_value_enum()
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_llvm_typed_list_store_ptr(
        &self,
        list_val: IntValue<'ctx>,
        idx_val: IntValue<'ctx>,
        tag: i64,
        new_val: IntValue<'ctx>,
        is_const_zero: bool,
        store_flags: i64,
        check_mode: i64,
    ) -> BasicValueEnum<'ctx> {
        let i64t = self.ctx.i64_type();
        let zero_i64 = i64t.const_zero();
        let retain_bit = (store_flags & runtime::ARC_STORE_FLAG_RETAIN_NEW) != 0;
        let should_retain_new = retain_bit && !is_const_zero;
        let should_release_old = (store_flags & runtime::ARC_STORE_FLAG_SKIP_RELEASE_OLD) == 0;
        let needs_oob_drop = !retain_bit && !is_const_zero;
        match check_mode {
            0 => {
                if should_retain_new {
                    self.emit_retain_if_nonnull(tag, new_val);
                }
                let elem_ptr = self.emit_llvm_typed_list_elem_ptr(list_val, idx_val, true);
                let old_val = should_release_old.then(|| {
                    self.build_tbaa_load(
                        i64t.into(),
                        elem_ptr,
                        self.tbaa.list_data_word,
                        8,
                        "tlist_old_ptr",
                    )
                    .into_int_value()
                });
                self.build_tbaa_store(elem_ptr, new_val, self.tbaa.list_data_word, 8);
                if let Some(old_val) = old_val {
                    self.emit_release_if_nonnull(tag, old_val);
                }
                zero_i64.as_basic_value_enum()
            }
            1 => {
                let function = self.current_function();
                let (norm, ok) = self.emit_llvm_typed_list_bounds_check(list_val, idx_val);
                let hit_bb = self.ctx.append_basic_block(function, "tlist_store_hit");
                let oob_drop_opt = needs_oob_drop
                    .then(|| self.ctx.append_basic_block(function, "tlist_oob_drop"));
                let done_bb = self.ctx.append_basic_block(function, "tlist_store_done");
                let miss_bb = oob_drop_opt.unwrap_or(done_bb);
                self.builder
                    .build_conditional_branch(ok, hit_bb, miss_bb)
                    .expect("tlist store ptr bounds br");

                self.builder.position_at_end(hit_bb);
                if should_retain_new {
                    self.emit_retain_if_nonnull(tag, new_val);
                }
                let elem_ptr = self.emit_llvm_typed_list_elem_ptr(list_val, norm, false);
                let old_val = should_release_old.then(|| {
                    self.build_tbaa_load(
                        i64t.into(),
                        elem_ptr,
                        self.tbaa.list_data_word,
                        8,
                        "tlist_old_ptr",
                    )
                    .into_int_value()
                });
                self.build_tbaa_store(elem_ptr, new_val, self.tbaa.list_data_word, 8);
                if let Some(old_val) = old_val {
                    self.emit_release_if_nonnull(tag, old_val);
                }
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("tlist store ptr hit done");

                if let Some(oob_drop_bb) = oob_drop_opt {
                    self.builder.position_at_end(oob_drop_bb);
                    self.emit_release_if_nonnull(tag, new_val);
                    self.builder
                        .build_unconditional_branch(done_bb)
                        .expect("tlist oob drop done");
                }

                self.builder.position_at_end(done_bb);
                zero_i64.as_basic_value_enum()
            }
            _ => {
                let function = self.current_function();
                let is_null = self
                    .builder
                    .build_int_compare(IntPredicate::EQ, list_val, zero_i64, "tlist_is_null")
                    .expect("tlist null cmp");
                let bounds_bb = self.ctx.append_basic_block(function, "tlist_store_bounds");
                let hit_bb = self.ctx.append_basic_block(function, "tlist_store_hit");
                let oob_drop_opt = needs_oob_drop
                    .then(|| self.ctx.append_basic_block(function, "tlist_oob_drop"));
                let done_bb = self.ctx.append_basic_block(function, "tlist_store_done");
                let miss_bb = oob_drop_opt.unwrap_or(done_bb);
                self.builder
                    .build_conditional_branch(is_null, miss_bb, bounds_bb)
                    .expect("tlist store ptr null br");

                self.builder.position_at_end(bounds_bb);
                let (norm, ok) = self.emit_llvm_typed_list_bounds_check(list_val, idx_val);
                self.builder
                    .build_conditional_branch(ok, hit_bb, miss_bb)
                    .expect("tlist store ptr bounds br");

                self.builder.position_at_end(hit_bb);
                if should_retain_new {
                    self.emit_retain_if_nonnull(tag, new_val);
                }
                let elem_ptr = self.emit_llvm_typed_list_elem_ptr(list_val, norm, false);
                let old_val = should_release_old.then(|| {
                    self.build_tbaa_load(
                        i64t.into(),
                        elem_ptr,
                        self.tbaa.list_data_word,
                        8,
                        "tlist_old_ptr",
                    )
                    .into_int_value()
                });
                self.build_tbaa_store(elem_ptr, new_val, self.tbaa.list_data_word, 8);
                if let Some(old_val) = old_val {
                    self.emit_release_if_nonnull(tag, old_val);
                }
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("tlist store ptr hit done");

                if let Some(oob_drop_bb) = oob_drop_opt {
                    self.builder.position_at_end(oob_drop_bb);
                    self.emit_release_if_nonnull(tag, new_val);
                    self.builder
                        .build_unconditional_branch(done_bb)
                        .expect("tlist oob drop done");
                }

                self.builder.position_at_end(done_bb);
                zero_i64.as_basic_value_enum()
            }
        }
    }

    fn type_meta_addr(&self, global: GlobalValue<'ctx>) -> IntValue<'ctx> {
        self.builder
            .build_ptr_to_int(
                global.as_pointer_value(),
                self.ctx.i64_type(),
                "type_meta_addr",
            )
            .expect("type meta ptr_to_int")
    }

    fn gep_i8(&self, base_ptr: PointerValue<'ctx>, byte_offset: i64, name: &str) -> PointerValue<'ctx> {
        let off_val = self.ctx.i64_type().const_int(byte_offset as u64, true);
        unsafe {
            self.builder
                .build_in_bounds_gep(self.ctx.i8_type(), base_ptr, &[off_val], name)
                .expect("inbounds i8 gep")
        }
    }

    fn emit_llvm_nonnull_trap_guard(&self, base_val: IntValue<'ctx>) {
        let function = self.current_function();
        let zero = self.ctx.i64_type().const_zero();
        let is_null = self
            .builder
            .build_int_compare(IntPredicate::EQ, base_val, zero, "obj_is_null")
            .expect("obj null cmp");
        let trap_bb = self.ctx.append_basic_block(function, "null_trap");
        let nonnull_bb = self.ctx.append_basic_block(function, "nonnull");
        self.builder
            .build_conditional_branch(is_null, trap_bb, nonnull_bb)
            .expect("obj null trap br");
        self.builder.position_at_end(trap_bb);
        self.emit_llvm_trap();
        self.builder.position_at_end(nonnull_bb);
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_llvm_mem_load(
        &self,
        val_ty: BasicTypeEnum<'ctx>,
        is_f64: bool,
        base_op: &MirOperand,
        offset: i64,
        check_null: i64,
        field_tbaa: MetadataValue<'ctx>,
        base_deref: Option<u64>,
        allocas: &[PointerValue<'ctx>],
        stack_analysis: &StackStructAnalysis,
        slot_ptrs: &HashMap<u32, PointerValue<'ctx>>,
        locals: &[MirLocal],
    ) -> BasicValueEnum<'ctx> {
        let align = Self::slot_align(offset);
        if let MirOperand::Local(base_id) = base_op {
            if let Some(slot_id) = stack_analysis.direct_slot_of(*base_id) {
                if let Some(&slot_ptr) = slot_ptrs.get(&slot_id) {
                    let field_ptr = self.gep_i8(slot_ptr, offset, "struct_field_ptr");
                    return self.build_tbaa_load(
                        val_ty,
                        field_ptr,
                        self.tbaa.obj_field,
                        align,
                        "struct_field_val",
                    );
                }
            }
        }
        let base_val = self
            .load_operand_as(base_op, allocas, locals, self.ctx.i64_type().into())
            .into_int_value();
        match check_null {
            0 => {
                let base_ptr = self.ptr_from_i64(base_val, "mem_base_ptr");
                if let Some(deref_bytes) = base_deref {
                    self.emit_llvm_assume_deref_align(base_ptr, deref_bytes);
                }
                let field_ptr = self.gep_i8(base_ptr, offset, "mem_field_ptr");
                self.build_tbaa_load(val_ty, field_ptr, field_tbaa, align, "mem_val")
            }
            1 => {
                self.emit_llvm_nonnull_trap_guard(base_val);
                let base_ptr = self.ptr_from_i64(base_val, "mem_base_ptr");
                if let Some(deref_bytes) = base_deref {
                    self.emit_llvm_assume_deref_align(base_ptr, deref_bytes);
                }
                let field_ptr = self.gep_i8(base_ptr, offset, "mem_field_ptr");
                self.build_tbaa_load(val_ty, field_ptr, field_tbaa, align, "mem_val")
            }
            _ => {
                let function = self.current_function();
                let zero_i64 = self.ctx.i64_type().const_zero();
                let is_null = self
                    .builder
                    .build_int_compare(IntPredicate::EQ, base_val, zero_i64, "mem_is_null")
                    .expect("mem null cmp");
                let null_bb = self.ctx.append_basic_block(function, "mem_null_err");
                let load_bb = self.ctx.append_basic_block(function, "mem_nonnull");
                let done_bb = self.ctx.append_basic_block(function, "mem_done");
                self.builder
                    .build_conditional_branch(is_null, null_bb, load_bb)
                    .expect("mem null br");

                self.builder.position_at_end(null_bb);
                self.call_rt("talqor_null_obj_error", &[], true);
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("mem null done");
                let null_end = self.builder.get_insert_block().expect("mem null end");

                self.builder.position_at_end(load_bb);
                let base_ptr = self.ptr_from_i64(base_val, "mem_base_ptr");
                if let Some(deref_bytes) = base_deref {
                    self.emit_llvm_assume_deref_align(base_ptr, deref_bytes);
                }
                let field_ptr = self.gep_i8(base_ptr, offset, "mem_field_ptr");
                let loaded =
                    self.build_tbaa_load(val_ty, field_ptr, field_tbaa, align, "mem_val");
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("mem load done");
                let load_end = self.builder.get_insert_block().expect("mem load end");

                self.builder.position_at_end(done_bb);
                let phi = self
                    .builder
                    .build_phi(val_ty, "mem_res")
                    .expect("mem load phi");
                let zero_val: BasicValueEnum<'ctx> = if is_f64 {
                    self.ctx.f64_type().const_float(0.0).as_basic_value_enum()
                } else {
                    zero_i64.as_basic_value_enum()
                };
                phi.add_incoming(&[(&zero_val, null_end), (&loaded, load_end)]);
                phi.as_basic_value()
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_llvm_mem_store(
        &self,
        val: BasicValueEnum<'ctx>,
        base_op: &MirOperand,
        offset: i64,
        check_null: i64,
        field_tbaa: MetadataValue<'ctx>,
        base_deref: Option<u64>,
        allocas: &[PointerValue<'ctx>],
        stack_analysis: &StackStructAnalysis,
        slot_ptrs: &HashMap<u32, PointerValue<'ctx>>,
        locals: &[MirLocal],
    ) -> BasicValueEnum<'ctx> {
        let align = Self::slot_align(offset);
        let zero_i64 = self.ctx.i64_type().const_zero();
        if let MirOperand::Local(base_id) = base_op {
            if let Some(slot_id) = stack_analysis.direct_slot_of(*base_id) {
                if let Some(&slot_ptr) = slot_ptrs.get(&slot_id) {
                    let field_ptr = self.gep_i8(slot_ptr, offset, "struct_field_ptr");
                    self.build_tbaa_store(field_ptr, val, self.tbaa.obj_field, align);
                    return zero_i64.as_basic_value_enum();
                }
            }
        }
        let base_val = self
            .load_operand_as(base_op, allocas, locals, self.ctx.i64_type().into())
            .into_int_value();
        match check_null {
            0 => {
                let base_ptr = self.ptr_from_i64(base_val, "mem_base_ptr");
                if let Some(deref_bytes) = base_deref {
                    self.emit_llvm_assume_deref_align(base_ptr, deref_bytes);
                }
                let field_ptr = self.gep_i8(base_ptr, offset, "mem_field_ptr");
                self.build_tbaa_store(field_ptr, val, field_tbaa, align);
                zero_i64.as_basic_value_enum()
            }
            1 => {
                self.emit_llvm_nonnull_trap_guard(base_val);
                let base_ptr = self.ptr_from_i64(base_val, "mem_base_ptr");
                if let Some(deref_bytes) = base_deref {
                    self.emit_llvm_assume_deref_align(base_ptr, deref_bytes);
                }
                let field_ptr = self.gep_i8(base_ptr, offset, "mem_field_ptr");
                self.build_tbaa_store(field_ptr, val, field_tbaa, align);
                zero_i64.as_basic_value_enum()
            }
            _ => {
                let function = self.current_function();
                let is_null = self
                    .builder
                    .build_int_compare(IntPredicate::EQ, base_val, zero_i64, "mem_is_null")
                    .expect("mem null cmp");
                let null_bb = self.ctx.append_basic_block(function, "mem_null_err");
                let store_bb = self.ctx.append_basic_block(function, "mem_nonnull");
                let done_bb = self.ctx.append_basic_block(function, "mem_done");
                self.builder
                    .build_conditional_branch(is_null, null_bb, store_bb)
                    .expect("mem null br");

                self.builder.position_at_end(null_bb);
                self.call_rt("talqor_null_obj_error", &[], true);
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("mem null done");

                self.builder.position_at_end(store_bb);
                let base_ptr = self.ptr_from_i64(base_val, "mem_base_ptr");
                if let Some(deref_bytes) = base_deref {
                    self.emit_llvm_assume_deref_align(base_ptr, deref_bytes);
                }
                let field_ptr = self.gep_i8(base_ptr, offset, "mem_field_ptr");
                self.build_tbaa_store(field_ptr, val, field_tbaa, align);
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("mem store done");

                self.builder.position_at_end(done_bb);
                zero_i64.as_basic_value_enum()
            }
        }
    }

    fn emit_retain_if_nonnull(&self, tag: i64, val: IntValue<'ctx>) {
        let function = self.current_function();
        let i64t = self.ctx.i64_type();
        let zero = i64t.const_zero();
        let is_nonnull = self
            .builder
            .build_int_compare(IntPredicate::NE, val, zero, "arc_ret_nonnull")
            .expect("arc retain nonnull");
        let retain_bb = self.ctx.append_basic_block(function, "arc_ret_body");
        let cont_bb = self.ctx.append_basic_block(function, "arc_ret_cont");
        self.builder
            .build_conditional_branch(is_nonnull, retain_bb, cont_bb)
            .expect("arc retain br");

        self.builder.position_at_end(retain_bb);
        if self.codegen_cfg.inline_arc_fast_paths
            && (tag == runtime::TAG_OBJECT || tag == runtime::TAG_LIST)
        {
            let hdr_ptr = self.ptr_from_i64(val, "arc_hdr_ptr");
            let rc = self
                .build_tbaa_load(i64t.into(), hdr_ptr, self.tbaa.arc_rc, 8, "arc_rc")
                .into_int_value();
            let next_rc = self
                .builder
                .build_int_add(rc, i64t.const_int(1, false), "arc_rc_inc")
                .expect("inc rc");
            self.build_tbaa_store(hdr_ptr, next_rc, self.tbaa.arc_rc, 8);
        } else {
            let tag_val = i64t.const_int(tag as u64, true).as_basic_value_enum();
            self.call_rt(
                "talqor_arc_retain",
                &[
                    basic_to_meta(tag_val),
                    basic_to_meta(val.as_basic_value_enum()),
                ],
                true,
            );
        }
        self.builder
            .build_unconditional_branch(cont_bb)
            .expect("arc retain cont br");

        self.builder.position_at_end(cont_bb);
    }

    fn emit_release_if_nonnull(&self, tag: i64, val: IntValue<'ctx>) {
        let function = self.current_function();
        let i64t = self.ctx.i64_type();
        let zero = i64t.const_zero();
        let is_nonnull = self
            .builder
            .build_int_compare(IntPredicate::NE, val, zero, "arc_rel_nonnull")
            .expect("arc release nonnull");
        let release_bb = self.ctx.append_basic_block(function, "arc_rel_body");
        let cont_bb = self.ctx.append_basic_block(function, "arc_rel_cont");
        self.builder
            .build_conditional_branch(is_nonnull, release_bb, cont_bb)
            .expect("arc release br");

        self.builder.position_at_end(release_bb);
        let inline_fast_dec_spec = if self.codegen_cfg.inline_arc_fast_paths {
            if tag == runtime::TAG_OBJECT {
                Some((
                    i64::from(TALQOR_OBJ_VTABLE_PTR_OFFSET),
                    self.tbaa.obj_hdr,
                    runtime::HDR_VTABLE_FAST_DEC_MASK as u64,
                    "arc_rel_vt_ptr",
                    "arc_rel_vt",
                    "arc_rel_vt_fast_mask",
                ))
            } else if tag == runtime::TAG_LIST && self.codegen_cfg.inline_list_release {
                Some((
                    i64::from(TALQOR_LIST_FLAGS_OFFSET),
                    self.tbaa.list_hdr,
                    runtime::LIST_FLAG_FAST_DEC_MASK as u64,
                    "arc_rel_flags_ptr",
                    "arc_rel_flags",
                    "arc_rel_flags_fast_mask",
                ))
            } else {
                None
            }
        } else {
            None
        };

        if let Some((flags_offset, hdr_tbaa, fast_mask, ptr_name, val_name, mask_name)) =
            inline_fast_dec_spec
        {
            let hdr_ptr = self.ptr_from_i64(val, "arc_rel_hdr_ptr");
            let rc = self
                .build_tbaa_load(i64t.into(), hdr_ptr, self.tbaa.arc_rc, 8, "arc_rel_rc")
                .into_int_value();
            // Never mark header flags/vtable_ptr `!invariant.load` because purple bits
            // mutate across GC cycles.
            let flags_ptr = self.gep_i8(hdr_ptr, flags_offset, ptr_name);
            let flags_val = self
                .build_tbaa_load(i64t.into(), flags_ptr, hdr_tbaa, 8, val_name)
                .into_int_value();
            let rc_gt_1 = self
                .builder
                .build_int_compare(
                    IntPredicate::SGT,
                    rc,
                    i64t.const_int(1, false),
                    "arc_rel_rc_gt_1",
                )
                .expect("arc rel rc > 1");
            let flags_masked = self
                .builder
                .build_and(flags_val, i64t.const_int(fast_mask, false), mask_name)
                .expect("arc rel fast mask");
            let is_acyclic_or_purple = self
                .builder
                .build_int_compare(IntPredicate::NE, flags_masked, zero, "arc_rel_fast_flag")
                .expect("arc rel fast flag");
            let can_fast_dec = self
                .builder
                .build_and(rc_gt_1, is_acyclic_or_purple, "arc_rel_can_fast_dec")
                .expect("arc rel can fast dec");

            let fast_dec_bb = self.ctx.append_basic_block(function, "arc_rel_fast_dec");
            let slow_rel_bb = self.ctx.append_basic_block(function, "arc_rel_slow");
            self.builder
                .build_conditional_branch(can_fast_dec, fast_dec_bb, slow_rel_bb)
                .expect("arc rel fast/slow br");

            self.builder.position_at_end(fast_dec_bb);
            let next_rc = self
                .builder
                .build_int_sub(rc, i64t.const_int(1, false), "arc_rel_rc_dec")
                .expect("dec rc");
            self.build_tbaa_store(hdr_ptr, next_rc, self.tbaa.arc_rc, 8);
            self.builder
                .build_unconditional_branch(cont_bb)
                .expect("arc rel fast cont br");

            self.builder.position_at_end(slow_rel_bb);
            let tag_val = i64t.const_int(tag as u64, true).as_basic_value_enum();
            self.call_rt(
                "talqor_arc_release",
                &[
                    basic_to_meta(tag_val),
                    basic_to_meta(val.as_basic_value_enum()),
                ],
                true,
            );
            self.builder
                .build_unconditional_branch(cont_bb)
                .expect("arc rel slow cont br");
        } else {
            let tag_val = i64t.const_int(tag as u64, true).as_basic_value_enum();
            self.call_rt(
                "talqor_arc_release",
                &[
                    basic_to_meta(tag_val),
                    basic_to_meta(val.as_basic_value_enum()),
                ],
                true,
            );
            self.builder
                .build_unconditional_branch(cont_bb)
                .expect("arc release cont br");
        }

        self.builder.position_at_end(cont_bb);
    }

    fn current_function(&self) -> FunctionValue<'ctx> {
        self.builder
            .get_insert_block()
            .and_then(|block| block.get_parent())
            .expect("runtime fast path must be emitted inside a function")
    }

    fn ptr_from_i64(&self, addr: IntValue<'ctx>, name: &str) -> PointerValue<'ctx> {
        self.builder
            .build_int_to_ptr(addr, self.ctx.ptr_type(AddressSpace::default()), name)
            .expect("int_to_ptr")
    }

    fn load_i64_at_offset(
        &self,
        base: IntValue<'ctx>,
        offset: u64,
        tbaa_tag: MetadataValue<'ctx>,
        name: &str,
    ) -> IntValue<'ctx> {
        let base_ptr = self.ptr_from_i64(base, name);
        let ptr = if offset == 0 {
            base_ptr
        } else {
            self.gep_i8(base_ptr, offset as i64, name)
        };
        self.build_tbaa_load(
            self.ctx.i64_type().into(),
            ptr,
            tbaa_tag,
            Self::slot_align(offset as i64),
            name,
        )
        .into_int_value()
    }

    fn store_i64_at_offset(
        &self,
        base: IntValue<'ctx>,
        offset: u64,
        value: IntValue<'ctx>,
        tbaa_tag: MetadataValue<'ctx>,
    ) {
        let base_ptr = self.ptr_from_i64(base, "store_base_ptr");
        let ptr = if offset == 0 {
            base_ptr
        } else {
            self.gep_i8(base_ptr, offset as i64, "store_ptr")
        };
        self.build_tbaa_store(ptr, value, tbaa_tag, Self::slot_align(offset as i64));
    }

    fn emit_nullable_i64_header_load(
        &self,
        ptr: IntValue<'ctx>,
        offset: u64,
        name: &str,
    ) -> IntValue<'ctx> {
        let function = self.current_function();
        let zero = self.ctx.i64_type().const_zero();
        let is_null = self
            .builder
            .build_int_compare(IntPredicate::EQ, ptr, zero, "rtfast_is_null")
            .expect("null compare");

        let null_bb = self.ctx.append_basic_block(function, "rtfast_null");
        let load_bb = self.ctx.append_basic_block(function, "rtfast_load");
        let done_bb = self.ctx.append_basic_block(function, "rtfast_done");

        self.builder
            .build_conditional_branch(is_null, null_bb, load_bb)
            .expect("rtfast null branch");

        self.builder.position_at_end(null_bb);
        self.builder
            .build_unconditional_branch(done_bb)
            .expect("rtfast null done");
        let null_end = self.builder.get_insert_block().expect("null end");

        self.builder.position_at_end(load_bb);
        let loaded = self.load_i64_at_offset(ptr, offset, self.tbaa.list_hdr, name);
        self.builder
            .build_unconditional_branch(done_bb)
            .expect("rtfast load done");
        let load_end = self.builder.get_insert_block().expect("load end");

        self.builder.position_at_end(done_bb);
        let phi = self
            .builder
            .build_phi(self.ctx.i64_type(), name)
            .expect("rtfast len phi");
        phi.add_incoming(&[(&zero, null_end), (&loaded, load_end)]);
        phi.as_basic_value().into_int_value()
    }

    fn emit_guarded_list_i64_load(
        &self,
        ptr: IntValue<'ctx>,
        idx: IntValue<'ctx>,
    ) -> IntValue<'ctx> {
        let function = self.current_function();
        let zero = self.ctx.i64_type().const_zero();
        let is_null = self
            .builder
            .build_int_compare(IntPredicate::EQ, ptr, zero, "rtfast_list_null")
            .expect("list null compare");

        let zero_bb = self.ctx.append_basic_block(function, "rtfast_list_zero");
        let nonnull_bb = self.ctx.append_basic_block(function, "rtfast_list_nonnull");
        let load_bb = self.ctx.append_basic_block(function, "rtfast_list_load");
        let done_bb = self.ctx.append_basic_block(function, "rtfast_list_done");

        self.builder
            .build_conditional_branch(is_null, zero_bb, nonnull_bb)
            .expect("list null branch");

        self.builder.position_at_end(zero_bb);
        self.builder
            .build_unconditional_branch(done_bb)
            .expect("list zero done");
        let zero_end = self.builder.get_insert_block().expect("list zero end");

        self.builder.position_at_end(nonnull_bb);
        let len = self.load_i64_at_offset(
            ptr,
            TALQOR_CONTAINER_LEN_OFFSET as u64,
            self.tbaa.list_hdr,
            "rtfast_list_len",
        );
        let is_neg = self
            .builder
            .build_int_compare(IntPredicate::SLT, idx, zero, "rtfast_list_idx_neg")
            .expect("list idx neg compare");
        let idx_plus_len = self
            .builder
            .build_int_add(idx, len, "rtfast_list_idx_plus_len")
            .expect("list idx plus len");
        let normalized = self
            .builder
            .build_select(is_neg, idx_plus_len, idx, "rtfast_list_idx_norm")
            .expect("list idx norm")
            .into_int_value();
        let low_bad = self
            .builder
            .build_int_compare(IntPredicate::SLT, normalized, zero, "rtfast_list_low_bad")
            .expect("list low compare");
        let high_bad = self
            .builder
            .build_int_compare(IntPredicate::SGE, normalized, len, "rtfast_list_high_bad")
            .expect("list high compare");
        let bad = self
            .builder
            .build_or(low_bad, high_bad, "rtfast_list_bad")
            .expect("list bad or");
        self.builder
            .build_conditional_branch(bad, zero_bb, load_bb)
            .expect("list bounds branch");

        self.builder.position_at_end(load_bb);
        let data_i64 = self.load_i64_at_offset(
            ptr,
            TALQOR_LIST_DATA_PTR_OFFSET as u64,
            self.tbaa.list_hdr,
            "rtfast_list_data",
        );
        let data_ptr = self.ptr_from_i64(data_i64, "rtfast_list_data_ptr");
        let byte_offset = self
            .builder
            .build_int_mul(
                normalized,
                self.ctx
                    .i64_type()
                    .const_int(TALQOR_LIST_I64_ELEMENT_BYTES as u64, false),
                "rtfast_list_elem_offset",
            )
            .expect("list elem offset");
        let elem_ptr = unsafe {
            self.builder
                .build_in_bounds_gep(
                    self.ctx.i8_type(),
                    data_ptr,
                    &[byte_offset],
                    "rtfast_list_elem_ptr",
                )
                .expect("list elem gep")
        };
        let loaded = self
            .build_tbaa_load(
                self.ctx.i64_type().into(),
                elem_ptr,
                self.tbaa.list_data,
                8,
                "rtfast_list_elem",
            )
            .into_int_value();
        self.builder
            .build_unconditional_branch(done_bb)
            .expect("list load done");
        let load_end = self.builder.get_insert_block().expect("list load end");

        self.builder.position_at_end(done_bb);
        let phi = self
            .builder
            .build_phi(self.ctx.i64_type(), "rtfast_list_phi")
            .expect("list phi");
        phi.add_incoming(&[(&zero, zero_end), (&loaded, load_end)]);
        phi.as_basic_value().into_int_value()
    }

    fn emit_buffer_i64_push_unchecked(&self, ptr: IntValue<'ctx>, value: IntValue<'ctx>) {
        let len = self.load_i64_at_offset(
            ptr,
            TALQOR_CONTAINER_LEN_OFFSET as u64,
            self.tbaa.list_hdr,
            "typed_buffer_len",
        );
        let data_i64 = self.load_i64_at_offset(
            ptr,
            TALQOR_LIST_DATA_PTR_OFFSET as u64,
            self.tbaa.list_hdr,
            "typed_buffer_data",
        );
        let data_ptr = self.ptr_from_i64(data_i64, "typed_buffer_data_ptr");
        let byte_offset = self
            .builder
            .build_int_mul(
                len,
                self.ctx
                    .i64_type()
                    .const_int(TALQOR_LIST_I64_ELEMENT_BYTES as u64, false),
                "typed_buffer_store_offset",
            )
            .expect("typed buffer store offset");
        let elem_ptr = unsafe {
            self.builder
                .build_in_bounds_gep(
                    self.ctx.i8_type(),
                    data_ptr,
                    &[byte_offset],
                    "typed_buffer_store_ptr",
                )
                .expect("typed buffer store gep")
        };
        self.build_tbaa_store(elem_ptr, value, self.tbaa.list_data, 8);
        let next_len = self
            .builder
            .build_int_add(
                len,
                self.ctx.i64_type().const_int(1, false),
                "typed_buffer_next_len",
            )
            .expect("typed buffer next len");
        self.store_i64_at_offset(
            ptr,
            TALQOR_CONTAINER_LEN_OFFSET as u64,
            next_len,
            self.tbaa.list_hdr,
        );
    }

    fn emit_buffer_i64_load_unchecked(
        &self,
        ptr: IntValue<'ctx>,
        idx: IntValue<'ctx>,
    ) -> IntValue<'ctx> {
        let data_i64 = self.load_i64_at_offset(
            ptr,
            TALQOR_LIST_DATA_PTR_OFFSET as u64,
            self.tbaa.list_hdr,
            "typed_buffer_slice",
        );
        let data_ptr = self.ptr_from_i64(data_i64, "typed_buffer_data_ptr");
        let byte_offset = self
            .builder
            .build_int_mul(
                idx,
                self.ctx
                    .i64_type()
                    .const_int(TALQOR_LIST_I64_ELEMENT_BYTES as u64, false),
                "typed_buffer_load_offset",
            )
            .expect("typed buffer load offset");
        let elem_ptr = unsafe {
            self.builder
                .build_in_bounds_gep(
                    self.ctx.i8_type(),
                    data_ptr,
                    &[byte_offset],
                    "typed_buffer_load_ptr",
                )
                .expect("typed buffer load gep")
        };
        self.build_tbaa_load(
            self.ctx.i64_type().into(),
            elem_ptr,
            self.tbaa.list_data,
            8,
            "typed_buffer_element",
        )
        .into_int_value()
    }

    fn emit_guarded_vector_load(
        &self,
        ptr: IntValue<'ctx>,
        idx: IntValue<'ctx>,
    ) -> inkwell::values::FloatValue<'ctx> {
        let function = self.current_function();
        let zero_i64 = self.ctx.i64_type().const_zero();
        let zero_f64 = self.ctx.f64_type().const_float(0.0);
        let is_null = self
            .builder
            .build_int_compare(IntPredicate::EQ, ptr, zero_i64, "rtfast_vec_null")
            .expect("vec null compare");

        let zero_bb = self.ctx.append_basic_block(function, "rtfast_vec_zero");
        let nonnull_bb = self.ctx.append_basic_block(function, "rtfast_vec_nonnull");
        let load_bb = self.ctx.append_basic_block(function, "rtfast_vec_load");
        let done_bb = self.ctx.append_basic_block(function, "rtfast_vec_done");

        self.builder
            .build_conditional_branch(is_null, zero_bb, nonnull_bb)
            .expect("vec null branch");

        self.builder.position_at_end(zero_bb);
        self.builder
            .build_unconditional_branch(done_bb)
            .expect("vec zero done");
        let zero_end = self.builder.get_insert_block().expect("vec zero end");

        self.builder.position_at_end(nonnull_bb);
        let len = self.load_i64_at_offset(
            ptr,
            TALQOR_CONTAINER_LEN_OFFSET as u64,
            self.tbaa.list_hdr,
            "rtfast_vec_len",
        );
        let is_neg = self
            .builder
            .build_int_compare(IntPredicate::SLT, idx, zero_i64, "rtfast_idx_neg")
            .expect("idx neg compare");
        let idx_plus_len = self
            .builder
            .build_int_add(idx, len, "rtfast_idx_plus_len")
            .expect("idx plus len");
        let normalized = self
            .builder
            .build_select(is_neg, idx_plus_len, idx, "rtfast_idx_norm")
            .expect("idx select")
            .into_int_value();
        let low_bad = self
            .builder
            .build_int_compare(IntPredicate::SLT, normalized, zero_i64, "rtfast_low_bad")
            .expect("low compare");
        let high_bad = self
            .builder
            .build_int_compare(IntPredicate::SGE, normalized, len, "rtfast_high_bad")
            .expect("high compare");
        let out_of_range = self
            .builder
            .build_or(low_bad, high_bad, "rtfast_oob")
            .expect("oob or");
        self.builder
            .build_conditional_branch(out_of_range, zero_bb, load_bb)
            .expect("vec bounds branch");

        self.builder.position_at_end(load_bb);
        let data_i64 = self.load_i64_at_offset(
            ptr,
            TALQOR_VECTOR_DATA_PTR_OFFSET as u64,
            self.tbaa.list_hdr,
            "rtfast_vec_data",
        );
        let data_ptr = self.ptr_from_i64(data_i64, "rtfast_vec_data_ptr");
        let elem_offset = self
            .builder
            .build_int_mul(
                normalized,
                self.ctx
                    .i64_type()
                    .const_int(TALQOR_VECTOR_ELEMENT_BYTES as u64, false),
                "rtfast_elem_offset",
            )
            .expect("elem offset");
        let elem_ptr = unsafe {
            self.builder
                .build_in_bounds_gep(
                    self.ctx.i8_type(),
                    data_ptr,
                    &[elem_offset],
                    "rtfast_elem_ptr",
                )
                .expect("vec elem gep")
        };
        let loaded = self
            .build_tbaa_load(
                self.ctx.f64_type().into(),
                elem_ptr,
                self.tbaa.list_data_f64,
                8,
                "rtfast_vec_value",
            )
            .into_float_value();
        self.builder
            .build_unconditional_branch(done_bb)
            .expect("vec load done");
        let load_end = self.builder.get_insert_block().expect("vec load end");

        self.builder.position_at_end(done_bb);
        let phi = self
            .builder
            .build_phi(self.ctx.f64_type(), "rtfast_vec_phi")
            .expect("vec phi");
        phi.add_incoming(&[(&zero_f64, zero_end), (&loaded, load_end)]);
        phi.as_basic_value().into_float_value()
    }

    fn emit_unchecked_vector_load(
        &self,
        ptr: IntValue<'ctx>,
        idx: IntValue<'ctx>,
    ) -> inkwell::values::FloatValue<'ctx> {
        let data_i64 = self.load_i64_at_offset(
            ptr,
            TALQOR_VECTOR_DATA_PTR_OFFSET as u64,
            self.tbaa.list_hdr,
            "rtfast_vec_data",
        );
        let data_ptr = self.ptr_from_i64(data_i64, "rtfast_vec_data_ptr");
        let elem_offset = self
            .builder
            .build_left_shift(
                idx,
                self.ctx.i64_type().const_int(3, false),
                "rtfast_elem_offset",
            )
            .expect("elem offset");
        let elem_ptr = unsafe {
            self.builder
                .build_in_bounds_gep(
                    self.ctx.i8_type(),
                    data_ptr,
                    &[elem_offset],
                    "rtfast_elem_ptr",
                )
                .expect("vec elem gep")
        };
        self.build_tbaa_load(
            self.ctx.f64_type().into(),
            elem_ptr,
            self.tbaa.list_data_f64,
            8,
            "rtfast_vec_value",
        )
        .into_float_value()
    }

    fn try_emit_decorated_int_append(
        &self,
        stmts: &[MirStmt],
        allocas: &[PointerValue<'ctx>],
        locals: &[MirLocal],
    ) -> Option<(LocalId, BasicValueEnum<'ctx>)> {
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

        let builder_value = self.load_operand_as(
            &MirOperand::Local(*first_builder),
            allocas,
            locals,
            self.ctx.i64_type().into(),
        );
        let int_value = self.load_operand_as(value, allocas, locals, self.ctx.i64_type().into());
        let (prefix_ptr, prefix_len) = self.global_bytes(prefix, "decorated_prefix");
        let (suffix_ptr, suffix_len) = self.global_bytes(suffix, "decorated_suffix");
        Some((
            *final_dst,
            self.call_rt(
                MirRuntimeIntrinsic::StringBuilderAppendDecoratedInt.runtime_name(),
                &[
                    basic_to_meta(builder_value),
                    basic_to_meta(prefix_ptr.as_basic_value_enum()),
                    basic_to_meta(prefix_len.as_basic_value_enum()),
                    basic_to_meta(int_value),
                    basic_to_meta(suffix_ptr.as_basic_value_enum()),
                    basic_to_meta(suffix_len.as_basic_value_enum()),
                ],
                false,
            ),
        ))
    }

    fn global_bytes(
        &self,
        text: &str,
        name: &str,
    ) -> (
        inkwell::values::IntValue<'ctx>,
        inkwell::values::IntValue<'ctx>,
    ) {
        let len = self.ctx.i64_type().const_int(text.len() as u64, false);
        if text.is_empty() {
            return (self.ctx.i64_type().const_zero(), len);
        }
        let global = self
            .builder
            .build_global_string_ptr(text, name)
            .expect("global decorated string");
        let ptr = self
            .builder
            .build_ptr_to_int(
                global.as_pointer_value(),
                self.ctx.i64_type(),
                "decorated_ptr",
            )
            .expect("decorated ptr to int");
        (ptr, len)
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_rvalue(
        &mut self,
        rvalue: &MirRValue,
        allocas: &[PointerValue<'ctx>],
        stack_analysis: &StackStructAnalysis,
        slot_ptrs: &HashMap<u32, PointerValue<'ctx>>,
        ptr_offset_locals: &HashSet<LocalId>,
        locals: &[MirLocal],
        mir: &MirModule,
    ) -> BasicValueEnum<'ctx> {
        match rvalue {
            MirRValue::Use(MirOperand::Local(src_id))
                if stack_analysis.is_unescaped_direct_slot_local(*src_id) =>
            {
                self.ctx.i64_type().const_zero().as_basic_value_enum()
            }
            MirRValue::Use(op) => self.load_operand(op, allocas, locals),

            MirRValue::BinaryOp(op, left, right, _result_ty) => {
                let l = self.load_operand(left, allocas, locals);
                let r = self.load_operand(right, allocas, locals);
                self.emit_binary(*op, l, r, super::mir_operand_ty(left, locals))
            }

            MirRValue::UnaryOp(op, operand, _result_ty) => {
                let v = self.load_operand(operand, allocas, locals);
                self.emit_unary(*op, v, super::mir_operand_ty(operand, locals))
            }

            MirRValue::Call { func, args, ret_ty } => {
                let fn_val = *self
                    .user_funcs
                    .get(func)
                    .or_else(|| self.runtime_funcs.get(func))
                    .unwrap_or_else(|| panic!("undefined function in llvm codegen: {}", func));

                let arg_tys: Vec<BasicTypeEnum<'ctx>> =
                    fn_val.get_type().get_param_types().into_iter().collect();
                let arg_vals: Vec<BasicMetadataValueEnum<'ctx>> = args
                    .iter()
                    .zip(arg_tys.iter())
                    .map(|(a, expected)| {
                        let v = if expected.is_pointer_type() {
                            let i64v = self
                                .load_operand_as(a, allocas, locals, self.ctx.i64_type().into())
                                .into_int_value();
                            self.ptr_from_i64(i64v, "call_arg_ptr")
                                .as_basic_value_enum()
                        } else {
                            self.load_operand_as(a, allocas, locals, *expected)
                        };
                        basic_to_meta(v)
                    })
                    .collect();

                let site = self
                    .builder
                    .build_call(fn_val, &arg_vals, "call")
                    .expect("build_call");
                if *ret_ty == TyKind::Void {
                    self.ctx.i64_type().const_zero().as_basic_value_enum()
                } else {
                    match site.try_as_basic_value().left() {
                        Some(BasicValueEnum::PointerValue(pv)) => self
                            .builder
                            .build_ptr_to_int(pv, self.ctx.i64_type(), "call_ret_i64")
                            .expect("call ret ptrtoint")
                            .as_basic_value_enum(),
                        Some(other) => other,
                        None => self.ctx.i64_type().const_zero().as_basic_value_enum(),
                    }
                }
            }

            MirRValue::RuntimeCall {
                func,
                args,
                arg_types,
                ret_ty,
            } => {
                if let Some(value) = self.try_emit_runtime_intrinsic_fast_path(
                    func,
                    args,
                    arg_types,
                    ret_ty,
                    allocas,
                    stack_analysis,
                    slot_ptrs,
                    ptr_offset_locals,
                    locals,
                    mir,
                ) {
                    return value;
                }

                let fn_val = *self.runtime_funcs.get(func).unwrap_or_else(|| {
                    panic!("undefined runtime function in llvm codegen: {}", func)
                });

                let param_tys: Vec<BasicTypeEnum<'ctx>> =
                    fn_val.get_type().get_param_types().into_iter().collect();
                let arg_vals: Vec<BasicMetadataValueEnum<'ctx>> = args
                    .iter()
                    .enumerate()
                    .map(|(idx, a)| {
                        let expected = param_tys
                            .get(idx)
                            .copied()
                            .or_else(|| {
                                arg_types
                                    .get(idx)
                                    .map(|ty| ty_to_llvm_basic(self.ctx, ty))
                            })
                            .unwrap_or_else(|| self.ctx.i64_type().into());
                        let v = self.load_operand_as(a, allocas, locals, expected);
                        basic_to_meta(v)
                    })
                    .collect();

                let site = self
                    .builder
                    .build_call(fn_val, &arg_vals, "rtcall")
                    .expect("build_call");
                match ret_ty {
                    TyKind::Void => self.ctx.i64_type().const_zero().as_basic_value_enum(),
                    _ => site
                        .try_as_basic_value()
                        .left()
                        .unwrap_or_else(|| self.ctx.i64_type().const_zero().as_basic_value_enum()),
                }
            }

            MirRValue::FuncAddr(name) => {
                let fn_val = *self
                    .user_funcs
                    .get(name)
                    .unwrap_or_else(|| panic!("FuncAddr: undefined function '{}'", name));
                let ptr = fn_val.as_global_value().as_pointer_value();
                self.builder
                    .build_ptr_to_int(ptr, self.ctx.i64_type(), "func_addr")
                    .expect("ptr_to_int")
                    .as_basic_value_enum()
            }

            MirRValue::ClosureCall {
                closure,
                args,
                arg_types,
                ret_ty,
            } => {
                // 1. Get the closure pointer.
                let closure_ptr = self.load_operand(closure, allocas, locals);

                // 2. Fetch the packed function pointer via the runtime helper.
                let get_fn = self.runtime_funcs["talqor_closure_get_func"];
                let site = self
                    .builder
                    .build_call(get_fn, &[basic_to_meta(closure_ptr)], "cl_fn")
                    .expect("get func");
                let func_int = site
                    .try_as_basic_value()
                    .left()
                    .expect("closure get_func returns i64")
                    .into_int_value();

                // 3. Cast the i64 back to an opaque pointer.
                let fn_ptr_ty = self.ctx.ptr_type(AddressSpace::default());
                let fn_ptr = self
                    .builder
                    .build_int_to_ptr(func_int, fn_ptr_ty, "cl_ptr")
                    .expect("int_to_ptr");

                // 4. Build the indirect-call signature: (env_ptr, params...) -> ret.
                let mut sig_params: Vec<BasicMetadataTypeEnum<'ctx>> =
                    Vec::with_capacity(1 + arg_types.len());
                sig_params.push(BasicMetadataTypeEnum::IntType(self.ctx.i64_type()));
                for ty in arg_types {
                    sig_params.push(ty_to_llvm_meta(self.ctx, ty));
                }
                let fn_ty = fn_type_for(self.ctx, &sig_params, ret_ty);

                // 5. Collect args ([closure_ptr, user_args...]).
                let mut call_args: Vec<BasicMetadataValueEnum<'ctx>> =
                    Vec::with_capacity(1 + args.len());
                call_args.push(basic_to_meta(closure_ptr));
                for (a, aty) in args.iter().zip(arg_types.iter()) {
                    let expected = ty_to_llvm_basic(self.ctx, aty);
                    let v = self.load_operand_as(a, allocas, locals, expected);
                    call_args.push(basic_to_meta(v));
                }

                let site = self
                    .builder
                    .build_indirect_call(fn_ty, fn_ptr, &call_args, "cl_call")
                    .expect("indirect call");
                if *ret_ty == TyKind::Void {
                    self.ctx.i64_type().const_zero().as_basic_value_enum()
                } else {
                    site.try_as_basic_value()
                        .left()
                        .unwrap_or_else(|| self.ctx.i64_type().const_zero().as_basic_value_enum())
                }
            }

            MirRValue::PowInt(left, right) => {
                let l = self.load_operand_as(left, allocas, locals, self.ctx.i64_type().into());
                let r = self.load_operand_as(right, allocas, locals, self.ctx.i64_type().into());
                self.call_rt(
                    "talqor_pow_int",
                    &[basic_to_meta(l), basic_to_meta(r)],
                    false,
                )
            }

            MirRValue::PowFloat(left, right) => {
                let l = self.load_operand_as(left, allocas, locals, self.ctx.f64_type().into());
                let r = self.load_operand_as(right, allocas, locals, self.ctx.f64_type().into());
                self.call_rt(
                    "talqor_pow_float",
                    &[basic_to_meta(l), basic_to_meta(r)],
                    false,
                )
            }

            MirRValue::PrintInt(op) => {
                let v = self.load_operand_as(op, allocas, locals, self.ctx.i64_type().into());
                self.call_rt("talqor_print_int", &[basic_to_meta(v)], true);
                self.ctx.i64_type().const_zero().as_basic_value_enum()
            }
            MirRValue::PrintFloat(op) => {
                let v = self.load_operand_as(op, allocas, locals, self.ctx.f64_type().into());
                self.call_rt("talqor_print_float", &[basic_to_meta(v)], true);
                self.ctx.i64_type().const_zero().as_basic_value_enum()
            }
            MirRValue::PrintBool(op) => {
                let v = self.load_operand_as(op, allocas, locals, self.ctx.i64_type().into());
                self.call_rt("talqor_print_bool", &[basic_to_meta(v)], true);
                self.ctx.i64_type().const_zero().as_basic_value_enum()
            }
            MirRValue::PrintStr(op) => {
                let v = self.load_operand_as(op, allocas, locals, self.ctx.i64_type().into());
                self.call_rt("talqor_print_str", &[basic_to_meta(v)], true);
                self.ctx.i64_type().const_zero().as_basic_value_enum()
            }

            MirRValue::StrFromInt(op) => {
                let v = self.load_operand_as(op, allocas, locals, self.ctx.i64_type().into());
                self.call_rt("talqor_str_from_int", &[basic_to_meta(v)], false)
            }
            MirRValue::StrFromFloat(op) => {
                let v = self.load_operand_as(op, allocas, locals, self.ctx.f64_type().into());
                self.call_rt("talqor_str_from_float", &[basic_to_meta(v)], false)
            }
            MirRValue::StrConcat(a, b) => {
                let av = self.load_operand_as(a, allocas, locals, self.ctx.i64_type().into());
                let bv = self.load_operand_as(b, allocas, locals, self.ctx.i64_type().into());
                self.call_rt(
                    "talqor_str_concat",
                    &[basic_to_meta(av), basic_to_meta(bv)],
                    false,
                )
            }

            MirRValue::StringLit(s) => {
                // A private global array of bytes; pass its address + length
                // into the runtime. `build_global_string_ptr` already
                // null-terminates, but we pass the non-nul length explicitly
                // so the runtime honours it.
                let gs = self
                    .builder
                    .build_global_string_ptr(s, "str_lit")
                    .expect("global_string_ptr");
                let ptr = gs.as_pointer_value();
                let ptr_i64 = self
                    .builder
                    .build_ptr_to_int(ptr, self.ctx.i64_type(), "str_ptr")
                    .expect("ptr_to_int");
                let len = self.ctx.i64_type().const_int(s.len() as u64, false);
                self.call_rt(
                    "talqor_str_lit",
                    &[
                        basic_to_meta(ptr_i64.as_basic_value_enum()),
                        basic_to_meta(len.as_basic_value_enum()),
                    ],
                    false,
                )
            }

            MirRValue::ImmortalStringLit(s) => {
                // Cache the immortal `TalqorString*` in a module-internal `i64`
                // global slot so repeated calls to a function containing a
                // pooled literal allocate at most once for the process lifetime.
                let i64t = self.ctx.i64_type();
                let zero = i64t.const_zero();
                let cache_global = self.module.add_global(i64t, None, "immortal_lit_cache");
                cache_global.set_linkage(Linkage::Internal);
                cache_global.set_initializer(&zero);
                cache_global.set_alignment(8);
                let cache_ptr = cache_global.as_pointer_value();

                let cached = self
                    .builder
                    .build_load(i64t, cache_ptr, "immortal_cached")
                    .expect("load immortal cache")
                    .into_int_value();
                let is_init = self
                    .builder
                    .build_int_compare(IntPredicate::NE, cached, zero, "immortal_is_init")
                    .expect("immortal cmp");

                let function = self.current_function();
                let start_bb = self
                    .builder
                    .get_insert_block()
                    .expect("immortal insert block");
                let init_bb = self.ctx.append_basic_block(function, "immortal_init");
                let done_bb = self.ctx.append_basic_block(function, "immortal_done");
                self.builder
                    .build_conditional_branch(is_init, done_bb, init_bb)
                    .expect("immortal br");

                self.builder.position_at_end(init_bb);
                let gs = self
                    .builder
                    .build_global_string_ptr(s, "str_lit")
                    .expect("global_string_ptr");
                let ptr_i64 = self
                    .builder
                    .build_ptr_to_int(gs.as_pointer_value(), i64t, "str_ptr")
                    .expect("ptr_to_int");
                let len = i64t.const_int(s.len() as u64, false);
                let fresh = self
                    .call_rt(
                        "talqor_str_lit_immortal",
                        &[
                            basic_to_meta(ptr_i64.as_basic_value_enum()),
                            basic_to_meta(len.as_basic_value_enum()),
                        ],
                        false,
                    )
                    .into_int_value();
                let _ = self.builder.build_store(cache_ptr, fresh);
                let init_end = self
                    .builder
                    .get_insert_block()
                    .expect("immortal init end block");
                self.builder
                    .build_unconditional_branch(done_bb)
                    .expect("immortal init done");

                self.builder.position_at_end(done_bb);
                let phi = self
                    .builder
                    .build_phi(i64t, "immortal_handle")
                    .expect("immortal phi");
                phi.add_incoming(&[(&cached, start_bb), (&fresh, init_end)]);
                phi.as_basic_value()
            }

            MirRValue::StringBuilderAppendLiteral {
                builder: builder_op,
                text,
            } => {
                let builder_value =
                    self.load_operand_as(builder_op, allocas, locals, self.ctx.i64_type().into());
                let ptr_i64 = if text.is_empty() {
                    self.ctx.i64_type().const_zero()
                } else {
                    let gs = self
                        .builder
                        .build_global_string_ptr(text, "sb_lit")
                        .expect("global_string_ptr");
                    let ptr = gs.as_pointer_value();
                    self.builder
                        .build_ptr_to_int(ptr, self.ctx.i64_type(), "sb_lit_ptr")
                        .expect("ptr_to_int")
                };
                let len = self.ctx.i64_type().const_int(text.len() as u64, false);
                self.call_rt(
                    "talqor_intrinsic_string_builder_append_literal",
                    &[
                        basic_to_meta(builder_value),
                        basic_to_meta(ptr_i64.as_basic_value_enum()),
                        basic_to_meta(len.as_basic_value_enum()),
                    ],
                    false,
                )
            }
        }
    }

    /// Helper: fetch a runtime function by name, call it with the given
    /// pre-typed args, return its result (or i64 zero for void).
    fn call_rt(
        &self,
        name: &str,
        args: &[BasicMetadataValueEnum<'ctx>],
        void: bool,
    ) -> BasicValueEnum<'ctx> {
        let fn_val = *self
            .runtime_funcs
            .get(name)
            .unwrap_or_else(|| panic!("missing runtime function: {}", name));
        let site = self
            .builder
            .build_call(fn_val, args, name)
            .expect("call runtime");
        if void {
            self.ctx.i64_type().const_zero().as_basic_value_enum()
        } else {
            site.try_as_basic_value()
                .left()
                .unwrap_or_else(|| self.ctx.i64_type().const_zero().as_basic_value_enum())
        }
    }

    // --- Binary / unary ops ---

    fn emit_binary(
        &self,
        op: BinaryOp,
        l: BasicValueEnum<'ctx>,
        r: BasicValueEnum<'ctx>,
        _ty: TyKind,
    ) -> BasicValueEnum<'ctx> {
        use BinaryOp::*;

        let l_is_f = l.is_float_value();
        let r_is_f = r.is_float_value();
        let is_float_op = l_is_f || r_is_f;

        if is_float_op {
            if op == StrictEq && l_is_f != r_is_f {
                return self.ctx.i64_type().const_zero().as_basic_value_enum();
            }
            let lf = if l_is_f {
                l.into_float_value()
            } else {
                self.builder
                    .build_signed_int_to_float(l.into_int_value(), self.ctx.f64_type(), "itof")
                    .expect("itof")
            };
            let rf = if r_is_f {
                r.into_float_value()
            } else {
                self.builder
                    .build_signed_int_to_float(r.into_int_value(), self.ctx.f64_type(), "itof")
                    .expect("itof")
            };

            match op {
                Add => self
                    .builder
                    .build_float_add(lf, rf, "fadd")
                    .expect("fadd")
                    .as_basic_value_enum(),
                Sub => self
                    .builder
                    .build_float_sub(lf, rf, "fsub")
                    .expect("fsub")
                    .as_basic_value_enum(),
                Mul => self
                    .builder
                    .build_float_mul(lf, rf, "fmul")
                    .expect("fmul")
                    .as_basic_value_enum(),
                Div => self
                    .builder
                    .build_float_div(lf, rf, "fdiv")
                    .expect("fdiv")
                    .as_basic_value_enum(),
                Mod => self.call_rt(
                    "talqor_fmod",
                    &[
                        basic_to_meta(lf.as_basic_value_enum()),
                        basic_to_meta(rf.as_basic_value_enum()),
                    ],
                    false,
                ),
                Pow => {
                    // Should not reach here — MIR lowers Pow to PowFloat.
                    self.builder
                        .build_float_mul(lf, rf, "fmul_pow")
                        .expect("fmul")
                        .as_basic_value_enum()
                }
                Lt => self.fcmp_to_i64(FloatPredicate::OLT, lf, rf),
                Gt => self.fcmp_to_i64(FloatPredicate::OGT, lf, rf),
                Le => self.fcmp_to_i64(FloatPredicate::OLE, lf, rf),
                Ge => self.fcmp_to_i64(FloatPredicate::OGE, lf, rf),
                Eq | StrictEq => self.fcmp_to_i64(FloatPredicate::OEQ, lf, rf),
                Ne => self.fcmp_to_i64(FloatPredicate::UNE, lf, rf),
                And | Or | BitAnd | BitOr | BitXor | Shl | Shr => {
                    // Bitwise ops are not meaningful on f64; fall back to
                    // fadd so we still produce a valid value. MIR lowering
                    // never emits these for float operands.
                    self.builder
                        .build_float_add(lf, rf, "fallback")
                        .expect("fadd")
                        .as_basic_value_enum()
                }
            }
        } else {
            let li = l.into_int_value();
            let ri = r.into_int_value();
            match op {
                Add => self
                    .builder
                    .build_int_add(li, ri, "iadd")
                    .expect("iadd")
                    .as_basic_value_enum(),
                Sub => self
                    .builder
                    .build_int_sub(li, ri, "isub")
                    .expect("isub")
                    .as_basic_value_enum(),
                Mul => self
                    .builder
                    .build_int_mul(li, ri, "imul")
                    .expect("imul")
                    .as_basic_value_enum(),
                Div => self.emit_checked_sdiv(li, ri),
                Mod => self.emit_checked_srem(li, ri),
                Pow => {
                    // Should not reach here — MIR lowers Pow to PowInt.
                    self.builder
                        .build_int_mul(li, ri, "imul_pow")
                        .expect("imul")
                        .as_basic_value_enum()
                }
                BitAnd => self
                    .builder
                    .build_and(li, ri, "band")
                    .expect("band")
                    .as_basic_value_enum(),
                BitOr => self
                    .builder
                    .build_or(li, ri, "bor")
                    .expect("bor")
                    .as_basic_value_enum(),
                BitXor => self
                    .builder
                    .build_xor(li, ri, "bxor")
                    .expect("bxor")
                    .as_basic_value_enum(),
                Shl => {
                    let mask = self.ctx.i64_type().const_int(63, false);
                    let amt = self.builder.build_and(ri, mask, "shamt").expect("shamt");
                    self.builder
                        .build_left_shift(li, amt, "shl")
                        .expect("shl")
                        .as_basic_value_enum()
                }
                Shr => {
                    let mask = self.ctx.i64_type().const_int(63, false);
                    let amt = self.builder.build_and(ri, mask, "shamt").expect("shamt");
                    self.builder
                        .build_right_shift(li, amt, true, "ashr")
                        .expect("ashr")
                        .as_basic_value_enum()
                }
                Lt => self.icmp_to_i64(IntPredicate::SLT, li, ri),
                Gt => self.icmp_to_i64(IntPredicate::SGT, li, ri),
                Le => self.icmp_to_i64(IntPredicate::SLE, li, ri),
                Ge => self.icmp_to_i64(IntPredicate::SGE, li, ri),
                Eq | StrictEq => self.icmp_to_i64(IntPredicate::EQ, li, ri),
                Ne => self.icmp_to_i64(IntPredicate::NE, li, ri),
                And => self
                    .builder
                    .build_and(li, ri, "land")
                    .expect("and")
                    .as_basic_value_enum(),
                Or => self
                    .builder
                    .build_or(li, ri, "lor")
                    .expect("or")
                    .as_basic_value_enum(),
            }
        }
    }

    fn emit_unary(
        &self,
        op: UnaryOp,
        v: BasicValueEnum<'ctx>,
        _ty: TyKind,
    ) -> BasicValueEnum<'ctx> {
        match op {
            UnaryOp::Neg => {
                if v.is_float_value() {
                    self.builder
                        .build_float_neg(v.into_float_value(), "fneg")
                        .expect("fneg")
                        .as_basic_value_enum()
                } else {
                    let zero = self.ctx.i64_type().const_zero();
                    self.builder
                        .build_int_sub(zero, v.into_int_value(), "ineg")
                        .expect("ineg")
                        .as_basic_value_enum()
                }
            }
            UnaryOp::Not => {
                let zero = self.ctx.i64_type().const_zero();
                let cmp = self
                    .builder
                    .build_int_compare(IntPredicate::EQ, v.into_int_value(), zero, "iszero")
                    .expect("iszero");
                self.builder
                    .build_int_z_extend(cmp, self.ctx.i64_type(), "zext")
                    .expect("zext")
                    .as_basic_value_enum()
            }
            UnaryOp::BitNot => self
                .builder
                .build_not(v.into_int_value(), "bnot")
                .expect("bnot")
                .as_basic_value_enum(),
        }
    }

    fn icmp_to_i64(
        &self,
        pred: IntPredicate,
        l: inkwell::values::IntValue<'ctx>,
        r: inkwell::values::IntValue<'ctx>,
    ) -> BasicValueEnum<'ctx> {
        let cmp = self
            .builder
            .build_int_compare(pred, l, r, "icmp")
            .expect("icmp");
        self.builder
            .build_int_z_extend(cmp, self.ctx.i64_type(), "zext")
            .expect("zext")
            .as_basic_value_enum()
    }

    fn fcmp_to_i64(
        &self,
        pred: FloatPredicate,
        l: inkwell::values::FloatValue<'ctx>,
        r: inkwell::values::FloatValue<'ctx>,
    ) -> BasicValueEnum<'ctx> {
        let cmp = self
            .builder
            .build_float_compare(pred, l, r, "fcmp")
            .expect("fcmp");
        self.builder
            .build_int_z_extend(cmp, self.ctx.i64_type(), "zext")
            .expect("zext")
            .as_basic_value_enum()
    }

    fn emit_llvm_trap(&self) {
        let trap_fn = self.module.get_function("llvm.trap").unwrap_or_else(|| {
            let trap_ty = self.ctx.void_type().fn_type(&[], false);
            self.module.add_function("llvm.trap", trap_ty, None)
        });
        self.builder
            .build_call(trap_fn, &[], "")
            .expect("call llvm.trap");
        self.builder
            .build_unreachable()
            .expect("trap unreachable");
    }

    fn emit_llvm_expect_false(&self, cond: IntValue<'ctx>, name: &str) -> IntValue<'ctx> {
        let i1t = self.ctx.bool_type();
        let expect_fn = self.module.get_function("llvm.expect.i1").unwrap_or_else(|| {
            let ty = i1t.fn_type(&[i1t.into(), i1t.into()], false);
            self.module.add_function("llvm.expect.i1", ty, None)
        });
        self.builder
            .build_call(expect_fn, &[cond.into(), i1t.const_zero().into()], name)
            .expect("call llvm.expect.i1")
            .try_as_basic_value()
            .left()
            .expect("llvm.expect.i1 returns i1")
            .into_int_value()
    }

    fn emit_checked_sdiv(&self, li: IntValue<'ctx>, ri: IntValue<'ctx>) -> BasicValueEnum<'ctx> {
        if let Some(c) = ri.get_sign_extended_constant() {
            if c != 0 && c != -1 {
                return self
                    .builder
                    .build_int_signed_div(li, ri, "sdiv")
                    .expect("sdiv")
                    .as_basic_value_enum();
            }
        }

        let function = self.current_function();
        let i64t = self.ctx.i64_type();
        let zero = i64t.const_zero();
        let min_i64 = i64t.const_int(i64::MIN as u64, true);
        let neg_one = i64t.const_int((-1i64) as u64, true);

        let is_zero = self
            .builder
            .build_int_compare(IntPredicate::EQ, ri, zero, "sdiv_is_zero")
            .expect("sdiv zero compare");
        let is_min = self
            .builder
            .build_int_compare(IntPredicate::EQ, li, min_i64, "sdiv_is_min")
            .expect("sdiv min compare");
        let is_neg1 = self
            .builder
            .build_int_compare(IntPredicate::EQ, ri, neg_one, "sdiv_is_neg1")
            .expect("sdiv neg1 compare");
        let is_ovf = self
            .builder
            .build_and(is_min, is_neg1, "sdiv_is_ovf")
            .expect("sdiv ovf and");
        let should_trap_raw = self
            .builder
            .build_or(is_zero, is_ovf, "sdiv_should_trap")
            .expect("sdiv trap or");
        let should_trap = self.emit_llvm_expect_false(should_trap_raw, "sdiv_trap_unlikely");

        let trap_bb = self.ctx.append_basic_block(function, "sdiv_trap");
        let ok_bb = self.ctx.append_basic_block(function, "sdiv_ok");

        self.builder
            .build_conditional_branch(should_trap, trap_bb, ok_bb)
            .expect("sdiv guard branch");

        self.builder.position_at_end(trap_bb);
        self.emit_llvm_trap();

        self.builder.position_at_end(ok_bb);
        self.builder
            .build_int_signed_div(li, ri, "sdiv")
            .expect("sdiv")
            .as_basic_value_enum()
    }

    fn emit_checked_srem(&self, li: IntValue<'ctx>, ri: IntValue<'ctx>) -> BasicValueEnum<'ctx> {
        let i64t = self.ctx.i64_type();
        let zero = i64t.const_zero();
        if let Some(c) = ri.get_sign_extended_constant() {
            if c == -1 {
                return zero.as_basic_value_enum();
            }
            if c != 0 {
                return self
                    .builder
                    .build_int_signed_rem(li, ri, "srem")
                    .expect("srem")
                    .as_basic_value_enum();
            }
        }

        let function = self.current_function();
        let neg_one = i64t.const_int((-1i64) as u64, true);

        let is_zero_raw = self
            .builder
            .build_int_compare(IntPredicate::EQ, ri, zero, "srem_is_zero")
            .expect("srem zero compare");
        let is_zero = self.emit_llvm_expect_false(is_zero_raw, "srem_trap_unlikely");

        let trap_bb = self.ctx.append_basic_block(function, "srem_trap");
        let nonzero_bb = self.ctx.append_basic_block(function, "srem_nonzero");
        let div_bb = self.ctx.append_basic_block(function, "srem_div");
        let done_bb = self.ctx.append_basic_block(function, "srem_done");

        self.builder
            .build_conditional_branch(is_zero, trap_bb, nonzero_bb)
            .expect("srem zero branch");

        self.builder.position_at_end(trap_bb);
        self.emit_llvm_trap();

        self.builder.position_at_end(nonzero_bb);
        let is_neg1 = self
            .builder
            .build_int_compare(IntPredicate::EQ, ri, neg_one, "srem_is_neg1")
            .expect("srem neg1 compare");
        self.builder
            .build_conditional_branch(is_neg1, done_bb, div_bb)
            .expect("srem neg1 branch");
        let nonzero_end = self.builder.get_insert_block().expect("srem nonzero end");

        self.builder.position_at_end(div_bb);
        let rem = self
            .builder
            .build_int_signed_rem(li, ri, "srem")
            .expect("srem");
        self.builder
            .build_unconditional_branch(done_bb)
            .expect("srem div done");
        let div_end = self.builder.get_insert_block().expect("srem div end");

        self.builder.position_at_end(done_bb);
        let phi = self
            .builder
            .build_phi(i64t, "srem_res")
            .expect("srem phi");
        phi.add_incoming(&[(&zero, nonzero_end), (&rem, div_end)]);
        phi.as_basic_value()
    }

    // --- ARC cleanup ---

    #[allow(clippy::too_many_arguments)]
    fn emit_arc_cleanup(
        &self,
        allocas: &[PointerValue<'ctx>],
        locals: &[MirLocal],
        _num_params: usize,
        skip_local: Option<LocalId>,
        moved_locals: &std::collections::HashSet<LocalId>,
        mir: &MirModule,
        stack_analysis: &StackStructAnalysis,
        slot_ptrs: &HashMap<u32, PointerValue<'ctx>>,
    ) {
        let Some(release) = self.runtime_funcs.get("talqor_arc_release").copied() else {
            return;
        };
        let i64t = self.ctx.i64_type();
        for (i, local) in locals.iter().enumerate() {
            let lid = i as LocalId;
            if skip_local == Some(lid) {
                continue;
            }
            if moved_locals.contains(&lid) {
                continue;
            }
            if stack_analysis.stack_addr_locals.contains(&lid) {
                continue;
            }
            if i >= allocas.len() {
                break;
            }
            let Some(tag) = arc_cleanup_tag(&local.ty) else {
                continue;
            };
            let ptr_val = self
                .builder
                .build_load(i64t, allocas[i], "arc_load")
                .expect("arc load");
            let inline_eligible = self.codegen_cfg.inline_arc_fast_paths
                && (tag == runtime::TAG_OBJECT
                    || (tag == runtime::TAG_LIST && self.codegen_cfg.inline_list_release));
            if inline_eligible {
                self.emit_release_if_nonnull(tag, ptr_val.into_int_value());
            } else {
                let tag_val = i64t.const_int(tag as u64, true).as_basic_value_enum();
                self.builder
                    .build_call(
                        release,
                        &[basic_to_meta(tag_val), basic_to_meta(ptr_val)],
                        "arc_rel",
                    )
                    .expect("arc call");
            }
        }

        // Release ARC-managed and dynamically-tagged fields inside stack-allocated value structs
        // while staying in LLVM's `ptr` domain so unescaped slots remain 100% SROA-promotable.
        for desc in &stack_analysis.slots {
            let Some(&slot_ptr) = slot_ptrs.get(&desc.slot_id) else {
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
                let field_ptr = self.gep_i8(slot_ptr, byte_offset, "arc_slot_field_ptr");
                let inner_ptr = self
                    .builder
                    .build_load(i64t, field_ptr, "arc_slot_ptr")
                    .expect("load stack struct arc slot")
                    .into_int_value();
                let inline_slot_eligible = !is_dyn
                    && self.codegen_cfg.inline_arc_fast_paths
                    && (tag_or_dyn == runtime::TAG_OBJECT
                        || (tag_or_dyn == runtime::TAG_LIST
                            && self.codegen_cfg.inline_list_release));
                if inline_slot_eligible {
                    self.emit_release_if_nonnull(tag_or_dyn, inner_ptr);
                    continue;
                }
                let function = self.current_function();
                let zero = i64t.const_zero();
                let is_nonnull = self
                    .builder
                    .build_int_compare(IntPredicate::NE, inner_ptr, zero, "arc_slot_nonnull")
                    .expect("arc slot nonnull");
                let rel_bb = self.ctx.append_basic_block(function, "arc_slot_rel");
                let next_bb = self.ctx.append_basic_block(function, "arc_slot_next");
                self.builder
                    .build_conditional_branch(is_nonnull, rel_bb, next_bb)
                    .expect("arc slot br");

                self.builder.position_at_end(rel_bb);
                let tag_val = if is_dyn {
                    let tag_ptr = self.gep_i8(slot_ptr, byte_offset + 8, "arc_slot_dyn_tag_ptr");
                    self.builder
                        .build_load(i64t, tag_ptr, "arc_slot_dyn_tag")
                        .expect("load stack struct dyn tag")
                } else {
                    i64t.const_int(tag_or_dyn as u64, true)
                        .as_basic_value_enum()
                };
                self.builder
                    .build_call(
                        release,
                        &[
                            basic_to_meta(tag_val),
                            basic_to_meta(inner_ptr.as_basic_value_enum()),
                        ],
                        "arc_slot_rel_call",
                    )
                    .expect("arc slot release call");
                self.builder
                    .build_unconditional_branch(next_bb)
                    .expect("arc slot next br");

                self.builder.position_at_end(next_bb);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Helpers: types + coercions + LLVM 18 pointer/TBAA eligibility
// ---------------------------------------------------------------------------

fn llvm_promoted_ptr_deref_bytes(
    ty: &TyKind,
    layouts: &BTreeMap<String, MirTypeLayout>,
) -> Option<u64> {
    match ty {
        TyKind::Class(name) => {
            let layout = layouts.get(name)?;
            if layout.is_structure {
                None
            } else {
                Some(layout.byte_size.max(runtime::TALQOR_OBJ_HEADER_BYTES) as u64)
            }
        }
        TyKind::Nullable(inner) => match inner.non_null() {
            TyKind::Class(name) => {
                let layout = layouts.get(name)?;
                if layout.is_structure {
                    Some((runtime::TALQOR_OBJ_HEADER_BYTES + layout.num_slots * 8) as u64)
                } else {
                    Some(layout.byte_size.max(runtime::TALQOR_OBJ_HEADER_BYTES) as u64)
                }
            }
            TyKind::List(_) => Some(TALQOR_LIST_DEREF_BYTES),
            TyKind::Object => Some(runtime::TALQOR_OBJ_HEADER_BYTES as u64),
            _ => None,
        },
        TyKind::List(_) => Some(TALQOR_LIST_DEREF_BYTES),
        TyKind::Object => Some(runtime::TALQOR_OBJ_HEADER_BYTES as u64),
        _ => None,
    }
}

fn heap_base_deref_bytes(
    base_op: &MirOperand,
    locals: &[MirLocal],
    mir: &MirModule,
    stack_analysis: &StackStructAnalysis,
    ptr_offset_locals: &HashSet<LocalId>,
) -> Option<u64> {
    let MirOperand::Local(base_id) = base_op else {
        return None;
    };
    if stack_analysis.direct_slot_of(*base_id).is_some()
        || stack_analysis.stack_addr_locals.contains(base_id)
        || ptr_offset_locals.contains(base_id)
    {
        return None;
    }
    let local = locals.get(*base_id as usize)?;
    match local.ty.non_null() {
        TyKind::Class(class_name) => {
            let layout = mir.type_layouts.get(class_name)?;
            if layout.is_structure {
                if matches!(local.ty, TyKind::Nullable(_)) {
                    Some((runtime::TALQOR_OBJ_HEADER_BYTES + layout.num_slots * 8) as u64)
                } else {
                    None
                }
            } else {
                Some(layout.byte_size.max(runtime::TALQOR_OBJ_HEADER_BYTES) as u64)
            }
        }
        TyKind::Object => Some(runtime::TALQOR_OBJ_HEADER_BYTES as u64),
        _ => None,
    }
}

fn collect_ptr_offset_locals(func: &MirFunction) -> HashSet<LocalId> {
    let mut derived = HashSet::new();
    for block in &func.blocks {
        for stmt in &block.stmts {
            let MirStmt::Assign(dst, MirRValue::RuntimeCall { func: name, .. }) = stmt else {
                continue;
            };
            if backend_runtime_fast_path(name) == Some(BackendRuntimeFastPath::PtrOffset) {
                derived.insert(*dst);
            }
        }
    }
    if derived.is_empty() {
        return derived;
    }
    let mut changed = true;
    while changed {
        changed = false;
        for block in &func.blocks {
            for stmt in &block.stmts {
                let MirStmt::Assign(dst, MirRValue::Use(MirOperand::Local(src))) = stmt else {
                    continue;
                };
                if derived.contains(src) && derived.insert(*dst) {
                    changed = true;
                }
            }
        }
    }
    derived
}

fn ty_to_llvm_basic<'ctx>(ctx: &'ctx Context, ty: &TyKind) -> BasicTypeEnum<'ctx> {
    match ty {
        TyKind::Float64 => ctx.f64_type().into(),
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
        | TyKind::Tensor
        | TyKind::Closure
        | TyKind::Iterator
        | TyKind::Exception
        | TyKind::Task
        | TyKind::PyObject => ctx.i64_type().into(),
    }
}

fn ty_to_llvm_meta<'ctx>(ctx: &'ctx Context, ty: &TyKind) -> BasicMetadataTypeEnum<'ctx> {
    match ty_to_llvm_basic(ctx, ty) {
        BasicTypeEnum::IntType(t) => BasicMetadataTypeEnum::IntType(t),
        BasicTypeEnum::FloatType(t) => BasicMetadataTypeEnum::FloatType(t),
        other => panic!("unexpected basic type in ty_to_llvm_meta: {:?}", other),
    }
}

fn fn_type_for<'ctx>(
    ctx: &'ctx Context,
    params: &[BasicMetadataTypeEnum<'ctx>],
    return_ty: &TyKind,
) -> FunctionType<'ctx> {
    match return_ty {
        TyKind::Void => ctx.void_type().fn_type(params, false),
        _ => match ty_to_llvm_basic(ctx, return_ty) {
            BasicTypeEnum::IntType(t) => t.fn_type(params, false),
            BasicTypeEnum::FloatType(t) => t.fn_type(params, false),
            other => panic!("unexpected return basic type: {:?}", other),
        },
    }
}

fn zero_value<'ctx>(ctx: &'ctx Context, ty: &TyKind) -> BasicValueEnum<'ctx> {
    match ty {
        TyKind::Float64 => ctx.f64_type().const_zero().as_basic_value_enum(),
        _ => ctx.i64_type().const_zero().as_basic_value_enum(),
    }
}

/// Reinterpret-cast a basic value to `expected`, matching Cranelift's
/// i64<->f64 bitcast behaviour (same 64-bit width).
fn coerce_basic<'ctx>(
    builder: &Builder<'ctx>,
    val: BasicValueEnum<'ctx>,
    expected: BasicTypeEnum<'ctx>,
) -> BasicValueEnum<'ctx> {
    let actual = val.get_type();
    if actual == expected {
        return val;
    }
    match (actual, expected) {
        (BasicTypeEnum::IntType(_), BasicTypeEnum::FloatType(ft)) => {
            builder.build_bit_cast(val, ft, "i2f").expect("bitcast i2f")
        }
        (BasicTypeEnum::FloatType(_), BasicTypeEnum::IntType(it)) => {
            builder.build_bit_cast(val, it, "f2i").expect("bitcast f2i")
        }
        _ => val,
    }
}

fn basic_to_meta<'ctx>(v: BasicValueEnum<'ctx>) -> BasicMetadataValueEnum<'ctx> {
    v.into()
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

fn find_clang() -> Option<PathBuf> {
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

        let mir = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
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

        let mir = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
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
    peer: CycleNode?
    val: int
}

class WeakHolder {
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

        assert_eq!(super::TALQOR_OBJ_VTABLE_PTR_OFFSET, 16);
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

        assert_eq!(super::TALQOR_LIST_FLAGS_OFFSET, 40);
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
                name: "Node".into(),
                type_id: 4101,
                is_structure: false,
                header_bytes: 24,
                num_slots: 3,
                byte_size: 48,
                flags: 0,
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
                ],
                terminator: Some(MirTerminator::Return(MirOperand::Local(1))),
            }],
            moved_locals: HashSet::from([0, 1, 2, 3]),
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
}
