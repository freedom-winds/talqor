//! Milestone 3C `LowModule` preparation engine & explicit ARC exit-cleanup lowering.
//!
//! Replaces the legacy `scalar_low_to_backend_mir` round-trip adapter, backend
//! `StackStructAnalysis`, and backend implicit `emit_arc_cleanup` / `moved_locals`
//! magic so both Cranelift (`codegen/low_clif.rs`) and LLVM 18 (`codegen/low_llvm.rs`)
//! consume a single verified [`LowModule`] directly with `LowMIR coverage = 100%`
//! and `fallback = 0`.
//!
//! Unreferenced by `mir/mod.rs` and `mir/low.rs` until `3B COMMITTED`; wired in
//! Milestone 3C Wave 1 alongside the `#60` + `#86` `low.rs` struct/op additions
//! (`LowOp::{StackSlotAddr, ArcRelease, ReleaseStackSlot}`, `LowFunction` sidecar
//! fields, `LowSignature::{is_sret, sret_byte_size}`, and `pub use low_prepare::*`).

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::time::Instant;

use sha2::{Digest, Sha256};

use crate::hir::{HirExternFunction, TyKind};
use crate::mir::low::{
    verify_type_layouts, ArgumentAccess, BoundsUpperSource, CallConvention,
    InlineStructMutationBarrier, LowBlock, LowCallee, LowEffectDefinition, LowEffectFlow,
    LowEffectKind, LowEffectParam, LowEffectValue, LowFunction, LowInstruction, LowOp, LowOperand,
    LowOperandKind, LowPointerKind, LowProof, LowProofDefinition, LowProofId, LowProofKind,
    LowTerminator, LowType, LowValue, LowValueDefinition, LowValueId, ModuleCallAbiMap,
    ParamOwnership, PtrOffsetOrigin, ReturnOwnership, SsccCompileStats, TaskOp, TextOp,
    SCC_ID_UNIVERSAL,
};
use crate::mir::mid::{MidEffectId, MidFunction, MidOperandKind, MidValueDefinition, MidValueId};
use crate::mir::opt::{
    analyze_and_attach_witnesses_timed, analyze_br_live_root_filtered_releases,
    audit_function_tcb, compute_type_sccs, BrLiveRootFilterStats, MidBceProof,
    MidBoundsUpperSource, SiteTcbAudit, TypeSccGraph, RULE_BIT_DIFFSCC, RULE_BIT_FRESH,
    RULE_BIT_LEAF, RULE_BIT_UNIQUE,
};
use crate::mir::{
    BlockId, LocalId, MirBlock, MirFieldStorageKind, MirFunction, MirModule, MirOperand,
    MirTerminator, MirTypeLayout,
};

/// Headerless, 8-byte-aligned stack-allocated value `struct` slot promoted out of
/// `talqor_intrinsic_struct_stack_alloc(slot_id, type_id, byte_size)`.
///
/// Backends allocate and zero-initialize every word of each slot **once** in the
/// function entry prologue (never re-zeroed on repeated `StackSlotAddr` execution).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct LowStackSlot {
    pub slot_id: u32,
    pub type_id: i64,
    pub byte_size: u32,
    /// Cached `!layout.arc_and_dynamic_slot_byte_offsets().is_empty()`.
    pub has_arc_or_dynamic_fields: bool,
}

impl LowStackSlot {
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

/// Module-wide descriptor for a mutable strong heap store site whose SSCC store
/// barrier may execute at runtime (lowered to `.rodata` `TalqorWitnessSiteDesc`
/// under `--sscc-diag-cycles`; diagnostic hint only — never auto-rewrites source).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LowWitnessSiteDesc {
    pub site_id: u32,
    pub function: String,
    pub block_id: BlockId,
    pub inst_idx: usize,
    pub is_inline_struct: bool,
    pub owner_type: Option<String>,
    pub field_or_op: String,
    pub file: String,
    pub line: u32,
    pub col: u32,
    /// True iff the store targets a nominal `class` `ArcPtr` field (eligible for `weak field: C?`).
    pub suggest_weak: bool,
}

/// Verified, backend-independent module hand-off consumed directly by Cranelift and LLVM.
#[derive(Debug, Clone)]
pub struct LowModule {
    pub functions: Vec<LowFunction>,
    pub externs: Vec<HirExternFunction>,
    pub type_layouts: BTreeMap<String, MirTypeLayout>,
    pub call_abis: ModuleCallAbiMap,
    pub witness_sites: Vec<LowWitnessSiteDesc>,
    pub sscc_compile_stats: SsccCompileStats,
    /// Per-`site_id` static hazard flags (`HAZARD_SITE_*`) populated when `--sscc-hazard-shadow` is active.
    pub hazard_site_flags: Vec<u64>,
}

impl LowModule {
    pub fn type_layout_by_id(&self, type_id: i64) -> Option<&MirTypeLayout> {
        self.type_layouts
            .values()
            .find(|layout| layout.type_id == type_id)
    }
}

/// Compile-time SSCC write-barrier elision policy
/// (`--sscc-elision=full|type-local-ownership|type-scc-leaf-fresh|type-scc-leaf|type-scc|none`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum SsccElisionMode {
    /// Default (Arm D): all 4 rules (`LeafVal > DiffScc > FreshDisjoint > UniqueOwnedDisjoint`)
    /// with production inter-procedural call summaries.
    #[default]
    Full,
    /// Phase 7B Arm C (`type_and_local_ownership`): `DiffScc + LeafVal` plus strictly
    /// intra-procedural ownership proofs (masks inter-procedural `call_abis` summaries
    /// conservatively: `ArgumentAccess -> Capture`, `returns_fresh -> false`).
    TypeLocalOwnership,
    /// Phase 5B tier 4: `DiffScc + LeafVal + FreshDisjoint` (omits `UniqueOwnedDisjoint`).
    TypeSccLeafFresh,
    /// Phase 5B tier 3 / Phase 7B Arm B (`type_only`): `DiffScc + LeafVal` (pure type layer; omits ownership rules).
    TypeSccLeaf,
    /// Ablation Config G / Phase 5B tier 2: rule 2 (`DiffScc` type-SCC elision) only;
    /// skips `LeafVal`, `TagCommit` leaf check, `FreshDisjoint`, and `UniqueOwnedDisjoint`.
    TypeSccOnly,
    /// Ablation Config F / Phase 7B Arm A (`force_all`, `--no-sscc-elision` / `--sscc-elision=none`): emit 0 proofs.
    Off,
}

impl SsccElisionMode {
    pub const fn as_cli_value(self) -> &'static str {
        match self {
            Self::Full => "full",
            Self::TypeLocalOwnership => "type-local-ownership",
            Self::TypeSccLeafFresh => "type-scc-leaf-fresh",
            Self::TypeSccLeaf => "type-scc-leaf",
            Self::TypeSccOnly => "type-scc",
            Self::Off => "none",
        }
    }

    pub fn from_cli_value(value: &str) -> Option<Self> {
        match value {
            "full" => Some(Self::Full),
            "type-local-ownership" | "local-only" => Some(Self::TypeLocalOwnership),
            "type-scc-leaf-fresh" => Some(Self::TypeSccLeafFresh),
            "type-scc-leaf" => Some(Self::TypeSccLeaf),
            "type-scc" => Some(Self::TypeSccOnly),
            "none" => Some(Self::Off),
            _ => None,
        }
    }

    pub const fn is_enabled(self) -> bool {
        !matches!(self, Self::Off)
    }

    pub const fn allows_leaf(self) -> bool {
        matches!(
            self,
            Self::Full | Self::TypeLocalOwnership | Self::TypeSccLeafFresh | Self::TypeSccLeaf
        )
    }

    pub const fn allows_fresh(self) -> bool {
        matches!(
            self,
            Self::Full | Self::TypeLocalOwnership | Self::TypeSccLeafFresh
        )
    }

    pub const fn allows_unique(self) -> bool {
        matches!(self, Self::Full | Self::TypeLocalOwnership)
    }

    /// True when inter-procedural `call_abis` summaries (`ArgumentAccess` non-capture and
    /// `returns_fresh`) may be consulted during witness proof admission.
    pub const fn allows_interproc_call_summaries(self) -> bool {
        !matches!(self, Self::TypeLocalOwnership)
    }
}

/// Configuration for [`prepare_low_module`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LowPrepareOptions {
    /// Compile-time SSCC write-barrier elision mode (`full` / `type-scc` / `none`).
    /// When `Off` (`--no-sscc-elision`), every store site is counted as `emitted`
    /// and carries no witness.
    pub sscc_elision_mode: SsccElisionMode,
    /// When `true`, record a [`LowWitnessSiteDesc`] for every store site (even witnessed
    /// ones); when `false`, record only un-witnessed sites that may invoke a runtime barrier.
    pub collect_all_witness_sites: bool,
    /// When `true`, attempt to attach supplied [`MidBceProof`] records as verified
    /// [`LowProofKind::IndVarBounds`] proofs and index them in `bounds_proof_by_site`.
    pub attach_bce_proofs: bool,
}

impl Default for LowPrepareOptions {
    fn default() -> Self {
        Self {
            sscc_elision_mode: SsccElisionMode::Full,
            collect_all_witness_sites: false,
            attach_bce_proofs: true,
        }
    }
}

/// Phase Fix-5A Experiment 4 hazard instrumentation & deliberately unsafe ablation toggles
/// for [`prepare_low_module_with_hazards`].
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct LowPrepareHazardOptions {
    pub sscc_unsafe_hazard: Option<crate::SsccUnsafeHazard>,
    pub sscc_hazard_shadow: bool,
}

/// Microsecond breakdown of one `prepare_low_module*` invocation (Stage Fix-7B Experiment B).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct LowPrepareTimings {
    pub type_scc_us: u64,
    pub lower_pre_witness_us: u64,
    pub acyclic_witness_us: u64,
    pub low_verify_us: u64,
    pub br_filter_us: u64,
    pub total_us: u64,
}

impl LowPrepareTimings {
    pub fn total_ms(self) -> f64 {
        self.total_us as f64 / 1000.0
    }

    pub fn low_verifier_ms(self) -> f64 {
        self.low_verify_us as f64 / 1000.0
    }

    pub fn acyclic_witness_ms(self) -> f64 {
        self.acyclic_witness_us as f64 / 1000.0
    }

    pub fn type_scc_ms(self) -> f64 {
        self.type_scc_us as f64 / 1000.0
    }

    pub fn to_json(self) -> serde_json::Value {
        serde_json::json!({
            "type_scc_us": self.type_scc_us,
            "lower_pre_witness_us": self.lower_pre_witness_us,
            "acyclic_witness_us": self.acyclic_witness_us,
            "low_verify_us": self.low_verify_us,
            "br_filter_us": self.br_filter_us,
            "total_us": self.total_us,
        })
    }
}

/// Snapshot of the most recent compilation's front-end, MIR, Call-1 (`verify_persistent_ir`),
/// and Call-2 (`codegen`) `LowPrepareTimings` for `--timings` and `--build-report-json`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct CompileStageTimingsSnapshot {
    pub parse_hir_us: u64,
    pub mir_build_us: u64,
    pub mir_optimize_us: u64,
    pub verify_persistent_ir: LowPrepareTimings,
    pub codegen: LowPrepareTimings,
}

impl CompileStageTimingsSnapshot {
    pub fn total_low_prepare_us(self) -> u64 {
        self.verify_persistent_ir
            .total_us
            .saturating_add(self.codegen.total_us)
    }

    pub fn total_low_verify_us(self) -> u64 {
        self.verify_persistent_ir
            .low_verify_us
            .saturating_add(self.codegen.low_verify_us)
    }

    pub fn total_acyclic_witness_us(self) -> u64 {
        self.verify_persistent_ir
            .acyclic_witness_us
            .saturating_add(self.codegen.acyclic_witness_us)
    }

    pub fn total_type_scc_us(self) -> u64 {
        self.verify_persistent_ir
            .type_scc_us
            .saturating_add(self.codegen.type_scc_us)
    }

    pub fn parse_hir_ms(self) -> f64 {
        self.parse_hir_us as f64 / 1000.0
    }

    pub fn mir_build_ms(self) -> f64 {
        self.mir_build_us as f64 / 1000.0
    }

    pub fn mir_optimize_ms(self) -> f64 {
        self.mir_optimize_us as f64 / 1000.0
    }

    pub fn low_prepare_ms(self) -> f64 {
        self.total_low_prepare_us() as f64 / 1000.0
    }

    pub fn low_verifier_ms(self) -> f64 {
        self.total_low_verify_us() as f64 / 1000.0
    }

    pub fn acyclic_witness_ms(self) -> f64 {
        self.total_acyclic_witness_us() as f64 / 1000.0
    }

    pub fn type_scc_ms(self) -> f64 {
        self.total_type_scc_us() as f64 / 1000.0
    }
}

std::thread_local! {
    static LAST_COMPILE_TIMINGS: RefCell<CompileStageTimingsSnapshot> =
        const { RefCell::new(CompileStageTimingsSnapshot {
            parse_hir_us: 0,
            mir_build_us: 0,
            mir_optimize_us: 0,
            verify_persistent_ir: LowPrepareTimings {
                type_scc_us: 0,
                lower_pre_witness_us: 0,
                acyclic_witness_us: 0,
                low_verify_us: 0,
                br_filter_us: 0,
                total_us: 0,
            },
            codegen: LowPrepareTimings {
                type_scc_us: 0,
                lower_pre_witness_us: 0,
                acyclic_witness_us: 0,
                low_verify_us: 0,
                br_filter_us: 0,
                total_us: 0,
            },
        }) };
}

pub fn reset_last_compile_timings() {
    let _ = LAST_COMPILE_TIMINGS.try_with(|c| {
        *c.borrow_mut() = CompileStageTimingsSnapshot::default();
    });
}

pub fn record_frontend_timings(parse_hir_us: u64, mir_build_us: u64, mir_optimize_us: u64) {
    let _ = LAST_COMPILE_TIMINGS.try_with(|c| {
        let mut s = c.borrow_mut();
        s.parse_hir_us = parse_hir_us;
        s.mir_build_us = mir_build_us;
        s.mir_optimize_us = mir_optimize_us;
    });
}

pub fn record_verify_persistent_ir_timings(timings: LowPrepareTimings) {
    let _ = LAST_COMPILE_TIMINGS.try_with(|c| {
        c.borrow_mut().verify_persistent_ir = timings;
    });
}

pub fn record_codegen_low_prepare_timings(timings: LowPrepareTimings) {
    let _ = LAST_COMPILE_TIMINGS.try_with(|c| {
        c.borrow_mut().codegen = timings;
    });
}

pub fn snapshot_last_compile_timings() -> CompileStageTimingsSnapshot {
    LAST_COMPILE_TIMINGS
        .try_with(|c| *c.borrow())
        .unwrap_or_default()
}

/// Lower and verify every function in `source` into a [`LowModule`] without mutating
/// `source` or global codegen counters (callers such as `prepare_module_for_codegen`
/// update cumulative counters; `summarize_module_for_codegen` inspects without mutating).
///
/// Guarantees `LowMIR coverage = 100%` and `fallback = 0`: any invariant violation
/// returns an explicit `Err` rather than silently retaining Semantic MIR.
pub fn prepare_low_module(
    source: &MirModule,
    call_abis: Option<&ModuleCallAbiMap>,
    bce_proofs: Option<&BTreeMap<String, Vec<MidBceProof>>>,
    options: LowPrepareOptions,
) -> Result<LowModule, String> {
    prepare_low_module_with_hazards(
        source,
        call_abis,
        bce_proofs,
        options,
        LowPrepareHazardOptions::default(),
    )
}

/// Lower and verify every function in `source` into a [`LowModule`] with optional
/// Phase Fix-5A Experiment 4 hazard shadow instrumentation or unsafe hazard mode.
pub fn prepare_low_module_with_hazards(
    source: &MirModule,
    call_abis: Option<&ModuleCallAbiMap>,
    bce_proofs: Option<&BTreeMap<String, Vec<MidBceProof>>>,
    options: LowPrepareOptions,
    hazard_options: LowPrepareHazardOptions,
) -> Result<LowModule, String> {
    let (low_mod, _) = prepare_low_module_with_hazards_and_timings(
        source,
        call_abis,
        bce_proofs,
        options,
        hazard_options,
        false,
    )?;
    Ok(low_mod)
}

/// Timed variant of [`prepare_low_module_with_hazards`] returning [`LowPrepareTimings`]
/// and supporting the opt-in Experiment B `skip_low_verifier` (`--no-low-verifier`) ablation.
pub fn prepare_low_module_with_hazards_and_timings(
    source: &MirModule,
    call_abis: Option<&ModuleCallAbiMap>,
    bce_proofs: Option<&BTreeMap<String, Vec<MidBceProof>>>,
    options: LowPrepareOptions,
    hazard_options: LowPrepareHazardOptions,
    skip_low_verifier: bool,
) -> Result<(LowModule, LowPrepareTimings), String> {
    let total_t0 = Instant::now();
    let mut timings = LowPrepareTimings::default();

    verify_type_layouts(&source.type_layouts)
        .map_err(|err| format!("LowMIR type layout verification: {err}"))?;
    let scc_t0 = Instant::now();
    let sccs = compute_type_sccs(&source.type_layouts);
    timings.type_scc_us = scc_t0.elapsed().as_micros().min(u64::MAX as u128) as u64;

    let extern_names: HashSet<&str> = source.externs.iter().map(|e| e.name.as_str()).collect();
    let func_param_tys: HashMap<&str, &[TyKind]> = source
        .functions
        .iter()
        .map(|f| (f.name.as_str(), f.sig.params.as_slice()))
        .collect();
    let layout_by_id: HashMap<i64, &MirTypeLayout> = source
        .type_layouts
        .values()
        .map(|layout| (layout.type_id, layout))
        .collect();

    let mut functions = Vec::with_capacity(source.functions.len());
    let mut witness_sites = Vec::new();
    let mut sscc_compile_stats = SsccCompileStats::ZERO;

    for orig_func in &source.functions {
        let fn_bce = if options.attach_bce_proofs {
            bce_proofs.and_then(|map| map.get(&orig_func.name).map(Vec::as_slice))
        } else {
            None
        };
        let (low, stats) = prepare_single_function(
            orig_func,
            &source.type_layouts,
            &layout_by_id,
            &extern_names,
            &func_param_tys,
            &sccs,
            call_abis,
            fn_bce,
            options,
            hazard_options,
            skip_low_verifier,
            &mut witness_sites,
            &mut timings,
        )?;
        sscc_compile_stats.merge(stats);
        functions.push(low);
    }

    let hazard_site_flags = if hazard_options.sscc_hazard_shadow {
        let mut table = vec![0u64; witness_sites.len()];
        for func in &functions {
            for (&(bid, ii), &flags) in &func.hazard_site_flags {
                if let Some(&sid) = func.site_id_by_inst.get(&(bid, ii)) {
                    if let Some(slot) = table.get_mut(sid as usize) {
                        *slot = flags;
                    }
                }
            }
        }
        table
    } else {
        Vec::new()
    };

    timings.total_us = total_t0.elapsed().as_micros().min(u64::MAX as u128) as u64;

    Ok((
        LowModule {
            functions,
            externs: source.externs.clone(),
            type_layouts: source.type_layouts.clone(),
            call_abis: call_abis.cloned().unwrap_or_default(),
            witness_sites,
            sscc_compile_stats,
            hazard_site_flags,
        },
        timings,
    ))
}

/// Apply Joisha ISMM 2007 §3.4 conservative live-root filtering (`--br-live-root-filter`)
/// across all functions of a prepared [`LowModule`], re-verifying every modified function.
pub fn apply_br_live_root_filter(
    low_mod: &mut LowModule,
    call_abis: Option<&ModuleCallAbiMap>,
) -> Result<BrLiveRootFilterStats, String> {
    let (stats, _, _) = apply_br_live_root_filter_with_options(low_mod, call_abis, false)?;
    Ok(stats)
}

/// Timed variant of [`apply_br_live_root_filter`] returning `(stats, br_filter_us, low_verify_us)`.
pub fn apply_br_live_root_filter_with_options(
    low_mod: &mut LowModule,
    call_abis: Option<&ModuleCallAbiMap>,
    skip_low_verifier: bool,
) -> Result<(BrLiveRootFilterStats, u64, u64), String> {
    let mut total = BrLiveRootFilterStats::ZERO;
    let mut filter_us = 0u64;
    let mut verify_us = 0u64;
    let abis_ref = call_abis.unwrap_or(&low_mod.call_abis);
    for func in &mut low_mod.functions {
        let f_t0 = Instant::now();
        let (filtered, stats) = analyze_br_live_root_filtered_releases(func, Some(abis_ref));
        func.br_live_root_filtered_releases = filtered;
        filter_us = filter_us.saturating_add(f_t0.elapsed().as_micros().min(u64::MAX as u128) as u64);
        if !skip_low_verifier {
            let v_t0 = Instant::now();
            func.verify().map_err(|err| {
                format!("LowMIR BR live-root filter verification '{}': {err}", func.name)
            })?;
            verify_us =
                verify_us.saturating_add(v_t0.elapsed().as_micros().min(u64::MAX as u128) as u64);
        }
        total.merge(stats);
    }
    Ok((total, filter_us, verify_us))
}

/// Convenience wrapper running [`prepare_low_module`] followed optionally by [`apply_br_live_root_filter`].
pub fn prepare_low_module_with_br_filter(
    source: &MirModule,
    call_abis: Option<&ModuleCallAbiMap>,
    bce_proofs: Option<&BTreeMap<String, Vec<MidBceProof>>>,
    options: LowPrepareOptions,
    enable_br_live_root_filter: bool,
) -> Result<LowModule, String> {
    let mut low_mod = prepare_low_module(source, call_abis, bce_proofs, options)?;
    if enable_br_live_root_filter {
        let _ = apply_br_live_root_filter(&mut low_mod, call_abis)?;
    }
    Ok(low_mod)
}

#[allow(clippy::too_many_arguments)]
fn lower_function_pre_witness(
    orig_func: &MirFunction,
    type_layouts: &BTreeMap<String, MirTypeLayout>,
    layout_by_id: &HashMap<i64, &MirTypeLayout>,
    extern_names: &HashSet<&str>,
    func_param_tys: &HashMap<&str, &[TyKind]>,
    sccs: &TypeSccGraph,
    call_abis: Option<&ModuleCallAbiMap>,
    fn_bce: Option<&[MidBceProof]>,
    witness_sites: &mut Vec<LowWitnessSiteDesc>,
) -> Result<(MidFunction, LowFunction, u64), String> {
    let (normalized, cfg_changed) = normalize_mir_cfg_for_low_with_flag(orig_func);
    let returned_source_locals = capture_returned_source_locals(&normalized);

    let mid = MidFunction::from_mir(&normalized)
        .map_err(|err| format!("MidMIR lowering '{}': {err}", orig_func.name))?;
    let mut low = LowFunction::from_mid_with_abis(&mid, type_layouts, call_abis)
        .map_err(|err| format!("LowMIR lowering '{}': {err}", orig_func.name))?;

    // Flag hidden `sret` ABI (`mir/mod.rs:908-986`: param 0 `__sret: Int64`, `return_ty == Void`).
    if mid
        .source_locals
        .first()
        .is_some_and(|local| local.name == "__sret")
        && low.signature.return_ty == LowType::Void
        && !low.signature.params.is_empty()
    {
        low.signature.is_sret = true;
        low.signature.sret_byte_size = None;
    }

    rewrite_extern_call_conventions(&mut low, extern_names);

    let stack_addr_values = collect_stack_slots_and_rewrite_addrs(&mut low, layout_by_id)
        .map_err(|err| format!("LowMIR stack slots '{}': {err}", orig_func.name))?;

    let ptr_offset_origins = compute_ptr_offset_origins(&low, &stack_addr_values);
    let _ = fold_heap_ptr_offset_stores(&mut low, &ptr_offset_origins);

    materialize_exit_arc_cleanup(
        &mut low,
        &mid,
        &normalized.moved_locals,
        &returned_source_locals,
        &stack_addr_values,
        type_layouts,
    );

    rebuild_low_effect_chain(&mut low);

    // Populate `inline_struct_barriers` strictly *before* `attach_converted_bce_proofs`
    // and `analyze_and_attach_witnesses` so `LowVerifier` inside `attach_verified_proofs`
    // always observes the populated side-table (`#120` item 3).
    let readonly_skipped = populate_inline_struct_barriers(
        &mut low,
        &ptr_offset_origins,
        type_layouts,
        sccs,
        extern_names,
        func_param_tys,
        call_abis,
        witness_sites,
    )
    .map_err(|err| format!("LowMIR inline struct barriers '{}': {err}", orig_func.name))?;

    if !cfg_changed {
        if let Some(proofs) = fn_bce {
            attach_converted_bce_proofs(&mut low, proofs);
        }
    }

    Ok((mid, low, readonly_skipped))
}

#[allow(clippy::too_many_arguments)]
fn prepare_single_function(
    orig_func: &MirFunction,
    type_layouts: &BTreeMap<String, MirTypeLayout>,
    layout_by_id: &HashMap<i64, &MirTypeLayout>,
    extern_names: &HashSet<&str>,
    func_param_tys: &HashMap<&str, &[TyKind]>,
    sccs: &TypeSccGraph,
    call_abis: Option<&ModuleCallAbiMap>,
    fn_bce: Option<&[MidBceProof]>,
    options: LowPrepareOptions,
    hazard_options: LowPrepareHazardOptions,
    skip_low_verifier: bool,
    witness_sites: &mut Vec<LowWitnessSiteDesc>,
    timings: &mut LowPrepareTimings,
) -> Result<(LowFunction, SsccCompileStats), String> {
    let lower_t0 = Instant::now();
    let (mid, mut low, _) = lower_function_pre_witness(
        orig_func,
        type_layouts,
        layout_by_id,
        extern_names,
        func_param_tys,
        sccs,
        call_abis,
        fn_bce,
        witness_sites,
    )?;
    timings.lower_pre_witness_us = timings
        .lower_pre_witness_us
        .saturating_add(lower_t0.elapsed().as_micros().min(u64::MAX as u128) as u64);

    let prev_proof_count = low.proofs.len();
    let (mut stats, witness_us, attach_verify_us) = analyze_and_attach_witnesses_timed(
        &mut low,
        &mid,
        sccs,
        call_abis,
        options.sscc_elision_mode,
        hazard_options.sscc_unsafe_hazard,
        hazard_options.sscc_hazard_shadow,
        skip_low_verifier,
    )
    .map_err(|err| format!("LowMIR witness analysis '{}': {err}", orig_func.name))?;
    timings.acyclic_witness_us = timings.acyclic_witness_us.saturating_add(witness_us);
    timings.low_verify_us = timings.low_verify_us.saturating_add(attach_verify_us);

    // `attach_verified_proofs` only runs `low.verify()` when it appends `>= 1` proof;
    // verify explicitly when zero proofs were appended so stack-slot, exit-cleanup, and
    // effect-chain rewrites are always checked (unless opt-in `--no-low-verifier` ablation).
    if low.proofs.len() == prev_proof_count && !skip_low_verifier {
        let verify_t0 = Instant::now();
        low.verify_with_unsafe_hazard(hazard_options.sscc_unsafe_hazard)
            .map_err(|err| format!("LowMIR verification '{}': {err}", orig_func.name))?;
        timings.low_verify_us = timings
            .low_verify_us
            .saturating_add(verify_t0.elapsed().as_micros().min(u64::MAX as u128) as u64);
    }

    index_proofs_and_witness_sites(
        &mut low,
        witness_sites,
        options.collect_all_witness_sites || hazard_options.sscc_hazard_shadow,
    );

    // `#134` P4(a): account for inline-struct barrier sites in `stats.emitted` without
    // double-counting roots sharing a site_id or unfolded store sites already counted as
    // emitted by `analyze_and_attach_witnesses`.
    let inline_emitted = count_extra_inline_struct_emitted(&low);
    stats.emitted = stats.emitted.saturating_add(inline_emitted);

    Ok((low, stats))
}

fn count_extra_inline_struct_emitted(low: &LowFunction) -> u64 {
    let mut inline_emitted: u64 = 0;
    for (&(bid, ii), barriers) in &low.inline_struct_barriers {
        let mut seen_sites: Vec<u32> = Vec::with_capacity(barriers.len());
        for b in barriers {
            if let Some(sid) = b.site_id {
                if !seen_sites.contains(&sid) {
                    seen_sites.push(sid);
                }
            }
        }
        let already_counted_as_emitted_store = barriers.iter().any(|b| b.arg_index == 0)
            && !low.witness_by_site.contains_key(&(bid, ii))
            && low
                .blocks
                .get(bid as usize)
                .and_then(|blk| blk.instructions.get(ii))
                .is_some_and(|inst| describe_acyclic_store_site(low, inst).is_some());
        let delta =
            (seen_sites.len() as u64).saturating_sub(u64::from(already_counted_as_emitted_store));
        inline_emitted = inline_emitted.saturating_add(delta);
    }
    inline_emitted
}

fn rule_mask_label(mask: u8) -> String {
    if mask == 0 {
        return "none".to_string();
    }
    let mut parts: Vec<&'static str> = Vec::with_capacity(4);
    if (mask & RULE_BIT_LEAF) != 0 {
        parts.push("LeafVal");
    }
    if (mask & RULE_BIT_DIFFSCC) != 0 {
        parts.push("DiffScc");
    }
    if (mask & RULE_BIT_FRESH) != 0 {
        parts.push("FreshDisjoint");
    }
    if (mask & RULE_BIT_UNIQUE) != 0 {
        parts.push("UniqueOwnedDisjoint");
    }
    parts.join("+")
}

fn tcb_mask_label(bits: usize) -> String {
    if bits == 0 {
        return "none".to_string();
    }
    let mut parts: Vec<&'static str> = Vec::with_capacity(3);
    if (bits & 1) != 0 {
        parts.push("ArgumentAccess");
    }
    if (bits & 2) != 0 {
        parts.push("ReturnsFresh");
    }
    if (bits & 4) != 0 {
        parts.push("AllocatorWhitelist");
    }
    parts.join("+")
}

/// Phase 7B opt-in TCB & 4-rule intersection audit (`--sscc-tcb-audit-json=<path>`).
///
/// Freezes the post-opt `MirModule` and `call_abis`, assigns deterministic `site_id`s
/// with `collect_all_witness_sites = true` (identical across Arms A, B, C, and D),
/// hashes the canonical witness-site table into `site_map_id`, and runs independent
/// 4-rule + counterfactual TCB fallback re-verification (`classify` + `low.verify()`)
/// across every store site.
pub fn run_sscc_tcb_audit(
    source: &MirModule,
    call_abis: Option<&ModuleCallAbiMap>,
    active_mode: SsccElisionMode,
) -> Result<serde_json::Value, String> {
    verify_type_layouts(&source.type_layouts)
        .map_err(|err| format!("LowMIR type layout verification: {err}"))?;
    let sccs = compute_type_sccs(&source.type_layouts);
    let extern_names: HashSet<&str> = source.externs.iter().map(|e| e.name.as_str()).collect();
    let func_param_tys: HashMap<&str, &[TyKind]> = source
        .functions
        .iter()
        .map(|f| (f.name.as_str(), f.sig.params.as_slice()))
        .collect();
    let layout_by_id: HashMap<i64, &MirTypeLayout> = source
        .type_layouts
        .values()
        .map(|layout| (layout.type_id, layout))
        .collect();

    let mut witness_sites: Vec<LowWitnessSiteDesc> = Vec::new();
    let mut lowered_funcs: Vec<LowFunction> = Vec::with_capacity(source.functions.len());
    let mut inline_struct_readonly_skipped: u64 = 0;
    let mut inline_struct_extra_emitted: u64 = 0;

    for orig_func in &source.functions {
        let (_mid, mut low, ro_skipped) = lower_function_pre_witness(
            orig_func,
            &source.type_layouts,
            &layout_by_id,
            &extern_names,
            &func_param_tys,
            &sccs,
            call_abis,
            None,
            &mut witness_sites,
        )?;
        inline_struct_readonly_skipped =
            inline_struct_readonly_skipped.saturating_add(ro_skipped);
        low.verify()
            .map_err(|err| format!("LowMIR verification '{}': {err}", orig_func.name))?;
        index_proofs_and_witness_sites(&mut low, &mut witness_sites, true);
        inline_struct_extra_emitted =
            inline_struct_extra_emitted.saturating_add(count_extra_inline_struct_emitted(&low));
        lowered_funcs.push(low);
    }

    // Deterministic canonical SHA-256 fingerprint of the frozen site map.
    let mut hasher = Sha256::new();
    for site in &witness_sites {
        let line = format!(
            "{}|{}|{}|{}|{}|{}|{}\n",
            site.site_id,
            site.function,
            site.block_id,
            site.inst_idx,
            site.owner_type.as_deref().unwrap_or(""),
            site.field_or_op,
            u8::from(site.is_inline_struct),
        );
        hasher.update(line.as_bytes());
    }
    let digest = hasher.finalize();
    let site_map_sha256: String = digest.iter().map(|b| format!("{b:02x}")).collect();
    let site_map_id = site_map_sha256[..16].to_string();

    let mut site_audits: Vec<SiteTcbAudit> = Vec::new();
    for low in &lowered_funcs {
        audit_function_tcb(low, &sccs, call_abis, &witness_sites, &mut site_audits);
    }

    // Aggregate counts matching `SsccCompileStats` (store sites + extra inline-struct barriers).
    let store_sites_total = site_audits.len() as u64;
    let static_stores_total = store_sites_total.saturating_add(inline_struct_extra_emitted);

    let mut rule_intersection_counts: BTreeMap<String, u64> = BTreeMap::new();
    for m in 0u8..16u8 {
        rule_intersection_counts.insert(rule_mask_label(m), 0);
    }
    let mut tcb_single_mask_intersection_counts: BTreeMap<String, u64> = BTreeMap::new();
    let mut tcb_subset_retained_counts: BTreeMap<String, u64> = BTreeMap::new();
    let mut tcb_subset_lost_counts: BTreeMap<String, u64> = BTreeMap::new();
    for bits in 0usize..8usize {
        tcb_single_mask_intersection_counts.insert(tcb_mask_label(bits), 0);
        tcb_subset_retained_counts.insert(tcb_mask_label(bits), 0);
        tcb_subset_lost_counts.insert(tcb_mask_label(bits), 0);
    }

    let mut arm_b_elided: u64 = 0;
    let mut arm_b_leaf_first_leaf: u64 = 0;
    let mut arm_b_leaf_first_diffscc: u64 = 0;
    let mut arm_b_diffscc_first_diffscc: u64 = 0;
    let mut arm_b_diffscc_first_leaf: u64 = 0;

    let mut arm_c_elided: u64 = 0;
    let mut arm_c_ownership_elided: u64 = 0;
    let mut arm_c_fresh: u64 = 0;
    let mut arm_c_unique: u64 = 0;

    let mut arm_d_elided: u64 = 0;
    let mut arm_d_leaf: u64 = 0;
    let mut arm_d_diffscc: u64 = 0;
    let mut arm_d_fresh: u64 = 0;
    let mut arm_d_unique: u64 = 0;

    let mut tier_diffscc_only_elided: u64 = 0;
    let mut tier_type_scc_leaf_elided: u64 = 0;
    let mut tier_type_scc_leaf_fresh_elided: u64 = 0;
    let mut tier_full_elided: u64 = 0;

    let mut argumentaccess_required_sites: u64 = 0;
    let mut returns_fresh_required_sites: u64 = 0;
    let mut allocator_whitelist_required_sites: u64 = 0;
    let mut interproc_required_sites: u64 = 0;
    let mut param_move_unique_required_sites: u64 = 0;

    for s in &site_audits {
        *rule_intersection_counts
            .entry(rule_mask_label(s.rule_mask))
            .or_insert(0) += 1;

        if s.tier_diffscc_elided {
            tier_diffscc_only_elided += 1;
        }
        if s.tier_leaf_elided {
            tier_type_scc_leaf_elided += 1;
        }
        if s.tier_fresh_elided {
            tier_type_scc_leaf_fresh_elided += 1;
        }
        if s.tier_full_elided {
            tier_full_elided += 1;
        }

        match s.arm_b_rule {
            "leaf" => {
                arm_b_elided += 1;
                arm_b_leaf_first_leaf += 1;
            }
            "diffscc" => {
                arm_b_elided += 1;
                arm_b_leaf_first_diffscc += 1;
            }
            _ => {}
        }
        match s.arm_b_rule_diffscc_first {
            "diffscc" => arm_b_diffscc_first_diffscc += 1,
            "leaf" => arm_b_diffscc_first_leaf += 1,
            _ => {}
        }

        match s.arm_c_rule {
            "leaf" | "diffscc" => arm_c_elided += 1,
            "fresh" => {
                arm_c_elided += 1;
                arm_c_ownership_elided += 1;
                arm_c_fresh += 1;
            }
            "unique" => {
                arm_c_elided += 1;
                arm_c_ownership_elided += 1;
                arm_c_unique += 1;
            }
            _ => {}
        }

        match s.arm_d_rule {
            "leaf" => {
                arm_d_elided += 1;
                arm_d_leaf += 1;
            }
            "diffscc" => {
                arm_d_elided += 1;
                arm_d_diffscc += 1;
            }
            "fresh" => {
                arm_d_elided += 1;
                arm_d_fresh += 1;
            }
            "unique" => {
                arm_d_elided += 1;
                arm_d_unique += 1;
            }
            _ => {}
        }

        if matches!(s.arm_d_rule, "fresh" | "unique") {
            let mut single_bits: usize = 0;
            if s.requires_argument_access {
                argumentaccess_required_sites += 1;
                single_bits |= 1;
            }
            if s.requires_returns_fresh {
                returns_fresh_required_sites += 1;
                single_bits |= 2;
            }
            if s.requires_allocator_whitelist {
                allocator_whitelist_required_sites += 1;
                single_bits |= 4;
            }
            if s.requires_interproc {
                interproc_required_sites += 1;
            }
            if s.requires_param_move_unique {
                param_move_unique_required_sites += 1;
            }
            *tcb_single_mask_intersection_counts
                .entry(tcb_mask_label(single_bits))
                .or_insert(0) += 1;
            for bits in 0usize..8usize {
                let lbl = tcb_mask_label(bits);
                if s.tcb_mask_verified_rules[bits].is_some() {
                    *tcb_subset_retained_counts.entry(lbl).or_insert(0) += 1;
                } else {
                    *tcb_subset_lost_counts.entry(lbl).or_insert(0) += 1;
                }
            }
        }
    }

    let arm_d_type_elided = arm_d_leaf + arm_d_diffscc;
    let arm_d_ownership_elided = arm_d_fresh + arm_d_unique;

    let sites_json: Vec<serde_json::Value> = site_audits
        .iter()
        .map(|s| {
            serde_json::json!({
                "site_id": s.site_id,
                "function": s.function,
                "block_id": s.block_id,
                "inst_idx": s.inst_idx,
                "owner_type": s.owner_type,
                "field_or_op": s.field_or_op,
                "is_inline_struct": s.is_inline_struct,
                "eligible_for_proof": s.eligible_for_proof,
                "rule_mask": s.rule_mask,
                "rule_mask_label": rule_mask_label(s.rule_mask),
                "arm_c_rule_mask": s.arm_c_rule_mask,
                "arm_a_rule": s.arm_a_rule,
                "arm_b_rule": s.arm_b_rule,
                "arm_b_rule_diffscc_first": s.arm_b_rule_diffscc_first,
                "arm_c_rule": s.arm_c_rule,
                "arm_d_rule": s.arm_d_rule,
                "arm_d_rule_diffscc_first": s.arm_d_rule_diffscc_first,
                "tier_diffscc_elided": s.tier_diffscc_elided,
                "tier_leaf_elided": s.tier_leaf_elided,
                "tier_fresh_elided": s.tier_fresh_elided,
                "tier_full_elided": s.tier_full_elided,
                "requires_argument_access": s.requires_argument_access,
                "requires_returns_fresh": s.requires_returns_fresh,
                "requires_allocator_whitelist": s.requires_allocator_whitelist,
                "requires_interproc": s.requires_interproc,
                "requires_param_move_unique": s.requires_param_move_unique,
                "fallback_without_argument_access": s.fallback_without_argument_access,
                "fallback_without_returns_fresh": s.fallback_without_returns_fresh,
                "fallback_without_allocator_whitelist": s.fallback_without_allocator_whitelist,
                "fallback_without_interproc": s.fallback_without_interproc,
                "fallback_without_param_move_unique": s.fallback_without_param_move_unique,
                "tcb_mask_verified_rules": s.tcb_mask_verified_rules,
            })
        })
        .collect();

    let witness_table_json: Vec<serde_json::Value> = witness_sites
        .iter()
        .map(|w| {
            serde_json::json!({
                "site_id": w.site_id,
                "function": w.function,
                "block_id": w.block_id,
                "inst_idx": w.inst_idx,
                "is_inline_struct": w.is_inline_struct,
                "owner_type": w.owner_type,
                "field_or_op": w.field_or_op,
            })
        })
        .collect();

    Ok(serde_json::json!({
        "schema_version": 1,
        "active_elision_mode": active_mode.as_cli_value(),
        "site_map_id": site_map_id,
        "site_map_sha256": site_map_sha256,
        "witness_site_count": witness_sites.len(),
        "store_site_count": store_sites_total,
        "inline_struct_barrier_sites": inline_struct_extra_emitted,
        "inline_struct_readonly_skipped_by_argument_access": inline_struct_readonly_skipped,
        "summary": {
            "static_stores_total": static_stores_total,
            "arm_a_emitted": static_stores_total,
            "arm_a_elided": 0u64,
            "arm_b_emitted": static_stores_total.saturating_sub(arm_b_elided),
            "arm_b_elided": arm_b_elided,
            "arm_b_leaf_first_leaf": arm_b_leaf_first_leaf,
            "arm_b_leaf_first_diffscc": arm_b_leaf_first_diffscc,
            "arm_b_diffscc_first_diffscc": arm_b_diffscc_first_diffscc,
            "arm_b_diffscc_first_leaf": arm_b_diffscc_first_leaf,
            "arm_c_emitted": static_stores_total.saturating_sub(arm_c_elided),
            "arm_c_elided": arm_c_elided,
            "arm_c_ownership_elided": arm_c_ownership_elided,
            "arm_c_fresh": arm_c_fresh,
            "arm_c_unique": arm_c_unique,
            "arm_d_emitted": static_stores_total.saturating_sub(arm_d_elided),
            "arm_d_elided": arm_d_elided,
            "arm_d_type_elided": arm_d_type_elided,
            "arm_d_ownership_elided": arm_d_ownership_elided,
            "arm_d_leaf": arm_d_leaf,
            "arm_d_diffscc": arm_d_diffscc,
            "arm_d_fresh": arm_d_fresh,
            "arm_d_unique": arm_d_unique,
            "tier_diffscc_only_elided": tier_diffscc_only_elided,
            "tier_type_scc_leaf_elided": tier_type_scc_leaf_elided,
            "tier_type_scc_leaf_fresh_elided": tier_type_scc_leaf_fresh_elided,
            "tier_full_elided": tier_full_elided,
            "rule_intersection_counts": rule_intersection_counts,
            "ownership_tcb": {
                "ownership_elided_sites_arm_d": arm_d_ownership_elided,
                "ownership_elided_sites_arm_c": arm_c_ownership_elided,
                "argumentaccess_required_sites": argumentaccess_required_sites,
                "returns_fresh_required_sites": returns_fresh_required_sites,
                "allocator_whitelist_required_sites": allocator_whitelist_required_sites,
                "interproc_required_sites": interproc_required_sites,
                "param_move_unique_required_sites": param_move_unique_required_sites,
                "tcb_single_mask_intersection_counts": tcb_single_mask_intersection_counts,
                "tcb_subset_retained_counts": tcb_subset_retained_counts,
                "tcb_subset_lost_counts": tcb_subset_lost_counts,
            },
        },
        "witness_site_table": witness_table_json,
        "sites": sites_json,
    }))
}

/// Normalize a [`MirFunction`] CFG so [`MidFunction::from_mir`] accepts `-O0` and
/// hand-built functions without ever failing on unreachable blocks (`mid.rs:247`) or
/// an entry block with predecessors (`mid.rs:240`).
pub fn normalize_mir_cfg_for_low(func: &MirFunction) -> MirFunction {
    normalize_mir_cfg_for_low_with_flag(func).0
}

fn normalize_mir_cfg_for_low_with_flag(func: &MirFunction) -> (MirFunction, bool) {
    if func.blocks.is_empty() {
        return (func.clone(), false);
    }

    let has_entry_pred = func.blocks.iter().any(|block| match &block.terminator {
        Some(MirTerminator::Goto(target)) => *target == 0,
        Some(MirTerminator::Branch {
            then_block,
            else_block,
            ..
        }) => *then_block == 0 || *else_block == 0,
        Some(MirTerminator::Return(_) | MirTerminator::ReturnVoid) | None => false,
    });

    let working_blocks: Vec<MirBlock> = if has_entry_pred {
        let mut shifted = Vec::with_capacity(func.blocks.len() + 1);
        shifted.push(MirBlock {
            id: 0,
            stmts: Vec::new(),
            terminator: Some(MirTerminator::Goto(1)),
        });
        for block in &func.blocks {
            let terminator = block.terminator.as_ref().map(|term| match term {
                MirTerminator::Goto(t) => MirTerminator::Goto(t + 1),
                MirTerminator::Branch {
                    cond,
                    then_block,
                    else_block,
                } => MirTerminator::Branch {
                    cond: cond.clone(),
                    then_block: then_block + 1,
                    else_block: else_block + 1,
                },
                MirTerminator::Return(op) => MirTerminator::Return(op.clone()),
                MirTerminator::ReturnVoid => MirTerminator::ReturnVoid,
            });
            shifted.push(MirBlock {
                id: block.id + 1,
                stmts: block.stmts.clone(),
                terminator,
            });
        }
        shifted
    } else {
        func.blocks.clone()
    };

    let n = working_blocks.len();
    let mut reachable = vec![false; n];
    let mut queue = VecDeque::new();
    reachable[0] = true;
    queue.push_back(0usize);
    while let Some(cur) = queue.pop_front() {
        match &working_blocks[cur].terminator {
            Some(MirTerminator::Goto(t)) => {
                let idx = *t as usize;
                if idx < n && !reachable[idx] {
                    reachable[idx] = true;
                    queue.push_back(idx);
                }
            }
            Some(MirTerminator::Branch {
                then_block,
                else_block,
                ..
            }) => {
                for &t in &[then_block, else_block] {
                    let idx = *t as usize;
                    if idx < n && !reachable[idx] {
                        reachable[idx] = true;
                        queue.push_back(idx);
                    }
                }
            }
            Some(MirTerminator::Return(_) | MirTerminator::ReturnVoid) | None => {}
        }
    }

    let dense_and_all_reachable = !has_entry_pred
        && reachable.iter().all(|&r| r)
        && working_blocks
            .iter()
            .enumerate()
            .all(|(idx, b)| b.id as usize == idx);
    if dense_and_all_reachable {
        return (func.clone(), false);
    }

    let mut old_to_new: Vec<Option<BlockId>> = vec![None; n];
    let mut next_id: BlockId = 0;
    for (idx, &is_reach) in reachable.iter().enumerate() {
        if is_reach {
            old_to_new[idx] = Some(next_id);
            next_id += 1;
        }
    }

    let mut blocks = Vec::with_capacity(next_id as usize);
    for (idx, block) in working_blocks.into_iter().enumerate() {
        let Some(new_id) = old_to_new[idx] else {
            continue;
        };
        let terminator = block.terminator.map(|term| match term {
            MirTerminator::Goto(t) => {
                let mapped = old_to_new.get(t as usize).copied().flatten().unwrap_or(t);
                MirTerminator::Goto(mapped)
            }
            MirTerminator::Branch {
                cond,
                then_block,
                else_block,
            } => MirTerminator::Branch {
                cond,
                then_block: old_to_new
                    .get(then_block as usize)
                    .copied()
                    .flatten()
                    .unwrap_or(then_block),
                else_block: old_to_new
                    .get(else_block as usize)
                    .copied()
                    .flatten()
                    .unwrap_or(else_block),
            },
            other => other,
        });
        blocks.push(MirBlock {
            id: new_id,
            stmts: block.stmts,
            terminator,
        });
    }

    (
        MirFunction {
            name: func.name.clone(),
            sig: func.sig.clone(),
            locals: func.locals.clone(),
            blocks,
            is_closure_body: func.is_closure_body,
            is_async_resume: func.is_async_resume,
            moved_locals: func.moved_locals.clone(),
        },
        true,
    )
}

/// Capture the exact `LocalId` returned by each `MirTerminator::Return(Local(id))`
/// **before** any copy propagation can alias it to another local (`#60` §3 bug #1).
pub fn capture_returned_source_locals(func: &MirFunction) -> BTreeMap<BlockId, LocalId> {
    let mut out = BTreeMap::new();
    for block in &func.blocks {
        if let Some(MirTerminator::Return(MirOperand::Local(lid))) = &block.terminator {
            out.insert(block.id, *lid);
        }
    }
    out
}

fn is_value_struct_ty(ty: &TyKind, layouts: &BTreeMap<String, MirTypeLayout>) -> bool {
    // Do NOT strip `Nullable`: `Struct?` is heap-boxed (`Pointer(Object)`) and ARC-released.
    matches!(ty, TyKind::Class(name) if layouts.get(name).is_some_and(|l| l.is_structure))
}

fn rewrite_extern_call_conventions(low: &mut LowFunction, extern_names: &HashSet<&str>) {
    if extern_names.is_empty() {
        return;
    }
    let source_value_types = &low.source_value_types;
    for block in &mut low.blocks {
        for inst in &mut block.instructions {
            let inst_ty = inst.ty;
            if let LowOp::Call {
                callee: LowCallee::Direct(name) | LowCallee::Runtime(name),
                args,
                abi,
            } = &mut inst.op
            {
                if extern_names.contains(name.as_str()) {
                    abi.convention = CallConvention::C;
                    abi.returns_fresh = false;
                    abi.field_writes = crate::mir::opt::FieldWriteSummary::TOP;
                    if matches!(
                        abi.return_ownership,
                        ReturnOwnership::Fresh | ReturnOwnership::Borrowed { .. }
                    ) || (abi.return_ownership == ReturnOwnership::None
                        && matches!(
                            inst_ty,
                            LowType::Pointer(k) if k != LowPointerKind::StructSlot
                        ))
                    {
                        abi.return_ownership = ReturnOwnership::Owned;
                    }
                    for (idx, own) in abi.param_ownership.iter_mut().enumerate() {
                        if matches!(own, ParamOwnership::Move | ParamOwnership::MoveUnique) {
                            *own = ParamOwnership::Borrowed;
                        }
                        let arg_is_heap = args.get(idx).is_some_and(|arg| {
                            matches!(arg.ty, LowType::Pointer(_))
                                || matches!(arg.kind, LowOperandKind::Value(vid)
                                    if source_value_types
                                        .get(vid as usize)
                                        .is_some_and(|t| t.is_pointer() || *t == TyKind::Any))
                        });
                        if arg_is_heap
                            || matches!(abi.params.get(idx), Some(LowType::Pointer(_)))
                            || *own == ParamOwnership::Borrowed
                        {
                            if *own == ParamOwnership::None {
                                *own = ParamOwnership::Borrowed;
                            }
                            if let Some(acc) = abi.argument_access.get_mut(idx) {
                                *acc = ArgumentAccess::Capture;
                            }
                        }
                    }
                }
            }
        }
    }
}

/// Promote every `talqor_intrinsic_struct_stack_alloc(slot_id, type_id, byte_size)` into
/// a sorted `LowFunction::stack_slots` entry + `LowOp::StackSlotAddr { slot_id }`, and
/// return the transitive set of all `LowValueId`s that may hold a stack-struct address
/// (including `i64`-erased aliases across `Copy` and `BlockParam`).
fn collect_stack_slots_and_rewrite_addrs(
    low: &mut LowFunction,
    layout_by_id: &HashMap<i64, &MirTypeLayout>,
) -> Result<HashSet<LowValueId>, String> {
    let mut slot_map: BTreeMap<u32, LowStackSlot> = BTreeMap::new();
    let mut stack_addr_values: HashSet<LowValueId> = HashSet::new();

    for val in &low.values {
        if val.ty == LowType::Pointer(LowPointerKind::StructSlot) {
            stack_addr_values.insert(val.id);
        }
    }

    for block in &mut low.blocks {
        for inst in &mut block.instructions {
            let LowOp::Call {
                callee: LowCallee::Runtime(name),
                args,
                ..
            } = &inst.op
            else {
                continue;
            };
            if name != "talqor_intrinsic_struct_stack_alloc" {
                continue;
            }
            // Exact argument order (`codegen/mod.rs:2563`): `[slot_id, type_id, byte_size]`.
            let [LowOperand {
                kind: LowOperandKind::ConstInt(slot_id),
                ..
            }, LowOperand {
                kind: LowOperandKind::ConstInt(type_id),
                ..
            }, LowOperand {
                kind: LowOperandKind::ConstInt(byte_size),
                ..
            }] = args.as_slice()
            else {
                return Err(format!(
                    "talqor_intrinsic_struct_stack_alloc at b{} requires 3 constant i64 args [slot_id, type_id, byte_size]",
                    block.id
                ));
            };
            let sid = u32::try_from(*slot_id)
                .map_err(|_| format!("negative/overflowing struct slot_id {slot_id}"))?;
            let bsz = u32::try_from(*byte_size)
                .map_err(|_| format!("negative/overflowing struct byte_size {byte_size}"))?;
            let layout = layout_by_id
                .get(type_id)
                .copied()
                .ok_or_else(|| format!("unknown struct type_id {type_id} for slot {sid}"))?;
            if !layout.is_structure {
                return Err(format!(
                    "stack slot {sid} references non-struct class '{}' (type_id {type_id})",
                    layout.name
                ));
            }
            if (bsz as usize) < layout.byte_size {
                return Err(format!(
                    "stack slot {sid} byte_size {bsz} is smaller than layout '{}' byte_size {}",
                    layout.name, layout.byte_size
                ));
            }
            let has_arc_or_dynamic_fields = !layout.arc_and_dynamic_slot_byte_offsets().is_empty();
            match slot_map.get_mut(&sid) {
                Some(existing) => {
                    if existing.type_id != *type_id {
                        return Err(format!(
                            "conflicting type_id {} vs {} for stack slot {sid}",
                            existing.type_id, type_id
                        ));
                    }
                    existing.byte_size = existing.byte_size.max(bsz);
                }
                None => {
                    slot_map.insert(
                        sid,
                        LowStackSlot {
                            slot_id: sid,
                            type_id: *type_id,
                            byte_size: bsz,
                            has_arc_or_dynamic_fields,
                        },
                    );
                }
            }
            inst.op = LowOp::StackSlotAddr { slot_id: sid };
            inst.ty = LowType::Pointer(LowPointerKind::StructSlot);
            inst.effect = LowEffectKind::Pure;
            inst.effect_flow = None;
            low.values[inst.result as usize].ty = LowType::Pointer(LowPointerKind::StructSlot);
            stack_addr_values.insert(inst.result);
        }
    }

    low.stack_slots = slot_map.into_values().collect();

    // Transitively propagate `stack_addr_values` across `Copy` and `BlockParam`, and
    // reject any `BlockParam` mixing a `StructSlot` with a live non-null heap pointer.
    let mut changed = true;
    while changed {
        changed = false;
        for block in &mut low.blocks {
            for param in &mut block.params {
                let any_stack = param.incoming.iter().any(|(_, op)| {
                    matches!(op.kind, LowOperandKind::Value(id) if stack_addr_values.contains(&id))
                });
                if !any_stack {
                    continue;
                }
                let mut zero_init_obj_ids = Vec::new();
                for (_, op) in &param.incoming {
                    if let LowOperandKind::Value(id) = op.kind {
                        if stack_addr_values.contains(&id) {
                            continue;
                        }
                        let vmeta = &low.values[id as usize];
                        if matches!(vmeta.ty, LowType::Pointer(k) if k != LowPointerKind::StructSlot)
                        {
                            if matches!(vmeta.definition, LowValueDefinition::ZeroInit) {
                                zero_init_obj_ids.push(id);
                            } else {
                                return Err(format!(
                                    "block parameter v{} in b{} mixes StructSlot and non-null heap pointer v{}",
                                    param.value, block.id, id
                                ));
                            }
                        }
                    }
                }
                if stack_addr_values.insert(param.value) {
                    changed = true;
                }
                if matches!(param.ty, LowType::Pointer(k) if k != LowPointerKind::StructSlot) {
                    param.ty = LowType::Pointer(LowPointerKind::StructSlot);
                    low.values[param.value as usize].ty =
                        LowType::Pointer(LowPointerKind::StructSlot);
                    changed = true;
                }
                for zid in zero_init_obj_ids {
                    if low.values[zid as usize].ty != LowType::Pointer(LowPointerKind::StructSlot) {
                        low.values[zid as usize].ty = LowType::Pointer(LowPointerKind::StructSlot);
                        changed = true;
                    }
                }
            }
            for inst in &mut block.instructions {
                if let LowOp::Copy(LowOperand {
                    kind: LowOperandKind::Value(src),
                    ..
                }) = &inst.op
                {
                    if stack_addr_values.contains(src) {
                        if stack_addr_values.insert(inst.result) {
                            changed = true;
                        }
                        if matches!(inst.ty, LowType::Pointer(k) if k != LowPointerKind::StructSlot)
                        {
                            inst.ty = LowType::Pointer(LowPointerKind::StructSlot);
                            low.values[inst.result as usize].ty =
                                LowType::Pointer(LowPointerKind::StructSlot);
                            changed = true;
                        }
                    }
                }
            }
        }
    }

    // Re-sync `LowOperand::ty` with `low.values[id].ty` after any `StructSlot` promotion.
    let val_types: Vec<LowType> = low.values.iter().map(|v| v.ty).collect();
    let sync_op = |op: &mut LowOperand| {
        if let LowOperandKind::Value(id) = op.kind {
            if let Some(&ty) = val_types.get(id as usize) {
                op.ty = ty;
            }
        }
    };
    for block in &mut low.blocks {
        for param in &mut block.params {
            for (_, op) in &mut param.incoming {
                sync_op(op);
            }
        }
        for inst in &mut block.instructions {
            visit_low_op_operands_mut(&mut inst.op, &mut sync_op.clone());
        }
        visit_low_term_operands_mut(&mut block.terminator, &mut sync_op.clone());
    }
    for proof in &mut low.proofs {
        visit_low_proof_operands_mut(&mut proof.kind, &mut sync_op.clone());
    }

    Ok(stack_addr_values)
}

/// Append explicit `LowOp::ArcRelease` and `LowOp::ReleaseStackSlot` instructions at the
/// end of every `Return` / `ReturnVoid` block, matching legacy `emit_arc_cleanup`
/// (`codegen/llvm.rs:1500-1547, 4739-4860` and `codegen/mod.rs:922-969, 5213-5337`) 1:1.
///
/// # Critical Invariants
/// 1. Skips emitting releases for `__talqor_main` (still sets `explicit_arc_cleanup = true`).
/// 2. Iterates `0..mid.source_locals.len()` **including** parameters `0..num_params`.
///    `moved_locals` is the sole ground truth for whether a parameter is released on exit —
///    do **NOT** skip `ParamOwnership::Borrowed`, because entry-retained borrowed parameters
///    are NOT in `moved_locals` and MUST be released on exit!
/// 3. Skips `returned_source_locals[block.id]` by `LocalId` (never by `LowValueId`), so a
///    second non-moved local holding the same copy-propagated pointer still drops its own `+1`.
/// 4. Appends strictly *after* all original instructions of each return block so earlier
///    `(BlockId, usize)` proof indices remain completely unchanged (zero remapping).
pub fn materialize_exit_arc_cleanup(
    low: &mut LowFunction,
    mid: &MidFunction,
    moved_locals: &HashSet<LocalId>,
    returned_source_locals: &BTreeMap<BlockId, LocalId>,
    stack_addr_values: &HashSet<LowValueId>,
    type_layouts: &BTreeMap<String, MirTypeLayout>,
) {
    low.explicit_arc_cleanup = true;
    if low.name == "__talqor_main" || mid.blocks.is_empty() {
        return;
    }

    let active_at_end = active_mid_locals_at_block_ends(mid);
    let slots_needing_release: Vec<u32> = low
        .stack_slots
        .iter()
        .filter(|slot| slot.has_arc_or_dynamic_fields)
        .map(|slot| slot.slot_id)
        .collect();

    for b_idx in 0..low.blocks.len() {
        let block_id = low.blocks[b_idx].id;
        if !matches!(
            low.blocks[b_idx].terminator,
            LowTerminator::Return(_) | LowTerminator::ReturnVoid
        ) {
            continue;
        }
        let skip_local = returned_source_locals.get(&block_id).copied();

        // 1. Owned local & parameter releases in ascending `LocalId` order.
        for (i, local) in mid.source_locals.iter().enumerate() {
            let lid = i as LocalId;
            if skip_local == Some(lid)
                || moved_locals.contains(&lid)
                || is_value_struct_ty(&local.ty, type_layouts)
            {
                continue;
            }
            let Some(tag) = crate::codegen::arc_cleanup_tag(&local.ty) else {
                continue;
            };
            let Some(reaching_val) = active_at_end[b_idx][i] else {
                continue;
            };
            if stack_addr_values.contains(&reaching_val) {
                continue;
            }
            let val_meta = &low.values[reaching_val as usize];
            // `ZeroInit` is deterministically null (`0`); `talqor_arc_release(tag, 0)` is a no-op.
            if matches!(val_meta.definition, LowValueDefinition::ZeroInit) {
                continue;
            }
            let val_ty = val_meta.ty;
            let inst_index = low.blocks[b_idx].instructions.len();
            let res_id = low.values.len() as LowValueId;
            low.values.push(LowValue {
                id: res_id,
                ty: LowType::Unit,
                definition: LowValueDefinition::Instruction {
                    block: block_id,
                    index: inst_index,
                },
            });
            low.source_value_types.push(TyKind::None);
            low.blocks[b_idx].instructions.push(LowInstruction {
                result: res_id,
                ty: LowType::Unit,
                op: LowOp::ArcRelease {
                    tag,
                    value: LowOperand {
                        ty: val_ty,
                        kind: LowOperandKind::Value(reaching_val),
                    },
                },
                effect: LowEffectKind::Write,
                effect_flow: None,
            });
        }

        // 2. Stack-allocated value-struct inner ARC / dynamic slot releases (ascending `slot_id`).
        for &slot_id in &slots_needing_release {
            let inst_index = low.blocks[b_idx].instructions.len();
            let res_id = low.values.len() as LowValueId;
            low.values.push(LowValue {
                id: res_id,
                ty: LowType::Unit,
                definition: LowValueDefinition::Instruction {
                    block: block_id,
                    index: inst_index,
                },
            });
            low.source_value_types.push(TyKind::None);
            low.blocks[b_idx].instructions.push(LowInstruction {
                result: res_id,
                ty: LowType::Unit,
                op: LowOp::ReleaseStackSlot { slot_id },
                effect: LowEffectKind::Write,
                effect_flow: None,
            });
        }
    }
}

/// Re-thread `low.effects`, `low.entry_effect`, `block.effect_param`, and every
/// instruction's `effect_flow` cleanly after rewriting `StackSlotAddr` to `Pure` and
/// appending `ArcRelease` / `ReleaseStackSlot` (`Write`).
pub fn rebuild_low_effect_chain(low: &mut LowFunction) {
    let n = low.blocks.len();
    if n == 0 {
        return;
    }
    let mut predecessors = vec![BTreeSet::<BlockId>::new(); n];
    for block in &low.blocks {
        match &block.terminator {
            LowTerminator::Goto(t) => {
                predecessors[*t as usize].insert(block.id);
            }
            LowTerminator::Branch {
                then_block,
                else_block,
                ..
            } => {
                predecessors[*then_block as usize].insert(block.id);
                predecessors[*else_block as usize].insert(block.id);
            }
            LowTerminator::Return(_) | LowTerminator::ReturnVoid => {}
        }
    }

    let mut effects = vec![LowEffectValue {
        id: 0,
        definition: LowEffectDefinition::Entry,
    }];
    let mut entry_tokens = vec![0 as MidEffectId; n];
    for b in 1..n {
        let tok = effects.len() as MidEffectId;
        effects.push(LowEffectValue {
            id: tok,
            definition: LowEffectDefinition::BlockParam {
                block: low.blocks[b].id,
            },
        });
        entry_tokens[b] = tok;
    }

    let mut outgoing = vec![0 as MidEffectId; n];
    let mut old_to_new: HashMap<MidEffectId, MidEffectId> = HashMap::new();
    old_to_new.insert(low.entry_effect, 0);
    for (b, block) in low.blocks.iter_mut().enumerate() {
        let mut cur = entry_tokens[b];
        if let Some(old_param) = &block.effect_param {
            old_to_new.insert(old_param.token, cur);
        }
        for (idx, inst) in block.instructions.iter_mut().enumerate() {
            if inst.effect.requires_token() {
                let out = effects.len() as MidEffectId;
                effects.push(LowEffectValue {
                    id: out,
                    definition: LowEffectDefinition::Instruction {
                        block: block.id,
                        index: idx,
                    },
                });
                if let Some(old_flow) = inst.effect_flow {
                    old_to_new.insert(old_flow.input, cur);
                    old_to_new.insert(old_flow.output, out);
                }
                inst.effect_flow = Some(LowEffectFlow {
                    input: cur,
                    output: out,
                });
                cur = out;
            } else {
                if let Some(old_flow) = inst.effect_flow {
                    old_to_new.insert(old_flow.output, cur);
                }
                inst.effect_flow = None;
            }
        }
        outgoing[b] = cur;
    }

    for (b, block) in low.blocks.iter_mut().enumerate() {
        if b == 0 {
            block.effect_param = None;
        } else {
            let incoming = predecessors[b]
                .iter()
                .map(|&pred| (pred, outgoing[pred as usize]))
                .collect();
            block.effect_param = Some(LowEffectParam {
                token: entry_tokens[b],
                incoming,
            });
        }
    }

    for proof in &mut low.proofs {
        if let LowProofKind::AcyclicStoreWitness { effect_token, .. } = &mut proof.kind {
            if let Some(&mapped) = old_to_new.get(effect_token) {
                *effect_token = mapped;
            }
        }
    }

    low.entry_effect = 0;
    low.effects = effects;
}

fn attach_converted_bce_proofs(low: &mut LowFunction, bce_proofs: &[MidBceProof]) {
    for bp in bce_proofs {
        let Some(header_block) = low.blocks.get(bp.loop_header as usize) else {
            continue;
        };
        let LowTerminator::Branch { cond, .. } = &header_block.terminator else {
            continue;
        };
        let (Some(c_meta), Some(i_meta)) = (
            low.values.get(bp.container as usize),
            low.values.get(bp.index as usize),
        ) else {
            continue;
        };
        let upper_bound = match bp.upper_bound.kind {
            MidOperandKind::Value(id) => {
                let Some(u_meta) = low.values.get(id as usize) else {
                    continue;
                };
                LowOperand {
                    ty: u_meta.ty,
                    kind: LowOperandKind::Value(id),
                }
            }
            MidOperandKind::ConstInt(c) => LowOperand {
                ty: LowType::I64,
                kind: LowOperandKind::ConstInt(c),
            },
            MidOperandKind::ConstFloat(f) => LowOperand {
                ty: LowType::F64,
                kind: LowOperandKind::ConstFloat(f),
            },
            MidOperandKind::ConstBool(b) => LowOperand {
                ty: LowType::I1,
                kind: LowOperandKind::ConstBool(b),
            },
        };
        let upper_source = match bp.upper_source {
            MidBoundsUpperSource::ContainerLen { block, instruction } => {
                BoundsUpperSource::ContainerLen(LowProofDefinition { block, instruction })
            }
            MidBoundsUpperSource::ContainerLenMinus {
                block,
                instruction,
                offset,
            } => BoundsUpperSource::ContainerLenMinus {
                len_def: LowProofDefinition { block, instruction },
                offset,
            },
            MidBoundsUpperSource::ConstAllocLen {
                block,
                instruction,
                alloc_len,
            } => BoundsUpperSource::ConstAllocLen {
                alloc_def: LowProofDefinition { block, instruction },
                alloc_len,
            },
        };
        let proof_id = low.proofs.len() as LowProofId;
        let proof = LowProof {
            id: proof_id,
            kind: LowProofKind::IndVarBounds {
                container: LowOperand {
                    ty: c_meta.ty,
                    kind: LowOperandKind::Value(bp.container),
                },
                index: LowOperand {
                    ty: i_meta.ty,
                    kind: LowOperandKind::Value(bp.index),
                },
                iv: bp.iv,
                offset: bp.offset,
                init_const_min: bp.init_const_min,
                step: bp.step,
                loop_header: bp.loop_header,
                guarded_block: bp.guarded_block,
                condition: cond.clone(),
                upper_bound,
                upper_inclusive: bp.upper_inclusive,
                upper_source,
            },
            definition: LowProofDefinition {
                block: bp.loop_header,
                instruction: header_block.instructions.len(),
            },
        };
        // Stage the site-table entry before `attach_verified_proofs` so `LowVerifier`
        // validates `(site_block, site_instruction)` atomically, rolling back on `Err`.
        let site_key = (bp.site_block, bp.site_instruction);
        let prev_entry = low.bounds_proof_by_site.insert(site_key, proof_id);
        if low.attach_verified_proofs(vec![proof]).is_err() {
            match prev_entry {
                Some(old) => {
                    low.bounds_proof_by_site.insert(site_key, old);
                }
                None => {
                    low.bounds_proof_by_site.remove(&site_key);
                }
            }
        }
    }
}

fn index_proofs_and_witness_sites(
    low: &mut LowFunction,
    witness_sites: &mut Vec<LowWitnessSiteDesc>,
    collect_all: bool,
) {
    low.witness_by_site.clear();
    low.site_id_by_inst.clear();

    for proof in &low.proofs {
        if matches!(proof.kind, LowProofKind::AcyclicStoreWitness { .. }) {
            low.witness_by_site.insert(
                (proof.definition.block, proof.definition.instruction),
                proof.id,
            );
        }
    }

    for block in &low.blocks {
        for (inst_idx, inst) in block.instructions.iter().enumerate() {
            // `#134` P4(b): an unfolded dynamic-offset store intrinsic whose receiver
            // `args[0]` is a heap `ptr_offset` already owns a `LowWitnessSiteDesc` via
            // `inline_struct_barriers` (and backends skip `ptr_offset` in their store
            // barrier via `non_heap_base_values`); do not emit a duplicate site record.
            if low
                .inline_struct_barriers
                .get(&(block.id, inst_idx))
                .is_some_and(|bs| bs.iter().any(|b| b.arg_index == 0))
            {
                continue;
            }
            let Some((owner_type, field_or_op, suggest_weak)) =
                describe_acyclic_store_site(low, inst)
            else {
                continue;
            };
            if !collect_all && low.witness_by_site.contains_key(&(block.id, inst_idx)) {
                continue;
            }
            let site_id = witness_sites.len() as u32;
            witness_sites.push(LowWitnessSiteDesc {
                site_id,
                function: low.name.clone(),
                block_id: block.id,
                inst_idx,
                is_inline_struct: false,
                owner_type,
                field_or_op,
                file: String::new(),
                line: 0,
                col: 0,
                suggest_weak,
            });
            low.site_id_by_inst.insert((block.id, inst_idx), site_id);
        }
    }
}

fn is_sret_or_non_heap_receiver(low: &LowFunction, op: &LowOperand) -> bool {
    if matches!(
        op.ty,
        LowType::Pointer(LowPointerKind::StructSlot | LowPointerKind::Weak)
    ) {
        return true;
    }
    if !low.signature.is_sret {
        return false;
    }
    let LowOperandKind::Value(mut id) = op.kind else {
        return false;
    };
    let mut seen = HashSet::new();
    while seen.insert(id) {
        let Some(val) = low.values.get(id as usize) else {
            return false;
        };
        match val.definition {
            LowValueDefinition::Parameter { index: 0 } => return true,
            LowValueDefinition::Instruction { block, index } => {
                let Some(inst) = low
                    .blocks
                    .get(block as usize)
                    .and_then(|b| b.instructions.get(index))
                else {
                    return false;
                };
                match inst.op {
                    LowOp::Copy(LowOperand {
                        kind: LowOperandKind::Value(src),
                        ..
                    }) => id = src,
                    _ => return false,
                }
            }
            _ => return false,
        }
    }
    false
}

fn describe_acyclic_store_site(
    low: &LowFunction,
    inst: &LowInstruction,
) -> Option<(Option<String>, String, bool)> {
    match &inst.op {
        LowOp::Call {
            callee: LowCallee::Runtime(name),
            args,
            ..
        } => match name.as_str() {
            "talqor_intrinsic_obj_store_ptr" | "talqor_intrinsic_obj_store_any"
                if args.len() > 3 =>
            {
                if is_sret_or_non_heap_receiver(low, &args[0]) {
                    return None;
                }
                let owner = receiver_class_name(low, &args[0]);
                let byte_off = match args[1].kind {
                    LowOperandKind::ConstInt(off) => Some(off),
                    _ => None,
                };
                if let (Some(cls), Some(off)) = (owner.as_deref(), byte_off) {
                    if let Some(field) = low
                        .type_layouts
                        .get(cls)
                        .and_then(|l| l.fields.iter().find(|f| f.byte_offset == off))
                    {
                        let suggest_weak = matches!(field.storage, MirFieldStorageKind::ArcPtr { .. })
                            && matches!(
                                field.ty.non_null(),
                                TyKind::Class(target)
                                    if low.type_layouts.get(target).is_some_and(|l| !l.is_structure)
                            );
                        return Some((owner, field.name.clone(), suggest_weak));
                    }
                }
                Some((owner, name.clone(), false))
            }
            "talqor_intrinsic_typed_list_store_ptr"
            | "talqor_list_set"
            | "talqor_tuple_set"
            | "talqor_dict_set"
            | "talqor_task_set_local_ptr"
                if args.len() > 3 =>
            {
                Some((receiver_class_name(low, &args[0]), name.clone(), false))
            }
            // `#126` C1: `talqor_obj_set` and `talqor_closure_set_env` write `new_val`
            // without updating the tag or retaining `new_val`; only the immediately
            // following committing `*_set_tag` call is a valid SSCC witness site.
            "talqor_typed_list_push_ptr"
            | "talqor_list_push"
            | "talqor_intrinsic_list_push_reserved"
            | "talqor_append"
            | "talqor_task_set_result_i64"
            | "talqor_obj_set_tag"
            | "talqor_closure_set_env_tag"
                if args.len() > 2 =>
            {
                Some((receiver_class_name(low, &args[0]), name.clone(), false))
            }
            "talqor_task_set_awaiting" if args.len() > 1 => {
                Some((Some("Task".into()), name.clone(), false))
            }
            "talqor_typed_list_fill_i64" if args.len() > 1 => {
                if matches!(
                    args[0].kind,
                    LowOperandKind::ConstInt(tag)
                        if !crate::runtime::is_cycle_capable_elem_tag(tag)
                            && matches!(
                                tag,
                                crate::runtime::TAG_INT
                                    | crate::runtime::TAG_FLOAT
                                    | crate::runtime::TAG_BOOL
                                    | crate::runtime::TAG_STRING
                                    | crate::runtime::TAG_NONE
                                    | crate::runtime::TAG_VECTOR
                                    | crate::runtime::TAG_TENSOR
                                    | crate::runtime::TAG_WEAK
                            )
                ) {
                    return None;
                }
                Some((Some("list".into()), name.clone(), false))
            }
            "talqor_list_fill_dynamic" if args.len() > 1 => {
                Some((Some("list".into()), name.clone(), false))
            }
            _ => None,
        },
        LowOp::Task(TaskOp::FrameStore { .. }) => {
            Some((Some("TaskFrame".into()), "frame_store".into(), false))
        }
        LowOp::BufferPushUnchecked { .. } => {
            Some((Some("Buffer".into()), "buffer_push_unchecked".into(), false))
        }
        _ => None,
    }
}

fn is_strong_heap_pointer(ty: LowType) -> bool {
    matches!(
        ty,
        LowType::Pointer(k) if k != LowPointerKind::StructSlot && k != LowPointerKind::Weak
    )
}

fn is_ptr_offset_call(op: &LowOp) -> bool {
    matches!(
        op,
        LowOp::Call {
            callee: LowCallee::Runtime(name),
            ..
        } if name == "talqor_intrinsic_ptr_offset"
    )
}

pub(crate) fn is_foldable_heap_store_runtime(name: &str) -> bool {
    matches!(
        name,
        "talqor_intrinsic_obj_store_ptr"
            | "talqor_intrinsic_mem_store_i64"
            | "talqor_intrinsic_mem_store_f64"
            | "talqor_intrinsic_obj_store_any"
    )
}

/// Strictly pure/read-only runtime intrinsics that may consume an interior
/// `ptr_offset` without writing memory, retaining/releasing, or triggering GC.
pub(crate) fn is_readonly_ptr_offset_runtime(name: &str) -> bool {
    matches!(
        name,
        "talqor_intrinsic_ptr_offset"
            | "talqor_intrinsic_mem_load_i64"
            | "talqor_intrinsic_mem_load_f64"
            | "talqor_intrinsic_obj_load_ptr"
    )
}

fn compute_low_dominators(low: &LowFunction) -> Vec<BTreeSet<BlockId>> {
    let n = low.blocks.len();
    if n == 0 {
        return Vec::new();
    }
    let mut predecessors = vec![BTreeSet::<BlockId>::new(); n];
    for block in &low.blocks {
        for succ in low_block_successors(block) {
            if (succ as usize) < n {
                predecessors[succ as usize].insert(block.id);
            }
        }
    }
    let all: BTreeSet<BlockId> = (0..n as BlockId).collect();
    let mut doms = vec![all; n];
    doms[0] = BTreeSet::from([0]);
    let mut changed = true;
    while changed {
        changed = false;
        for b in 1..n {
            let mut iter = predecessors[b].iter();
            let Some(&first) = iter.next() else {
                continue;
            };
            let mut next = doms[first as usize].clone();
            for &pred in iter {
                next.retain(|d| doms[pred as usize].contains(d));
            }
            next.insert(b as BlockId);
            if next != doms[b] {
                doms[b] = next;
                changed = true;
            }
        }
    }
    doms
}

fn value_dominates_block_entry(
    low: &LowFunction,
    dominators: &[BTreeSet<BlockId>],
    val_id: LowValueId,
    block_id: BlockId,
) -> bool {
    let Some(meta) = low.values.get(val_id as usize) else {
        return false;
    };
    let Some(dom) = dominators.get(block_id as usize) else {
        return false;
    };
    match meta.definition {
        LowValueDefinition::Parameter { .. } | LowValueDefinition::ZeroInit => true,
        LowValueDefinition::BlockParam { block } | LowValueDefinition::Instruction { block, .. } => {
            block != block_id && dom.contains(&block)
        }
    }
}

fn value_strictly_dominates(
    low: &LowFunction,
    dominators: &[BTreeSet<BlockId>],
    val_id: LowValueId,
    use_block: BlockId,
    use_inst_idx: usize,
) -> bool {
    let Some(meta) = low.values.get(val_id as usize) else {
        return false;
    };
    let Some(dom) = dominators.get(use_block as usize) else {
        return false;
    };
    match meta.definition {
        LowValueDefinition::Parameter { .. } | LowValueDefinition::ZeroInit => true,
        LowValueDefinition::BlockParam { block } => dom.contains(&block),
        LowValueDefinition::Instruction { block, index } => {
            (block == use_block && index < use_inst_idx) || (block != use_block && dom.contains(&block))
        }
    }
}

fn const_i64_operand(low: &LowFunction, op: &LowOperand) -> Option<i64> {
    let mut cur = op.kind.clone();
    for _ in 0..16 {
        match cur {
            LowOperandKind::ConstInt(c) => return Some(c),
            LowOperandKind::Value(id) => {
                let meta = low.values.get(id as usize)?;
                match meta.definition {
                    LowValueDefinition::ZeroInit => return Some(0),
                    LowValueDefinition::Instruction { block, index } => {
                        let inst = low.blocks.get(block as usize)?.instructions.get(index)?;
                        if let LowOp::Copy(src) = &inst.op {
                            cur = src.kind.clone();
                        } else {
                            return None;
                        }
                    }
                    LowValueDefinition::Parameter { .. } | LowValueDefinition::BlockParam { .. } => {
                        return None;
                    }
                }
            }
            LowOperandKind::ConstFloat(_) | LowOperandKind::ConstBool(_) => return None,
        }
    }
    None
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum OriginCell {
    Bottom,
    NonHeap,
    HeapRoot {
        root: LowValueId,
        byte_offset: i64,
    },
    Ambiguous,
}

impl OriginCell {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Bottom, x) | (x, Self::Bottom) => x,
            (Self::Ambiguous, _) | (_, Self::Ambiguous) => Self::Ambiguous,
            (Self::NonHeap, Self::NonHeap) => Self::NonHeap,
            (
                Self::HeapRoot {
                    root: r1,
                    byte_offset: o1,
                },
                Self::HeapRoot {
                    root: r2,
                    byte_offset: o2,
                },
            ) if r1 == r2 && o1 == o2 => Self::HeapRoot {
                root: r1,
                byte_offset: o1,
            },
            _ => Self::Ambiguous,
        }
    }
}

fn eval_ptr_offset_cell(
    low: &LowFunction,
    stack_addr_values: &HashSet<LowValueId>,
    cells: &[OriginCell],
    base_id: LowValueId,
    off_op: &LowOperand,
) -> OriginCell {
    if stack_addr_values.contains(&base_id) {
        return OriginCell::NonHeap;
    }
    let Some(base_meta) = low.values.get(base_id as usize) else {
        return OriginCell::Ambiguous;
    };
    if matches!(base_meta.definition, LowValueDefinition::ZeroInit)
        || matches!(
            base_meta.ty,
            LowType::Pointer(LowPointerKind::StructSlot | LowPointerKind::Weak)
        )
        || (low.signature.is_sret
            && matches!(base_meta.definition, LowValueDefinition::Parameter { index: 0 }))
    {
        return OriginCell::NonHeap;
    }
    match cells[base_id as usize] {
        OriginCell::Bottom => OriginCell::Bottom,
        OriginCell::Ambiguous => OriginCell::Ambiguous,
        OriginCell::HeapRoot { root, byte_offset } => match const_i64_operand(low, off_op)
            .and_then(|off| byte_offset.checked_add(off))
        {
            Some(sum) => OriginCell::HeapRoot {
                root,
                byte_offset: sum,
            },
            None => OriginCell::Ambiguous,
        },
        OriginCell::NonHeap => {
            if is_strong_heap_pointer(base_meta.ty) {
                match const_i64_operand(low, off_op) {
                    Some(off) => OriginCell::HeapRoot {
                        root: base_id,
                        byte_offset: off,
                    },
                    None => OriginCell::Ambiguous,
                }
            } else if base_meta.ty == LowType::I64
                && low.source_value_types.get(base_id as usize).is_some_and(|ty| {
                    *ty == TyKind::Any
                        || (ty.non_null().is_pointer() && !is_value_struct_ty(ty, &low.type_layouts))
                })
            {
                OriginCell::Ambiguous
            } else {
                OriginCell::NonHeap
            }
        }
    }
}

/// Compute order-independent interior-pointer provenance across `talqor_intrinsic_ptr_offset`,
/// `LowOp::Copy`, and `LowBlockParam` (`#120` item 2).
///
/// Ignores `StructSlot` / `stack_addr_values` / `Weak` / `__sret` bases; marks dynamic offsets,
/// offset overflow, erased `Any`/heap `I64` bases, conflicting roots/offsets, and non-dominating
/// `HeapRoot` phis as [`PtrOffsetOrigin::Ambiguous`].
pub fn compute_ptr_offset_origins(
    low: &LowFunction,
    stack_addr_values: &HashSet<LowValueId>,
) -> HashMap<LowValueId, PtrOffsetOrigin> {
    if low.values.is_empty() || low.blocks.is_empty() {
        return HashMap::new();
    }
    let dominators = compute_low_dominators(low);
    let mut cells = vec![OriginCell::NonHeap; low.values.len()];
    for block in &low.blocks {
        for param in &block.params {
            if let Some(slot) = cells.get_mut(param.value as usize) {
                *slot = OriginCell::Bottom;
            }
        }
        for inst in &block.instructions {
            if matches!(inst.op, LowOp::Copy(_)) || is_ptr_offset_call(&inst.op) {
                if let Some(slot) = cells.get_mut(inst.result as usize) {
                    *slot = OriginCell::Bottom;
                }
            }
        }
    }

    let mut changed = true;
    while changed {
        changed = false;
        for block in &low.blocks {
            for param in &block.params {
                if param.incoming.is_empty() {
                    continue;
                }
                let mut acc = OriginCell::Bottom;
                for (_, op) in &param.incoming {
                    let inc = match op.kind {
                        LowOperandKind::Value(id) => {
                            cells.get(id as usize).copied().unwrap_or(OriginCell::NonHeap)
                        }
                        _ => OriginCell::NonHeap,
                    };
                    acc = acc.join(inc);
                }
                if let OriginCell::HeapRoot { root, .. } = acc {
                    if !value_dominates_block_entry(low, &dominators, root, block.id) {
                        acc = OriginCell::Ambiguous;
                    }
                }
                if let Some(slot) = cells.get_mut(param.value as usize) {
                    if *slot != acc {
                        *slot = acc;
                        changed = true;
                    }
                }
            }
            for inst in &block.instructions {
                let next = match &inst.op {
                    LowOp::Copy(src) => match src.kind {
                        LowOperandKind::Value(id) => {
                            cells.get(id as usize).copied().unwrap_or(OriginCell::NonHeap)
                        }
                        _ => OriginCell::NonHeap,
                    },
                    LowOp::Call {
                        callee: LowCallee::Runtime(name),
                        args,
                        ..
                    } if name == "talqor_intrinsic_ptr_offset" => {
                        if args.len() < 2 {
                            OriginCell::Ambiguous
                        } else {
                            match args[0].kind {
                                LowOperandKind::Value(base_id) => eval_ptr_offset_cell(
                                    low,
                                    stack_addr_values,
                                    &cells,
                                    base_id,
                                    &args[1],
                                ),
                                _ => OriginCell::NonHeap,
                            }
                        }
                    }
                    _ => continue,
                };
                if let Some(slot) = cells.get_mut(inst.result as usize) {
                    if *slot != next {
                        *slot = next;
                        changed = true;
                    }
                }
            }
        }
    }

    let mut out = HashMap::new();
    for (idx, cell) in cells.into_iter().enumerate() {
        match cell {
            OriginCell::HeapRoot { root, byte_offset } => {
                out.insert(idx as LowValueId, PtrOffsetOrigin::HeapRoot { root, byte_offset });
            }
            OriginCell::Ambiguous => {
                out.insert(idx as LowValueId, PtrOffsetOrigin::Ambiguous);
            }
            OriginCell::Bottom | OriginCell::NonHeap => {}
        }
    }
    out
}

/// Fold heap-rooted `ptr_offset` base arguments on `talqor_intrinsic_{obj_store_ptr,
/// mem_store_i64, mem_store_f64, obj_store_any}` into `(root, o1 + o2)` so inlined
/// `c.s.p = v` stores become direct heap-object stores visible to witness analysis (`#120` item 2).
///
/// Preserves instruction counts and indices; run strictly before `analyze_and_attach_witnesses`.
pub fn fold_heap_ptr_offset_stores(
    low: &mut LowFunction,
    origins: &HashMap<LowValueId, PtrOffsetOrigin>,
) -> bool {
    if origins.is_empty() || low.blocks.is_empty() {
        return false;
    }
    let dominators = compute_low_dominators(low);
    let mut rewrites: Vec<(usize, usize, LowValueId, i64)> = Vec::new();
    for (bi, block) in low.blocks.iter().enumerate() {
        for (ii, inst) in block.instructions.iter().enumerate() {
            let LowOp::Call {
                callee: LowCallee::Runtime(name),
                args,
                ..
            } = &inst.op
            else {
                continue;
            };
            if !is_foldable_heap_store_runtime(name) || args.len() < 2 {
                continue;
            }
            let LowOperandKind::Value(base_id) = args[0].kind else {
                continue;
            };
            let Some(&PtrOffsetOrigin::HeapRoot {
                root,
                byte_offset: o1,
            }) = origins.get(&base_id)
            else {
                continue;
            };
            let Some(o2) = const_i64_operand(low, &args[1]) else {
                continue;
            };
            let Some(sum) = o1.checked_add(o2) else {
                continue;
            };
            if sum < 0 || !value_strictly_dominates(low, &dominators, root, block.id, ii) {
                continue;
            }
            rewrites.push((bi, ii, root, sum));
        }
    }
    if rewrites.is_empty() {
        return false;
    }
    for (bi, ii, root, sum) in rewrites {
        let root_ty = low.values[root as usize].ty;
        if let LowOp::Call { args, .. } = &mut low.blocks[bi].instructions[ii].op {
            args[0] = LowOperand {
                ty: root_ty,
                kind: LowOperandKind::Value(root),
            };
            args[1] = LowOperand {
                ty: LowType::I64,
                kind: LowOperandKind::ConstInt(sum),
            };
        }
    }
    true
}

fn find_inline_struct_at_offset<'a>(
    layout: &'a MirTypeLayout,
    target_byte_offset: i64,
    expected_name: Option<&str>,
    layouts: &'a BTreeMap<String, MirTypeLayout>,
    active: &mut HashSet<String>,
) -> Option<&'a MirTypeLayout> {
    for field in &layout.fields {
        let MirFieldStorageKind::InlineStruct {
            struct_name,
            byte_size,
            ..
        } = &field.storage
        else {
            continue;
        };
        if field.byte_offset == target_byte_offset {
            let sub = layouts.get(struct_name)?;
            if !sub.is_structure {
                return None;
            }
            if expected_name.map_or(true, |n| n == struct_name.as_str()) {
                return Some(sub);
            }
            if active.insert(struct_name.clone()) {
                let found = find_inline_struct_at_offset(sub, 0, expected_name, layouts, active);
                active.remove(struct_name);
                if found.is_some() {
                    return found;
                }
            }
        } else if target_byte_offset > field.byte_offset
            && target_byte_offset < field.byte_offset.saturating_add(*byte_size as i64)
        {
            let sub = layouts.get(struct_name)?;
            if !sub.is_structure || !active.insert(struct_name.clone()) {
                return None;
            }
            let found = find_inline_struct_at_offset(
                sub,
                target_byte_offset - field.byte_offset,
                expected_name,
                layouts,
                active,
            );
            active.remove(struct_name);
            return found;
        }
    }
    None
}

fn find_inline_field_path_rec(
    layout: &MirTypeLayout,
    target_byte_offset: i64,
    expected_name: Option<&str>,
    layouts: &BTreeMap<String, MirTypeLayout>,
    active: &mut HashSet<String>,
) -> Option<String> {
    for field in &layout.fields {
        let MirFieldStorageKind::InlineStruct {
            struct_name,
            byte_size,
            ..
        } = &field.storage
        else {
            continue;
        };
        if field.byte_offset == target_byte_offset {
            let sub = layouts.get(struct_name)?;
            if !sub.is_structure {
                return None;
            }
            if expected_name.map_or(true, |n| n == struct_name.as_str()) {
                return Some(field.name.clone());
            }
            if active.insert(struct_name.clone()) {
                let found = find_inline_field_path_rec(sub, 0, expected_name, layouts, active);
                active.remove(struct_name);
                if let Some(rest) = found {
                    return Some(format!("{}.{rest}", field.name));
                }
            }
        } else if target_byte_offset > field.byte_offset
            && target_byte_offset < field.byte_offset.saturating_add(*byte_size as i64)
        {
            let sub = layouts.get(struct_name)?;
            if !sub.is_structure || !active.insert(struct_name.clone()) {
                return None;
            }
            let found = find_inline_field_path_rec(
                sub,
                target_byte_offset - field.byte_offset,
                expected_name,
                layouts,
                active,
            );
            active.remove(struct_name);
            return found.map(|rest| format!("{}.{rest}", field.name));
        }
    }
    None
}

fn find_inline_field_path_at_offset(
    c_layout: &MirTypeLayout,
    sub_offset: i64,
    s_name: Option<&str>,
    layouts: &BTreeMap<String, MirTypeLayout>,
) -> Option<String> {
    let hdr = crate::runtime::TALQOR_OBJ_HEADER_BYTES as i64;
    let rel_offset = if c_layout.is_structure {
        let rel = sub_offset.checked_sub(hdr)?;
        if rel == 0 && s_name.map_or(true, |n| n == c_layout.name.as_str()) {
            return Some(String::new());
        }
        rel
    } else {
        sub_offset
    };
    let mut active = HashSet::from([c_layout.name.clone()]);
    find_inline_field_path_rec(c_layout, rel_offset, s_name, layouts, &mut active)
}

fn struct_fields_may_reach_scc(
    layout: &MirTypeLayout,
    c_scc: u32,
    layouts: &BTreeMap<String, MirTypeLayout>,
    sccs: &TypeSccGraph,
    active: &mut HashSet<String>,
) -> bool {
    if (layout.flags & crate::runtime::META_HAS_DYNAMIC_TAGS) != 0 {
        return true;
    }
    for field in &layout.fields {
        match &field.storage {
            MirFieldStorageKind::ScalarI64
            | MirFieldStorageKind::ScalarF64
            | MirFieldStorageKind::ScalarBool
            | MirFieldStorageKind::ScalarNullable
            | MirFieldStorageKind::WeakPtr => {}
            MirFieldStorageKind::DynamicAny => return true,
            MirFieldStorageKind::EnumPayload { payload_tys } => {
                for pty in payload_tys {
                    let inner = pty.non_null();
                    if sccs.is_leaf_ty(inner) {
                        continue;
                    }
                    if sccs.is_open_scc_ty(inner) {
                        return true;
                    }
                    let (f_scc, f_cyc) = sccs.scc_of_type(inner);
                    if f_scc == SCC_ID_UNIVERSAL || (f_cyc && f_scc == c_scc) {
                        return true;
                    }
                }
            }
            MirFieldStorageKind::InlineStruct { struct_name, .. } => {
                let Some(sub) = layouts.get(struct_name) else {
                    return true;
                };
                if (sub.flags & crate::runtime::META_HAS_DYNAMIC_TAGS) != 0
                    || !active.insert(struct_name.clone())
                {
                    return true;
                }
                let may = struct_fields_may_reach_scc(sub, c_scc, layouts, sccs, active);
                active.remove(struct_name);
                if may {
                    return true;
                }
            }
            MirFieldStorageKind::ArcPtr { tag } => {
                // Mirror `type_scc.rs::collect_layout_edges` (`#126` A2).
                let inner = field.ty.non_null();
                if matches!(
                    inner,
                    TyKind::Int64 | TyKind::Float64 | TyKind::Bool | TyKind::None | TyKind::Void
                ) {
                    if crate::runtime::is_cycle_capable_elem_tag(*tag) {
                        return true;
                    }
                    continue;
                }
                if sccs.is_leaf_ty(inner) {
                    continue;
                }
                if sccs.is_open_scc_ty(inner) {
                    return true;
                }
                let (f_scc, f_cyc) = sccs.scc_of_type(inner);
                if f_scc == SCC_ID_UNIVERSAL || (f_cyc && f_scc == c_scc) {
                    return true;
                }
            }
        }
    }
    false
}

/// Returns `(may_close_cycle, slot_offset, num_slots)` for a potentially mutating access
/// targeting an inline `struct` embedded at byte offset `sub_offset` inside `c_layout`
/// (`#120` item 2, `#126` A2).
///
/// Fails closed to `(true, 0, u32::MAX)` (whole-object barrier) whenever metadata is missing,
/// unaligned, below `TALQOR_OBJ_HEADER_BYTES` (24), dynamic-tagged, recursive, mismatched
/// against `s_name`, or out of bounds. Never relies on `s_layout.META_MAY_CYCLE` alone
/// because `type_scc.rs` flattens `InlineStruct` fields into the enclosing class.
pub fn inline_slice_may_close_cycle(
    c_layout: Option<&MirTypeLayout>,
    sub_offset: i64,
    s_name: Option<&str>,
    layouts: &BTreeMap<String, MirTypeLayout>,
    sccs: &TypeSccGraph,
) -> (bool, u32, u32) {
    let hdr = crate::runtime::TALQOR_OBJ_HEADER_BYTES as i64;
    let Some(c_layout) = c_layout else {
        return (true, 0, u32::MAX);
    };
    if sub_offset < hdr || (sub_offset - hdr) % 8 != 0 {
        return (true, 0, u32::MAX);
    }
    let Ok(slot_offset) = u32::try_from((sub_offset - hdr) / 8) else {
        return (true, 0, u32::MAX);
    };
    if (c_layout.flags & crate::runtime::META_HAS_DYNAMIC_TAGS) != 0 {
        return (true, 0, u32::MAX);
    }

    let mut active = HashSet::from([c_layout.name.clone()]);
    let s_layout = if c_layout.is_structure {
        let rel = sub_offset - hdr;
        if rel == 0 && s_name.map_or(true, |n| n == c_layout.name.as_str()) {
            Some(c_layout)
        } else {
            find_inline_struct_at_offset(c_layout, rel, s_name, layouts, &mut active)
        }
    } else {
        find_inline_struct_at_offset(c_layout, sub_offset, s_name, layouts, &mut active)
    };
    let Some(s_layout) = s_layout else {
        return (true, 0, u32::MAX);
    };

    let Ok(num_slots) = u32::try_from(s_layout.num_slots) else {
        return (true, 0, u32::MAX);
    };
    let Ok(c_num_slots) = u32::try_from(c_layout.num_slots) else {
        return (true, 0, u32::MAX);
    };
    if slot_offset
        .checked_add(num_slots)
        .map_or(true, |end| end > c_num_slots)
    {
        return (true, 0, u32::MAX);
    }

    let (c_scc, c_cyclic) = sccs.scc_of_class(&c_layout.name);
    if !c_cyclic {
        return (false, slot_offset, num_slots);
    }
    let mut walk_active = HashSet::from([s_layout.name.clone()]);
    let may_close = struct_fields_may_reach_scc(s_layout, c_scc, layouts, sccs, &mut walk_active);
    (may_close, slot_offset, num_slots)
}

#[allow(clippy::too_many_arguments)]
fn populate_inline_struct_barriers(
    low: &mut LowFunction,
    origins: &HashMap<LowValueId, PtrOffsetOrigin>,
    type_layouts: &BTreeMap<String, MirTypeLayout>,
    sccs: &TypeSccGraph,
    extern_names: &HashSet<&str>,
    func_param_tys: &HashMap<&str, &[TyKind]>,
    call_abis: Option<&ModuleCallAbiMap>,
    witness_sites: &mut Vec<LowWitnessSiteDesc>,
) -> Result<u64, String> {
    low.inline_struct_barriers.clear();
    if origins.is_empty() || low.blocks.is_empty() {
        return Ok(0);
    }
    let dominators = compute_low_dominators(low);
    let mut pending_barriers: Vec<((BlockId, usize), Vec<InlineStructMutationBarrier>)> =
        Vec::new();
    let mut access_upgrades: Vec<(usize, usize, usize)> = Vec::new();
    let mut readonly_skipped_count: u64 = 0;

    for (bi, block) in low.blocks.iter().enumerate() {
        for (ii, inst) in block.instructions.iter().enumerate() {
            let LowOp::Call { callee, args, abi } = &inst.op else {
                continue;
            };
            if let LowCallee::Runtime(name) = callee {
                if is_readonly_ptr_offset_runtime(name) {
                    continue;
                }
            }
            let mut entries = Vec::new();
            for (arg_idx, arg) in args.iter().enumerate() {
                let LowOperandKind::Value(arg_id) = arg.kind else {
                    continue;
                };
                let Some(&origin) = origins.get(&arg_id) else {
                    continue;
                };
                // Only trust `None | Read` when backed by a verified `ModuleCallAbiMap`
                // summary for a non-extern `Direct` callee: `ptr_offset` args are typed
                // `TyKind::Int64`, so `conservative_call_abi` defaults them to `None`
                // when `call_abis` is absent (e.g. `-O0`).
                let proven_readonly = match callee {
                    LowCallee::Direct(name) if !extern_names.contains(name.as_str()) => call_abis
                        .and_then(|map| map.get(name))
                        .and_then(|summary| summary.param_access.get(arg_idx))
                        .is_some_and(|a| matches!(a, ArgumentAccess::None | ArgumentAccess::Read)),
                    _ => false,
                };
                if proven_readonly {
                    readonly_skipped_count = readonly_skipped_count.saturating_add(1);
                    continue;
                }
                if abi
                    .argument_access
                    .get(arg_idx)
                    .is_some_and(|a| matches!(a, ArgumentAccess::None | ArgumentAccess::Read))
                {
                    access_upgrades.push((bi, ii, arg_idx));
                }
                match origin {
                    PtrOffsetOrigin::Ambiguous => {
                        return Err(format!(
                            "ambiguous heap ptr_offset v{arg_id} passed to mutating call at b{}:{ii} arg {arg_idx}",
                            block.id
                        ));
                    }
                    PtrOffsetOrigin::HeapRoot { root, byte_offset } => {
                        if !value_strictly_dominates(low, &dominators, root, block.id, ii) {
                            return Err(format!(
                                "heap ptr_offset root v{root} does not dominate call at b{}:{ii}",
                                block.id
                            ));
                        }
                        // `#134` P1: backends emit `TAG_OBJECT` (with `allow_inline = true`)
                        // and `talqor_sscc_enter_inline_mut` assuming `TalqorObjectHeader`;
                        // reject any non-`Object` heap root fail-closed.
                        let root_ty = low.values.get(root as usize).map(|v| v.ty);
                        if root_ty != Some(LowType::Pointer(LowPointerKind::Object)) {
                            return Err(format!(
                                "heap ptr_offset root v{root} has non-Object type {:?} at b{}:{ii}",
                                root_ty, block.id
                            ));
                        }
                        let arg_index = u16::try_from(arg_idx).map_err(|_| {
                            format!("call arg index {arg_idx} overflows u16 at b{}:{ii}", block.id)
                        })?;
                        let c_layout = low
                            .source_value_types
                            .get(root as usize)
                            .and_then(|ty| match ty.non_null() {
                                TyKind::Class(cls) | TyKind::Enum(cls) => type_layouts.get(cls),
                                _ => None,
                            });
                        let s_name = match callee {
                            LowCallee::Direct(name) if !extern_names.contains(name.as_str()) => {
                                func_param_tys
                                    .get(name.as_str())
                                    .and_then(|ps| ps.get(arg_idx))
                                    .and_then(|ty| match ty {
                                        TyKind::Class(s)
                                            if type_layouts.get(s).is_some_and(|l| l.is_structure) =>
                                        {
                                            Some(s.as_str())
                                        }
                                        _ => None,
                                    })
                            }
                            _ => None,
                        };
                        // An unfolded store intrinsic has a dynamic or overflowing second
                        // offset and could index outside `s_name`; fail closed to whole object.
                        // For `Direct` calls, also check `s_name` against the layout hierarchy
                        // (failing closed on mismatched/forged types), then use the outermost
                        // slice at `byte_offset` so `LowVerifier` (which lacks cross-function
                        // callee `TyKind` signatures) stays in exact 1:1 agreement.
                        let (may_close, slot_offset, num_slots) = match callee {
                            LowCallee::Runtime(name) if is_foldable_heap_store_runtime(name) => {
                                (true, 0, u32::MAX)
                            }
                            _ => {
                                let outer = inline_slice_may_close_cycle(
                                    c_layout,
                                    byte_offset,
                                    None,
                                    type_layouts,
                                    sccs,
                                );
                                if s_name.is_some()
                                    && inline_slice_may_close_cycle(
                                        c_layout,
                                        byte_offset,
                                        s_name,
                                        type_layouts,
                                        sccs,
                                    ) == (true, 0, u32::MAX)
                                {
                                    (true, 0, u32::MAX)
                                } else {
                                    outer
                                }
                            }
                        };
                        if !may_close {
                            continue;
                        }
                        // Reuse `site_id` when another arg of the same call already targets
                        // the same `root` (e.g. `c.s1.swap(c.s2)`), matching backends'
                        // per-root post-call barrier deduplication while preserving both
                        // `enter_inline_mut` slice entries (`#134` P4(a)).
                        let site_id = if let Some(existing_sid) = entries
                            .iter()
                            .find_map(|b: &InlineStructMutationBarrier| {
                                (b.root == root).then_some(b.site_id).flatten()
                            })
                        {
                            existing_sid
                        } else {
                            let sid = witness_sites.len() as u32;
                            let owner_type = c_layout.map(|l| l.name.clone()).or_else(|| {
                                let root_ty = low.values.get(root as usize)?.ty;
                                receiver_class_name(
                                    low,
                                    &LowOperand {
                                        ty: root_ty,
                                        kind: LowOperandKind::Value(root),
                                    },
                                )
                            });
                            let callee_label = match callee {
                                LowCallee::Direct(name) | LowCallee::Runtime(name) => name.as_str(),
                                LowCallee::Closure(_) => "<closure>",
                                LowCallee::Virtual { base_class, .. } => base_class.as_str(),
                            };
                            let field_path = c_layout.and_then(|cl| {
                                find_inline_field_path_at_offset(
                                    cl,
                                    byte_offset,
                                    s_name,
                                    type_layouts,
                                )
                            });
                            let field_or_op = match field_path {
                                Some(path) if !path.is_empty() => format!("{path}.{callee_label}"),
                                _ => callee_label.to_string(),
                            };
                            witness_sites.push(LowWitnessSiteDesc {
                                site_id: sid,
                                function: low.name.clone(),
                                block_id: block.id,
                                inst_idx: ii,
                                is_inline_struct: true,
                                owner_type,
                                field_or_op,
                                file: String::new(),
                                line: 0,
                                col: 0,
                                suggest_weak: false,
                            });
                            sid
                        };
                        entries.push(InlineStructMutationBarrier {
                            root,
                            slot_offset,
                            num_slots,
                            arg_index,
                            site_id: Some(site_id),
                        });
                    }
                }
            }
            if !entries.is_empty() {
                pending_barriers.push(((block.id, ii), entries));
            }
        }
    }

    for (bi, ii, arg_idx) in access_upgrades {
        if let LowOp::Call { abi, .. } = &mut low.blocks[bi].instructions[ii].op {
            if let Some(slot) = abi.argument_access.get_mut(arg_idx) {
                *slot = ArgumentAccess::Capture;
            }
        }
    }
    for (site, entries) in pending_barriers {
        low.inline_struct_barriers.insert(site, entries);
    }
    Ok(readonly_skipped_count)
}

fn receiver_class_name(low: &LowFunction, operand: &LowOperand) -> Option<String> {
    let LowOperandKind::Value(id) = operand.kind else {
        return None;
    };
    let src = low.source_value_types.get(id as usize)?;
    match src.non_null() {
        TyKind::Class(name) | TyKind::Enum(name) => Some(name.clone()),
        TyKind::List(_) => Some("list".into()),
        TyKind::Dict => Some("dict".into()),
        TyKind::Tuple => Some("tuple".into()),
        TyKind::Closure | TyKind::Func { .. } => Some("closure".into()),
        TyKind::Task => Some("task".into()),
        TyKind::Object => Some("object".into()),
        _ => None,
    }
}

/// Compute the active reaching [`MidValueId`] for every `source_local` at the terminator
/// of each reachable `MidBlock` via a dominator-tree DFS (exact mirror of `MidBuilder`).
fn active_mid_locals_at_block_ends(mid: &MidFunction) -> Vec<Vec<Option<MidValueId>>> {
    let n = mid.blocks.len();
    let num_locals = mid.source_locals.len();
    let mut predecessors = vec![BTreeSet::<BlockId>::new(); n];
    for block in &mid.blocks {
        match &block.terminator {
            crate::mir::mid::MidTerminator::Goto(t) => {
                predecessors[*t as usize].insert(block.id);
            }
            crate::mir::mid::MidTerminator::Branch {
                then_block,
                else_block,
                ..
            } => {
                predecessors[*then_block as usize].insert(block.id);
                predecessors[*else_block as usize].insert(block.id);
            }
            crate::mir::mid::MidTerminator::Return(_)
            | crate::mir::mid::MidTerminator::ReturnVoid => {}
        }
    }

    let all: BTreeSet<BlockId> = (0..n as BlockId).collect();
    let mut doms = vec![all; n];
    doms[0] = BTreeSet::from([0]);
    let mut changed = true;
    while changed {
        changed = false;
        for b in 1..n {
            let mut iter = predecessors[b].iter();
            let Some(&first) = iter.next() else {
                continue;
            };
            let mut next = doms[first as usize].clone();
            for &pred in iter {
                next.retain(|d| doms[pred as usize].contains(d));
            }
            next.insert(b as BlockId);
            if next != doms[b] {
                doms[b] = next;
                changed = true;
            }
        }
    }

    let mut children = vec![Vec::<BlockId>::new(); n];
    for b in 1..n {
        if let Some(&idom) = doms[b]
            .iter()
            .filter(|&&d| d as usize != b)
            .max_by_key(|&&d| doms[d as usize].len())
        {
            children[idom as usize].push(b as BlockId);
        }
    }

    let mut stacks = vec![Vec::<MidValueId>::new(); num_locals];
    for val in &mid.values {
        if matches!(
            val.definition,
            MidValueDefinition::Parameter { .. } | MidValueDefinition::ZeroInit
        ) {
            if let Some(lid) = val.source_local {
                let idx = lid as usize;
                if idx < num_locals && stacks[idx].is_empty() {
                    stacks[idx].push(val.id);
                }
            }
        }
    }

    let mut out = vec![vec![None; num_locals]; n];
    fn dfs(
        mid: &MidFunction,
        children: &[Vec<BlockId>],
        b_id: BlockId,
        stacks: &mut [Vec<MidValueId>],
        out: &mut [Vec<Option<MidValueId>>],
    ) {
        let mut pushed = Vec::new();
        let block = &mid.blocks[b_id as usize];
        for param in &block.params {
            let idx = param.source_local as usize;
            if idx < stacks.len() {
                stacks[idx].push(param.value);
                pushed.push(idx);
            }
        }
        for inst in &block.instructions {
            let idx = inst.source_local as usize;
            if idx < stacks.len() {
                stacks[idx].push(inst.result);
                pushed.push(idx);
            }
        }
        out[b_id as usize] = stacks.iter().map(|s| s.last().copied()).collect();
        for &child in &children[b_id as usize] {
            dfs(mid, children, child, stacks, out);
        }
        for idx in pushed.into_iter().rev() {
            stacks[idx].pop();
        }
    }
    dfs(mid, &children, 0, &mut stacks, &mut out);
    out
}

fn visit_low_op_operands_mut(op: &mut LowOp, f: &mut impl FnMut(&mut LowOperand)) {
    match op {
        LowOp::Copy(v)
        | LowOp::Unary { operand: v, .. }
        | LowOp::Load { address: v, .. }
        | LowOp::Guard { condition: v, .. }
        | LowOp::Assume { condition: v }
        | LowOp::BufferAlloc { capacity: v, .. }
        | LowOp::BufferMaterialize { buffer: v, .. }
        | LowOp::Print { value: v, .. }
        | LowOp::StringFrom { value: v, .. }
        | LowOp::ArcRelease { value: v, .. } => f(v),
        LowOp::Binary {
            left: a, right: b, ..
        }
        | LowOp::Store {
            address: a,
            value: b,
            ..
        }
        | LowOp::SliceLoadUnchecked {
            slice: a, index: b, ..
        }
        | LowOp::VectorGetChecked {
            vector: a,
            index: b,
            ..
        }
        | LowOp::VectorLoadUnchecked {
            vector: a,
            index: b,
            ..
        }
        | LowOp::ListGetChecked {
            list: a, index: b, ..
        }
        | LowOp::ListLoadUnchecked {
            list: a, index: b, ..
        }
        | LowOp::BufferPushUnchecked {
            buffer: a,
            value: b,
            ..
        }
        | LowOp::BufferLoadUnchecked {
            buffer: a,
            index: b,
            ..
        }
        | LowOp::StringConcat { left: a, right: b }
        | LowOp::Power {
            left: a, right: b, ..
        } => {
            f(a);
            f(b);
        }
        LowOp::SliceGuard {
            base, start, end, ..
        } => {
            f(base);
            f(start);
            f(end);
        }
        LowOp::Text(text) => match text {
            TextOp::New { capacity: v }
            | TextOp::AppendBytes { sink: v, .. }
            | TextOp::Len { sink: v }
            | TextOp::Clear { sink: v }
            | TextOp::Finish { sink: v } => f(v),
            TextOp::AppendInt { sink, value }
            | TextOp::AppendFloat { sink, value }
            | TextOp::AppendBool { sink, value } => {
                f(sink);
                f(value);
            }
        },
        LowOp::Task(task) => match task {
            TaskOp::ReadyValue { value: v } | TaskOp::Poll { task: v } => f(v),
            TaskOp::FrameLoad { frame, slot, .. } => {
                f(frame);
                f(slot);
            }
            TaskOp::FrameStore {
                frame, slot, value, ..
            } => {
                f(frame);
                f(slot);
                f(value);
            }
        },
        LowOp::Call { callee, args, .. } => {
            if let LowCallee::Closure(c) = callee {
                f(c);
            } else if let LowCallee::Virtual { receiver, .. } = callee {
                f(receiver);
            }
            for arg in args {
                f(arg);
            }
        }
        LowOp::FunctionAddress(_)
        | LowOp::StringLiteral(_)
        | LowOp::ImmortalStringLiteral(_)
        | LowOp::StackSlotAddr { .. }
        | LowOp::ReleaseStackSlot { .. } => {}
    }
}

fn visit_low_term_operands_mut(term: &mut LowTerminator, f: &mut impl FnMut(&mut LowOperand)) {
    match term {
        LowTerminator::Return(v) => f(v),
        LowTerminator::Branch { cond, .. } => f(cond),
        LowTerminator::ReturnVoid | LowTerminator::Goto(_) => {}
    }
}

fn visit_low_proof_operands_mut(kind: &mut LowProofKind, f: &mut impl FnMut(&mut LowOperand)) {
    match kind {
        LowProofKind::DominatingGuard { condition } => f(condition),
        LowProofKind::BranchBounds {
            condition,
            index,
            upper_bound,
            ..
        } => {
            f(condition);
            f(index);
            f(upper_bound);
        }
        LowProofKind::IndVarBounds {
            container,
            index,
            condition,
            upper_bound,
            ..
        } => {
            f(container);
            f(index);
            f(condition);
            f(upper_bound);
        }
        LowProofKind::SliceBounds { base, start, end } => {
            f(base);
            f(start);
            f(end);
        }
        LowProofKind::AcyclicStoreWitness {
            receiver, value, ..
        } => {
            f(receiver);
            f(value);
        }
    }
}

/// Helper for `LowBlock` successor iteration (used by diagnostics/dominators/tests).
pub(crate) fn low_block_successors(block: &LowBlock) -> Vec<BlockId> {
    match &block.terminator {
        LowTerminator::Goto(t) => vec![*t],
        LowTerminator::Branch {
            then_block,
            else_block,
            ..
        } => vec![*then_block, *else_block],
        LowTerminator::Return(_) | LowTerminator::ReturnVoid => Vec::new(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::low::FunctionCallAbiSummary;
    use crate::mir::{MirFieldLayout, MirFuncSig, MirLocal, MirRValue, MirStmt};

    fn point_layout(type_id: i64) -> MirTypeLayout {
        MirTypeLayout {
            super_class: None,
            vtable_slots: Vec::new(),
            name: "Point".into(),
            type_id,
            is_structure: true,
            header_bytes: 0,
            num_slots: 1,
            byte_size: 8,
            flags: crate::runtime::META_IS_STRUCTURE | crate::runtime::META_NO_ARC_SLOTS,
            slot_tags: vec![crate::runtime::TAG_INT],
            fields: vec![MirFieldLayout {
                name: "x".into(),
                ty: TyKind::Int64,
                field_idx: 0,
                slot_offset: 0,
                num_slots: 1,
                byte_offset: 0,
                storage: MirFieldStorageKind::ScalarI64,
            }],
        }
    }

    fn named_struct_layout(type_id: i64) -> MirTypeLayout {
        MirTypeLayout {
            super_class: None,
            vtable_slots: Vec::new(),
            name: "Named".into(),
            type_id,
            is_structure: true,
            header_bytes: 0,
            num_slots: 1,
            byte_size: 8,
            flags: crate::runtime::META_IS_STRUCTURE,
            slot_tags: vec![crate::runtime::TAG_STRING],
            fields: vec![MirFieldLayout {
                name: "label".into(),
                ty: TyKind::String,
                field_idx: 0,
                slot_offset: 0,
                num_slots: 1,
                byte_offset: 0,
                storage: MirFieldStorageKind::ArcPtr {
                    tag: crate::runtime::TAG_STRING,
                },
            }],
        }
    }

    fn node_layout(type_id: i64) -> MirTypeLayout {
        let hdr = crate::runtime::TALQOR_OBJ_HEADER_BYTES;
        MirTypeLayout {
            super_class: None,
            vtable_slots: Vec::new(),
            name: "Node".into(),
            type_id,
            is_structure: false,
            header_bytes: hdr,
            num_slots: 1,
            byte_size: hdr + 8,
            flags: crate::runtime::META_MAY_CYCLE,
            slot_tags: vec![crate::runtime::TAG_OBJECT],
            fields: vec![MirFieldLayout {
                name: "next".into(),
                ty: TyKind::nullable(TyKind::Class("Node".into())),
                field_idx: 0,
                slot_offset: 0,
                num_slots: 1,
                byte_offset: hdr as i64,
                storage: MirFieldStorageKind::ArcPtr {
                    tag: crate::runtime::TAG_OBJECT,
                },
            }],
        }
    }

    #[test]
    fn normalize_cfg_prunes_unreachable_and_adds_entry_trampoline() {
        let func = MirFunction {
            name: "o0_loop".into(),
            sig: MirFuncSig {
                params: vec![TyKind::Bool],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "c".into(),
                    ty: TyKind::Bool,
                },
                MirLocal {
                    id: 1,
                    name: "r".into(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(0),
                        then_block: 0,
                        else_block: 2,
                    }),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::ConstInt(99))),
                },
                MirBlock {
                    id: 2,
                    stmts: vec![MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(7)))],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(1))),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };
        let norm = normalize_mir_cfg_for_low(&func);
        assert_eq!(norm.blocks.len(), 3); // trampoline b0, old b0 -> b1, old b2 -> b2 (dead b1 pruned)
        assert_eq!(norm.blocks[0].terminator, Some(MirTerminator::Goto(1)));
        let returned = capture_returned_source_locals(&norm);
        assert_eq!(returned.get(&2), Some(&1));
        MidFunction::from_mir(&norm).expect("normalized CFG must lower to MidMIR");
    }

    #[test]
    fn prepare_low_module_promotes_stack_slots_and_materializes_arc_cleanup() {
        let mut layouts = BTreeMap::new();
        layouts.insert("Point".into(), point_layout(1));
        layouts.insert("Named".into(), named_struct_layout(2));
        layouts.insert("Node".into(), node_layout(3));
        let hdr = crate::runtime::TALQOR_OBJ_HEADER_BYTES as i64;

        let func = MirFunction {
            name: "work".into(),
            sig: MirFuncSig {
                params: vec![
                    TyKind::Class("Node".into()),
                    TyKind::nullable(TyKind::Class("Point".into())),
                    TyKind::Any,
                ],
                return_ty: TyKind::Class("Node".into()),
            },
            locals: vec![
                // 0: entry-retained borrowed param -> MUST be released (NOT in moved_locals)!
                MirLocal {
                    id: 0,
                    name: "p".into(),
                    ty: TyKind::Class("Node".into()),
                },
                // 1: boxed Nullable(Point) -> MUST be released as TAG_OBJECT!
                MirLocal {
                    id: 1,
                    name: "bp".into(),
                    ty: TyKind::nullable(TyKind::Class("Point".into())),
                },
                // 2: Any -> skipped by arc_cleanup_tag!
                MirLocal {
                    id: 2,
                    name: "a".into(),
                    ty: TyKind::Any,
                },
                // 3: scalar struct slot -> StackSlotAddr, NO ArcRelease, NO ReleaseStackSlot!
                MirLocal {
                    id: 3,
                    name: "pt".into(),
                    ty: TyKind::Class("Point".into()),
                },
                // 4: ARC struct slot -> StackSlotAddr, NO ArcRelease, YES ReleaseStackSlot!
                MirLocal {
                    id: 4,
                    name: "nm".into(),
                    ty: TyKind::Class("Named".into()),
                },
                // 5: returned local sharing value with local 0 -> skipped, local 0 still released!
                MirLocal {
                    id: 5,
                    name: "ret".into(),
                    ty: TyKind::Class("Node".into()),
                },
                // 6: moved local -> skipped!
                MirLocal {
                    id: 6,
                    name: "mv".into(),
                    ty: TyKind::Class("Node".into()),
                },
                // 7: ZeroInit ARC local -> skipped!
                MirLocal {
                    id: 7,
                    name: "z".into(),
                    ty: TyKind::nullable(TyKind::Class("Node".into())),
                },
                // 8: store anchor
                MirLocal {
                    id: 8,
                    name: "s".into(),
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
                                MirOperand::ConstInt(1),
                                MirOperand::ConstInt(8),
                            ],
                            arg_types: vec![TyKind::Int64; 3],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_struct_stack_alloc".into(),
                            args: vec![
                                MirOperand::ConstInt(1),
                                MirOperand::ConstInt(2),
                                MirOperand::ConstInt(8),
                            ],
                            arg_types: vec![TyKind::Int64; 3],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(5, MirRValue::Use(MirOperand::Local(0))),
                    MirStmt::Assign(
                        8,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_obj_store_ptr".into(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt(hdr),
                                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                MirOperand::Local(0),
                                MirOperand::ConstInt(1),
                                MirOperand::ConstInt(0),
                            ],
                            arg_types: vec![TyKind::Int64; 6],
                            ret_ty: TyKind::Void,
                        },
                    ),
                ],
                terminator: Some(MirTerminator::Return(MirOperand::Local(5))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::from([6]),
        };

        let module = MirModule {
            functions: vec![func],
            externs: Vec::new(),
            type_layouts: layouts,
        };
        let low_mod = prepare_low_module(&module, None, None, LowPrepareOptions::default())
            .expect("prepare_low_module must succeed with 0 fallback");
        assert_eq!(low_mod.functions.len(), 1);
        let lf = &low_mod.functions[0];
        assert!(lf.explicit_arc_cleanup);
        assert_eq!(lf.stack_slots.len(), 2);
        assert!(!lf.stack_slots[0].has_arc_or_dynamic_fields);
        assert!(lf.stack_slots[1].has_arc_or_dynamic_fields);
        assert_eq!(lf.source_value_types.len(), lf.values.len());

        let arc_releases: Vec<LowValueId> = lf.blocks[0]
            .instructions
            .iter()
            .filter_map(|inst| match &inst.op {
                LowOp::ArcRelease {
                    tag,
                    value:
                        LowOperand {
                            kind: LowOperandKind::Value(id),
                            ..
                        },
                } if *tag == crate::runtime::TAG_OBJECT => Some(*id),
                _ => None,
            })
            .collect();
        // Expect releases for param 0 (v0) and param 1 (v1) ONLY.
        assert_eq!(arc_releases, vec![0, 1]);

        let slot_releases: Vec<u32> = lf.blocks[0]
            .instructions
            .iter()
            .filter_map(|inst| match inst.op {
                LowOp::ReleaseStackSlot { slot_id } => Some(slot_id),
                _ => None,
            })
            .collect();
        assert_eq!(slot_releases, vec![1]);

        // Cyclic self-store `p.next = p` must remain un-witnessed and get a diagnostic site_id.
        assert!(!lf.witness_by_site.contains_key(&(0, 3)));
        assert_eq!(lf.site_id_by_inst.get(&(0, 3)), Some(&0));
        assert_eq!(low_mod.witness_sites.len(), 1);
        assert_eq!(low_mod.witness_sites[0].owner_type.as_deref(), Some("Node"));
        assert_eq!(low_mod.witness_sites[0].field_or_op, "next");
        assert!(low_mod.witness_sites[0].suggest_weak);
    }

    #[test]
    fn talqor_main_skips_exit_arc_cleanup() {
        let mut layouts = BTreeMap::new();
        layouts.insert("Node".into(), node_layout(3));
        let main_fn = MirFunction {
            name: "__talqor_main".into(),
            sig: MirFuncSig {
                params: vec![TyKind::Class("Node".into())],
                return_ty: TyKind::Void,
            },
            locals: vec![MirLocal {
                id: 0,
                name: "x".into(),
                ty: TyKind::Class("Node".into()),
            }],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![],
                terminator: Some(MirTerminator::ReturnVoid),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };
        let module = MirModule {
            functions: vec![main_fn],
            externs: Vec::new(),
            type_layouts: layouts,
        };
        let low_mod = prepare_low_module(&module, None, None, LowPrepareOptions::default())
            .expect("main prepares cleanly");
        let lf = &low_mod.functions[0];
        assert!(lf.explicit_arc_cleanup);
        assert!(lf.blocks[0].instructions.is_empty());
    }

    #[test]
    fn ptr_offset_fold_inline_barriers_and_split_store_c1_a4() {
        let hdr = crate::runtime::TALQOR_OBJ_HEADER_BYTES;
        let mut layouts = BTreeMap::new();
        layouts.insert("Point".into(), point_layout(1));
        // `Holder.META_MAY_CYCLE == 0` because `type_scc.rs` flattens `Holder` into `Node`.
        layouts.insert(
            "Holder".into(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Holder".into(),
                type_id: 2,
                is_structure: true,
                header_bytes: 0,
                num_slots: 1,
                byte_size: 8,
                flags: crate::runtime::META_IS_STRUCTURE,
                slot_tags: vec![crate::runtime::TAG_OBJECT],
                fields: vec![MirFieldLayout {
                    name: "p".into(),
                    ty: TyKind::nullable(TyKind::Class("Node".into())),
                    field_idx: 0,
                    slot_offset: 0,
                    num_slots: 1,
                    byte_offset: 0,
                    storage: MirFieldStorageKind::ArcPtr {
                        tag: crate::runtime::TAG_OBJECT,
                    },
                }],
            },
        );
        layouts.insert(
            "Node".into(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Node".into(),
                type_id: 3,
                is_structure: false,
                header_bytes: hdr,
                num_slots: 2,
                byte_size: hdr + 16,
                flags: crate::runtime::META_MAY_CYCLE,
                slot_tags: vec![crate::runtime::TAG_OBJECT, crate::runtime::TAG_INT],
                fields: vec![
                    MirFieldLayout {
                        name: "s".into(),
                        ty: TyKind::Class("Holder".into()),
                        field_idx: 0,
                        slot_offset: 0,
                        num_slots: 1,
                        byte_offset: hdr as i64,
                        storage: MirFieldStorageKind::InlineStruct {
                            struct_name: "Holder".into(),
                            byte_size: 8,
                            num_slots: 1,
                        },
                    },
                    MirFieldLayout {
                        name: "pt".into(),
                        ty: TyKind::Class("Point".into()),
                        field_idx: 1,
                        slot_offset: 1,
                        num_slots: 1,
                        byte_offset: (hdr + 8) as i64,
                        storage: MirFieldStorageKind::InlineStruct {
                            struct_name: "Point".into(),
                            byte_size: 8,
                            num_slots: 1,
                        },
                    },
                ],
            },
        );
        layouts.insert(
            "DynBox".into(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "DynBox".into(),
                type_id: 4,
                is_structure: false,
                header_bytes: hdr,
                num_slots: 2,
                byte_size: hdr + 16,
                flags: crate::runtime::META_MAY_CYCLE,
                slot_tags: vec![
                    crate::runtime::SLOT_TAG_DYNAMIC_PAYLOAD,
                    crate::runtime::SLOT_TAG_DYNAMIC_TAG,
                ],
                fields: vec![MirFieldLayout {
                    name: "any_f".into(),
                    ty: TyKind::Any,
                    field_idx: 0,
                    slot_offset: 0,
                    num_slots: 2,
                    byte_offset: hdr as i64,
                    storage: MirFieldStorageKind::DynamicAny,
                }],
            },
        );

        let stub_fn = |name: &str, params: Vec<(&str, TyKind)>, ret_ty: TyKind| MirFunction {
            name: name.into(),
            sig: MirFuncSig {
                params: params.iter().map(|(_, ty)| ty.clone()).collect(),
                return_ty: ret_ty.clone(),
            },
            locals: params
                .into_iter()
                .enumerate()
                .map(|(i, (lname, ty))| MirLocal {
                    id: i as LocalId,
                    name: lname.into(),
                    ty,
                })
                .collect(),
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![],
                terminator: Some(if ret_ty == TyKind::Void {
                    MirTerminator::ReturnVoid
                } else {
                    MirTerminator::Return(MirOperand::ConstInt(0))
                }),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };

        let mut locals = vec![
            MirLocal {
                id: 0,
                name: "c".into(),
                ty: TyKind::Class("Node".into()),
            },
            MirLocal {
                id: 1,
                name: "d".into(),
                ty: TyKind::Class("DynBox".into()),
            },
        ];
        for id in 2..=14 {
            locals.push(MirLocal {
                id,
                name: format!("t{id}"),
                ty: TyKind::Int64,
            });
        }
        let caller = MirFunction {
            name: "caller".into(),
            sig: MirFuncSig {
                params: vec![TyKind::Class("Node".into()), TyKind::Class("DynBox".into())],
                return_ty: TyKind::Void,
            },
            locals,
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(
                        2,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_ptr_offset".into(),
                            args: vec![MirOperand::Local(0), MirOperand::ConstInt(hdr as i64)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        3,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_ptr_offset".into(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt((hdr + 8) as i64),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_obj_store_ptr".into(),
                            args: vec![
                                MirOperand::Local(2),
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                MirOperand::Local(0),
                                MirOperand::ConstInt(1),
                                MirOperand::ConstInt(0),
                            ],
                            arg_types: vec![TyKind::Int64; 6],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        5,
                        MirRValue::Call {
                            func: "Holder::set_p".into(),
                            args: vec![MirOperand::Local(2), MirOperand::Local(0)],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        6,
                        MirRValue::Call {
                            func: "Holder::get_p".into(),
                            args: vec![MirOperand::Local(2)],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        7,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_struct_stack_alloc".into(),
                            args: vec![
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(1),
                                MirOperand::ConstInt(8),
                            ],
                            arg_types: vec![TyKind::Int64; 3],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        8,
                        MirRValue::Call {
                            func: "Holder::set_p_sret".into(),
                            args: vec![
                                MirOperand::Local(7),
                                MirOperand::Local(2),
                                MirOperand::Local(0),
                            ],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        9,
                        MirRValue::Call {
                            func: "Point::bump".into(),
                            args: vec![MirOperand::Local(3)],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        10,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_set".into(),
                            args: vec![
                                MirOperand::Local(1),
                                MirOperand::ConstInt(0),
                                MirOperand::Local(0),
                            ],
                            arg_types: vec![TyKind::Int64; 3],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        11,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_set_tag".into(),
                            args: vec![
                                MirOperand::Local(1),
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                            ],
                            arg_types: vec![TyKind::Int64; 3],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        12,
                        MirRValue::RuntimeCall {
                            func: "talqor_closure_set_env".into(),
                            args: vec![
                                MirOperand::Local(1),
                                MirOperand::ConstInt(0),
                                MirOperand::Local(0),
                            ],
                            arg_types: vec![TyKind::Int64; 3],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        13,
                        MirRValue::RuntimeCall {
                            func: "talqor_closure_set_env_tag".into(),
                            args: vec![
                                MirOperand::Local(1),
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                            ],
                            arg_types: vec![TyKind::Int64; 3],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        14,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_obj_store_any".into(),
                            args: vec![
                                MirOperand::Local(1),
                                MirOperand::ConstInt(hdr as i64),
                                MirOperand::Local(0),
                                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                MirOperand::ConstInt(1),
                                MirOperand::ConstInt(0),
                            ],
                            arg_types: vec![TyKind::Int64; 6],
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

        let mut abis = ModuleCallAbiMap::new();
        abis.insert(
            "Holder::set_p".into(),
            FunctionCallAbiSummary {
                param_access: vec![ArgumentAccess::Write, ArgumentAccess::Capture],
                param_ownership: vec![ParamOwnership::None, ParamOwnership::Borrowed],
                param_no_header_writes: vec![false, false],
                return_ownership: ReturnOwnership::None,
                is_internal_direct_only: true,
                field_writes: crate::mir::opt::FieldWriteSummary::UNANALYZED,
            },
        );
        abis.insert(
            "Holder::get_p".into(),
            FunctionCallAbiSummary {
                param_access: vec![ArgumentAccess::Read],
                param_ownership: vec![ParamOwnership::None],
                param_no_header_writes: vec![true],
                return_ownership: ReturnOwnership::None,
                is_internal_direct_only: true,
                field_writes: crate::mir::opt::FieldWriteSummary::UNANALYZED,
            },
        );
        abis.insert(
            "Holder::set_p_sret".into(),
            FunctionCallAbiSummary {
                param_access: vec![
                    ArgumentAccess::Write,
                    ArgumentAccess::Write,
                    ArgumentAccess::Capture,
                ],
                param_ownership: vec![
                    ParamOwnership::None,
                    ParamOwnership::None,
                    ParamOwnership::Borrowed,
                ],
                param_no_header_writes: vec![false, false, false],
                return_ownership: ReturnOwnership::None,
                is_internal_direct_only: true,
                field_writes: crate::mir::opt::FieldWriteSummary::UNANALYZED,
            },
        );
        abis.insert(
            "Point::bump".into(),
            FunctionCallAbiSummary {
                param_access: vec![ArgumentAccess::Write],
                param_ownership: vec![ParamOwnership::None],
                param_no_header_writes: vec![false],
                return_ownership: ReturnOwnership::None,
                is_internal_direct_only: true,
                field_writes: crate::mir::opt::FieldWriteSummary::UNANALYZED,
            },
        );

        let module = MirModule {
            functions: vec![
                stub_fn(
                    "Holder::set_p",
                    vec![
                        ("self", TyKind::Class("Holder".into())),
                        ("v", TyKind::nullable(TyKind::Class("Node".into()))),
                    ],
                    TyKind::Void,
                ),
                stub_fn(
                    "Holder::get_p",
                    vec![("self", TyKind::Class("Holder".into()))],
                    TyKind::Int64,
                ),
                stub_fn(
                    "Holder::set_p_sret",
                    vec![
                        ("__sret", TyKind::Int64),
                        ("self", TyKind::Class("Holder".into())),
                        ("v", TyKind::nullable(TyKind::Class("Node".into()))),
                    ],
                    TyKind::Void,
                ),
                stub_fn(
                    "Point::bump",
                    vec![("self", TyKind::Class("Point".into()))],
                    TyKind::Void,
                ),
                caller,
            ],
            externs: Vec::new(),
            type_layouts: layouts.clone(),
        };

        let low_mod = prepare_low_module(&module, Some(&abis), None, LowPrepareOptions::default())
            .expect("prepare_low_module succeeds");
        let lf = &low_mod.functions[4];
        assert!(low_mod.functions[2].signature.is_sret);

        // `obj_store_ptr(ptr_offset(c, hdr), 0, ...)` folded to `(c, hdr)`.
        match &lf.blocks[0].instructions[2].op {
            LowOp::Call { args, .. } => {
                assert_eq!(args[0].kind, LowOperandKind::Value(0));
                assert_eq!(args[0].ty, LowType::Pointer(LowPointerKind::Object));
                assert_eq!(args[1].kind, LowOperandKind::ConstInt(hdr as i64));
            }
            other => panic!("expected folded obj_store_ptr call, got {other:?}"),
        }

        // Inline struct barriers: emitted on `set_p` (`arg_index=0`) and `set_p_sret` (`arg_index=1`),
        // omitted on read-only `get_p` and scalar-struct `Point::bump`.
        assert_eq!(lf.inline_struct_barriers.len(), 2);
        let b_set = &lf.inline_struct_barriers[&(0, 3)];
        assert_eq!(b_set.len(), 1);
        assert_eq!(b_set[0].root, 0);
        assert_eq!(b_set[0].slot_offset, 0);
        assert_eq!(b_set[0].num_slots, 1);
        assert_eq!(b_set[0].arg_index, 0);
        assert!(b_set[0].site_id.is_some());
        let b_sret = &lf.inline_struct_barriers[&(0, 6)];
        assert_eq!(b_sret.len(), 1);
        assert_eq!(b_sret[0].arg_index, 1);
        assert_eq!(b_sret[0].slot_offset, 0);
        assert_eq!(b_sret[0].num_slots, 1);
        assert!(!lf.inline_struct_barriers.contains_key(&(0, 4)));
        assert!(!lf.inline_struct_barriers.contains_key(&(0, 7)));

        // `#126` C1: `talqor_obj_set` and `talqor_closure_set_env` omitted; `*_set_tag` indexed.
        assert!(!lf.site_id_by_inst.contains_key(&(0, 8)));
        assert!(lf.site_id_by_inst.contains_key(&(0, 9)));
        assert!(!lf.site_id_by_inst.contains_key(&(0, 10)));
        assert!(lf.site_id_by_inst.contains_key(&(0, 11)));

        // `#126` A4: `talqor_intrinsic_obj_store_any` indexed with `suggest_weak == false`.
        let any_sid = lf.site_id_by_inst[&(0, 12)] as usize;
        assert_eq!(low_mod.witness_sites[any_sid].owner_type.as_deref(), Some("DynBox"));
        assert_eq!(low_mod.witness_sites[any_sid].field_or_op, "any_f");
        assert!(!low_mod.witness_sites[any_sid].suggest_weak);

        // `#134` P4(a): `sscc_compile_stats.emitted` matches emitted `witness_sites.len()`
        // (2 inline-struct barriers + folded obj_store_ptr + 2 `*_set_tag` + obj_store_any = 6).
        assert_eq!(low_mod.witness_sites.len(), 6);
        assert_eq!(low_mod.sscc_compile_stats.emitted, 6);

        // `-O0` (`call_abis == None`): even `Holder::get_p` conservatively gets a barrier.
        let low_o0 = prepare_low_module(&module, None, None, LowPrepareOptions::default())
            .expect("prepare_low_module without call_abis succeeds");
        assert!(low_o0.functions[4].inline_struct_barriers.contains_key(&(0, 4)));
        assert!(!low_o0.functions[4].inline_struct_barriers.contains_key(&(0, 7)));

        // Fail-closed `inline_slice_may_close_cycle` on unaligned offset and forged `s_name`.
        let sccs = compute_type_sccs(&layouts);
        let node = layouts.get("Node");
        assert_eq!(
            inline_slice_may_close_cycle(node, (hdr + 4) as i64, Some("Holder"), &layouts, &sccs),
            (true, 0, u32::MAX)
        );
        assert_eq!(
            inline_slice_may_close_cycle(node, hdr as i64, Some("Point"), &layouts, &sccs),
            (true, 0, u32::MAX)
        );
    }

    #[test]
    fn ambiguous_heap_ptr_offset_rejected_on_mutating_call() {
        let hdr = crate::runtime::TALQOR_OBJ_HEADER_BYTES;
        let mut layouts = BTreeMap::new();
        layouts.insert("Node".into(), node_layout(3));
        let bad = MirFunction {
            name: "bad".into(),
            sig: MirFuncSig {
                params: vec![TyKind::Class("Node".into()), TyKind::Int64],
                return_ty: TyKind::Void,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "c".into(),
                    ty: TyKind::Class("Node".into()),
                },
                MirLocal {
                    id: 1,
                    name: "off".into(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 2,
                    name: "p".into(),
                    ty: TyKind::Int64,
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
                        2,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_ptr_offset".into(),
                            args: vec![MirOperand::Local(0), MirOperand::Local(1)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        3,
                        MirRValue::Call {
                            func: "opaque_mut".into(),
                            args: vec![MirOperand::Local(2)],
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
        let module = MirModule {
            functions: vec![
                MirFunction {
                    name: "opaque_mut".into(),
                    sig: MirFuncSig {
                        params: vec![TyKind::Int64],
                        return_ty: TyKind::Void,
                    },
                    locals: vec![MirLocal {
                        id: 0,
                        name: "p".into(),
                        ty: TyKind::Int64,
                    }],
                    blocks: vec![MirBlock {
                        id: 0,
                        stmts: vec![],
                        terminator: Some(MirTerminator::ReturnVoid),
                    }],
                    is_closure_body: false,
                    is_async_resume: false,
                    moved_locals: HashSet::new(),
                },
                bad,
            ],
            externs: Vec::new(),
            type_layouts: layouts.clone(),
        };
        let err = prepare_low_module(&module, None, None, LowPrepareOptions::default())
            .expect_err("dynamic heap ptr_offset must fail closed");
        assert!(err.contains("ambiguous"), "unexpected err: {err}");
        let sccs = compute_type_sccs(&layouts);
        assert_eq!(
            inline_slice_may_close_cycle(None, hdr as i64, None, &layouts, &sccs),
            (true, 0, u32::MAX)
        );

        // `#134` P1: non-`Object` heap root (e.g. `List`) must fail closed.
        let mut non_obj = module;
        non_obj.functions[1].sig.params[0] = TyKind::List(Box::new(TyKind::Int64));
        non_obj.functions[1].locals[0].ty = TyKind::List(Box::new(TyKind::Int64));
        non_obj.functions[1].blocks[0].stmts[0] = MirStmt::Assign(
            2,
            MirRValue::RuntimeCall {
                func: "talqor_intrinsic_ptr_offset".into(),
                args: vec![MirOperand::Local(0), MirOperand::ConstInt(hdr as i64)],
                arg_types: vec![TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Int64,
            },
        );
        let non_obj_err = prepare_low_module(&non_obj, None, None, LowPrepareOptions::default())
            .expect_err("non-Object ptr_offset root must fail closed");
        assert!(
            non_obj_err.contains("non-Object"),
            "unexpected err: {non_obj_err}"
        );
    }
}
