use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::time::{Duration, Instant};

use crate::ast::BinaryOp;
use crate::mir::low::{ModuleCallAbiMap, SsccCompileStats};
use crate::mir::{MirModule, MirOperand, MirRValue, MirStmt, MirTerminator};

use super::analysis::{
    analyze_control_flow, analyze_induction_variables, analyze_loops, DominatorTree,
};
use super::arc_cleanup::ArcCleanupPass;
use super::async_ready::{analyze_async_readiness, AsyncReadinessClass};
use super::async_shadow::AsyncShadowRewritePass;
use super::async_spill::AsyncSpillNarrowingPass;
use super::bounds::BoundsCheckHoistingPass;
use super::call_graph::{analyze_call_graph, CallGraph};
use super::cfg::CfgSimplifyPass;
use super::compact_locals::CompactLocalsPass;
use super::const_prop::LocalConstCopyPropPass;
use super::container_v15::{
    ListFusedElementLoadPass, ListPipelineFusionPass, ListReservedPushPass, TypedI64BufferPass,
};
use super::dce::DeadAssignElimPass;
use super::effect::{classify_runtime_call, RuntimeEffect};
use super::escape_v2::analyze_escape_v2;
use super::fusion::ListDirectIterationPass;
use super::inline::InlineSmallLeafPass;
use super::intrinsic::{
    is_intrinsic_runtime_call, DiagnosticMarkerLoweringPass, MirRuntimeIntrinsic,
    RuntimeIntrinsicRecognitionPass,
};
use super::json_v15::JsonLiteralSpecializationPass;
use super::literal_pool::LiteralPoolPass;
use super::mid_arc_opt::MidArcOptPass;
use super::mid_opt::MidOptPass;
use super::miss::{
    analyze_optimization_records, records_for_diagnostic_marker, OptimizationOutcome,
};
use super::ownership::analyze_ownership;
use super::pass::{
    CompileTimeDiagnostic, MirPass, MirStatsMode, OptLevel, OptimizeOptions, PassContext,
};
use super::scalar_loop::ScalarSsaOptimizationPass;
use super::shape::analyze_shapes;
use super::specialize::ArgSpecializationPass;
use super::sroa::ScalarReplacementPass;
use super::string_builder::StringBuilderLoweringPass;
use super::text_len::TextLenSpecializationPass;
use super::verify::verify_module;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ModuleStats {
    pub functions: usize,
    pub locals: usize,
    pub blocks: usize,
    pub statements: usize,
    pub direct_calls: usize,
    pub inlineable_callsites: usize,
    pub closure_calls: usize,
    pub loop_headers: usize,
    pub back_edges: usize,
    pub runtime_calls: usize,
    pub runtime_intrinsic_calls: usize,
    pub backend_fast_path_len_loads: usize,
    pub backend_fast_path_guarded_loads: usize,
    pub backend_fast_path_identities: usize,
    pub backend_runtime_intrinsic_fallbacks: usize,
    pub arc_runtime_calls: usize,
    pub allocation_runtime_calls: usize,
    pub task_runtime_calls: usize,
    pub task_slot_gets: usize,
    pub task_slot_sets: usize,
    pub async_resume_blocks: usize,
    pub await_sites: usize,
    pub state_tests: usize,
    pub async_ready_immediate_pure: usize,
    pub async_ready_immediate_side_effectful: usize,
    pub async_single_await_linear: usize,
    pub async_multi_await_linear: usize,
    pub async_branchy_await: usize,
    pub async_maybe_pending: usize,
    pub async_timer_or_host_dependent: usize,
    pub ownership_non_escaping: usize,
    pub ownership_consumed: usize,
    pub ownership_borrowed: usize,
    pub ownership_maybe_escaping: usize,
    pub ownership_handoff_candidates: usize,
    pub iterator_runtime_calls: usize,
    pub range_runtime_calls: usize,
    pub induction_var_candidates: usize,
    pub shape_known_lists: usize,
    pub shape_fixed_vectors: usize,
    pub shape_strings: usize,
    pub shape_string_builder_candidates: usize,
    pub shape_short_lived_objects: usize,
    pub shape_tasks: usize,
    pub shape_unknown: usize,
    pub shape_invalidations: usize,
    pub escape_non_escaping: usize,
    pub escape_returned: usize,
    pub escape_stored_to_container: usize,
    pub escape_stored_to_object_field: usize,
    pub escape_captured_closure: usize,
    pub escape_task_spilled: usize,
    pub escape_runtime_callback_args: usize,
    pub escape_unknown_call_args: usize,
    pub optimization_candidates: usize,
    pub optimization_hits: usize,
    pub optimization_misses: usize,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FunctionStats {
    pub name: String,
    pub locals: usize,
    pub blocks: usize,
    pub statements: usize,
    pub direct_calls: usize,
    pub inlineable_callsites: usize,
    pub closure_calls: usize,
    pub call_density_per_1000_stmts: usize,
    pub helper_shape: String,
    pub call_eligible: bool,
    pub call_excluded_reason: Option<String>,
    pub loop_headers: usize,
    pub back_edges: usize,
    pub runtime_calls: usize,
    pub runtime_intrinsic_calls: usize,
    pub backend_fast_path_len_loads: usize,
    pub backend_fast_path_guarded_loads: usize,
    pub backend_fast_path_identities: usize,
    pub backend_runtime_intrinsic_fallbacks: usize,
    pub arc_runtime_calls: usize,
    pub allocation_runtime_calls: usize,
    pub task_runtime_calls: usize,
    pub task_slot_gets: usize,
    pub task_slot_sets: usize,
    pub async_resume_blocks: usize,
    pub await_sites: usize,
    pub state_tests: usize,
    pub async_classification: String,
    pub async_classification_reason: String,
    pub async_ready_immediate_pure: usize,
    pub async_ready_immediate_side_effectful: usize,
    pub async_single_await_linear: usize,
    pub async_multi_await_linear: usize,
    pub async_branchy_await: usize,
    pub async_maybe_pending: usize,
    pub async_timer_or_host_dependent: usize,
    pub ownership_non_escaping: usize,
    pub ownership_consumed: usize,
    pub ownership_borrowed: usize,
    pub ownership_maybe_escaping: usize,
    pub ownership_handoff_candidates: usize,
    pub iterator_runtime_calls: usize,
    pub range_runtime_calls: usize,
    pub induction_var_candidates: usize,
    pub shape_known_lists: usize,
    pub shape_fixed_vectors: usize,
    pub shape_strings: usize,
    pub shape_string_builder_candidates: usize,
    pub shape_short_lived_objects: usize,
    pub shape_tasks: usize,
    pub shape_unknown: usize,
    pub shape_invalidations: usize,
    pub escape_non_escaping: usize,
    pub escape_returned: usize,
    pub escape_stored_to_container: usize,
    pub escape_stored_to_object_field: usize,
    pub escape_captured_closure: usize,
    pub escape_task_spilled: usize,
    pub escape_runtime_callback_args: usize,
    pub escape_unknown_call_args: usize,
    pub optimization_candidates: usize,
    pub optimization_hits: usize,
    pub optimization_misses: usize,
    pub shape_diagnostics: Vec<String>,
    pub escape_diagnostics: Vec<String>,
    pub optimization_records: Vec<String>,
    pub optimization_records_by_candidate: BTreeMap<String, usize>,
    pub optimization_misses_by_reason: BTreeMap<String, usize>,
    pub runtime_calls_by_callee: BTreeMap<String, usize>,
    pub runtime_calls_by_effect: BTreeMap<String, usize>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ModuleDiagnostics {
    pub totals: ModuleStats,
    pub functions: Vec<FunctionStats>,
}

#[derive(Debug, Clone)]
pub struct PassReport {
    pub name: &'static str,
    pub changed: bool,
    pub elapsed: Duration,
    pub before: ModuleStats,
    pub after: ModuleStats,
}

#[derive(Debug, Clone)]
pub struct OptimizationReport {
    pub opt_level: OptLevel,
    pub before: ModuleStats,
    pub after: ModuleStats,
    pub before_diagnostics: ModuleDiagnostics,
    pub after_diagnostics: ModuleDiagnostics,
    pub total_time: Duration,
    pub passes: Vec<PassReport>,
    pub call_abis: ModuleCallAbiMap,
    pub sscc_compile_stats: SsccCompileStats,
}

pub fn optimize_module(
    module: &mut MirModule,
    options: OptimizeOptions,
) -> Result<OptimizationReport, String> {
    if options.verify_module {
        verify_module(module)?;
    }

    if options.dump.before_optimization {
        dump_module(
            &format!("MIR before optimization ({})", options.opt_level.as_str()),
            module,
        );
    }

    let before_diagnostics = match options.stats_mode {
        MirStatsMode::None => ModuleDiagnostics::default(),
        MirStatsMode::Summary | MirStatsMode::PerPass => collect_diagnostics(module),
    };
    let before = before_diagnostics.totals;
    let mut current_stats = before;
    let mut ctx = PassContext::new(options.opt_level)
        .with_scalar_ssa(options.enable_scalar_ssa)
        .with_inlining(options.enable_inlining)
        .with_ip_specialization(options.enable_ip_specialization)
        .with_runtime_intrinsics(options.enable_runtime_intrinsics)
        .with_sroa(options.enable_sroa)
        .with_bounds(options.enable_bounds)
        .with_container_fusion(options.enable_container_fusion)
        .with_string_builder(options.enable_string_builder)
        .with_mid_opt(options.enable_mid_opt)
        .with_ownership_opt(options.enable_ownership_opt)
        .with_sscc_elision(options.enable_sscc_elision);
    let pipeline = build_pipeline(options.opt_level);
    let mut pass_reports = Vec::with_capacity(pipeline.len());
    let mut total_time = Duration::ZERO;

    for pass in pipeline {
        let before_pass = match options.stats_mode {
            MirStatsMode::PerPass => current_stats,
            MirStatsMode::None | MirStatsMode::Summary => ModuleStats::default(),
        };
        let prev_diagnostics_len = ctx.compile_time_diagnostics().len();
        let start = Instant::now();
        let result = pass.run(module, &mut ctx);
        let elapsed = start.elapsed();
        total_time += elapsed;
        ctx.analysis_manager_mut()
            .invalidate(module, result.preserved_analyses);

        if options.verify_after_each_pass {
            verify_module(module).map_err(|error| format!("after {}: {}", pass.name(), error))?;
        }

        if options.dump.after_each_pass {
            dump_module(&format!("MIR after pass {}", pass.name()), module);
        }

        let after_pass = match options.stats_mode {
            MirStatsMode::PerPass => {
                if result.changed || ctx.compile_time_diagnostics().len() != prev_diagnostics_len {
                    current_stats =
                        collect_stats_with_diagnostics(module, ctx.compile_time_diagnostics());
                }
                current_stats
            }
            MirStatsMode::None | MirStatsMode::Summary => ModuleStats::default(),
        };
        pass_reports.push(PassReport {
            name: pass.name(),
            changed: result.changed,
            elapsed,
            before: before_pass,
            after: after_pass,
        });
    }

    if options.verify_module {
        verify_module(module)?;
        if matches!(options.opt_level, OptLevel::O1 | OptLevel::O2) {
            verify_persistent_ir(module, &mut ctx)?;
        }
    }

    if options.dump.after_optimization {
        dump_module(
            &format!("MIR after optimization ({})", options.opt_level.as_str()),
            module,
        );
    }

    let after_diagnostics = match options.stats_mode {
        MirStatsMode::None => ModuleDiagnostics::default(),
        MirStatsMode::Summary | MirStatsMode::PerPass => {
            let mut diagnostics = collect_diagnostics(module);
            merge_compile_time_diagnostics(&mut diagnostics, ctx.compile_time_diagnostics());
            diagnostics
        }
    };

    Ok(OptimizationReport {
        opt_level: options.opt_level,
        before,
        after: after_diagnostics.totals,
        before_diagnostics,
        after_diagnostics,
        total_time,
        passes: pass_reports,
        sscc_compile_stats: ctx.sscc_compile_stats(),
        call_abis: ctx.call_abis().clone(),
    })
}

fn build_pipeline(level: OptLevel) -> Vec<Box<dyn MirPass>> {
    match level {
        OptLevel::O0 => Vec::new(),
        OptLevel::O1 => vec![
            Box::<CfgSimplifyPass>::default(),
            Box::<LocalConstCopyPropPass>::default(),
            Box::<DeadAssignElimPass>::default(),
            Box::<CfgSimplifyPass>::default(),
            Box::<RuntimeIntrinsicRecognitionPass>::default(),
            Box::<BoundsCheckHoistingPass>::default(),
            Box::<AsyncShadowRewritePass>::default(),
            Box::<DiagnosticMarkerLoweringPass>::default(),
            Box::<ArcCleanupPass>::default(),
            Box::<AsyncSpillNarrowingPass>::default(),
            Box::<CfgSimplifyPass>::default(),
            Box::<MidArcOptPass>::default(),
            Box::<CompactLocalsPass>::default(),
        ],
        OptLevel::O2 => vec![
            Box::<CfgSimplifyPass>::default(),
            Box::<LocalConstCopyPropPass>::default(),
            Box::<DeadAssignElimPass>::default(),
            Box::<CfgSimplifyPass>::default(),
            Box::<RuntimeIntrinsicRecognitionPass>::default(),
            Box::<ListReservedPushPass>::default(),
            Box::<ListDirectIterationPass>::default(),
            Box::<BoundsCheckHoistingPass>::default(),
            Box::<ListFusedElementLoadPass>::default(),
            Box::<TypedI64BufferPass>::default(),
            Box::<ListPipelineFusionPass>::default(),
            Box::<DiagnosticMarkerLoweringPass>::default(),
            Box::<ArgSpecializationPass>::default(),
            Box::<LocalConstCopyPropPass>::default(),
            Box::<DeadAssignElimPass>::default(),
            Box::<CfgSimplifyPass>::default(),
            Box::<InlineSmallLeafPass>::default(),
            Box::<StringBuilderLoweringPass>::default(),
            Box::<DeadAssignElimPass>::default(),
            Box::<TextLenSpecializationPass>::default(),
            Box::<JsonLiteralSpecializationPass>::default(),
            Box::<DiagnosticMarkerLoweringPass>::default(),
            Box::<ScalarSsaOptimizationPass>::default(),
            Box::<ScalarReplacementPass>::default(),
            Box::<BoundsCheckHoistingPass>::default(),
            Box::<ListFusedElementLoadPass>::default(),
            Box::<TypedI64BufferPass>::default(),
            Box::<ListPipelineFusionPass>::default(),
            Box::<DiagnosticMarkerLoweringPass>::default(),
            Box::<LocalConstCopyPropPass>::default(),
            Box::<DeadAssignElimPass>::default(),
            Box::<CfgSimplifyPass>::default(),
            Box::<AsyncShadowRewritePass>::default(),
            Box::<DiagnosticMarkerLoweringPass>::default(),
            Box::<ArcCleanupPass>::default(),
            Box::<DeadAssignElimPass>::default(),
            Box::<InlineSmallLeafPass>::default(),
            Box::<LocalConstCopyPropPass>::default(),
            Box::<DeadAssignElimPass>::default(),
            Box::<CfgSimplifyPass>::default(),
            // Async direct-entry unfolding exposes ordinary scalar loops only
            // after the first SSA phase has already run.  Re-enter the scalar
            // optimizer here so those newly synchronous hot paths receive the
            // same loop reductions and value-numbering treatment.
            Box::<ScalarSsaOptimizationPass>::default(),
            Box::<LiteralPoolPass>::default(),
            Box::<ArcCleanupPass>::default(),
            Box::<AsyncSpillNarrowingPass>::default(),
            Box::<CfgSimplifyPass>::default(),
            Box::<MidArcOptPass>::default(),
            // Run `MidOptPass` strictly after `ArcCleanupPass` and `MidArcOptPass` so
            // `MidInliner` never bakes pre-elision entry `talqor_arc_retain` / exit
            // `talqor_arc_release` pairs into hot callers or blocks `ArcCleanupPass` /
            // `MidArcOptPass` T1–T3 (`#139` / `#140`). Do NOT run `DeadAssignElimPass`
            // or `ArcCleanupPass` after `MidArcOptPass`: `dce.rs:68-75` strips T1/T2
            // dead `v = 0` clears (`#141`), and `arc_cleanup.rs` does not read T1 `Move`
            // annotations from `ctx.call_abis()`.
            Box::<MidOptPass>::default(),
            Box::<CfgSimplifyPass>::default(),
            Box::<MidArcOptPass>::default(),
            Box::<CompactLocalsPass>::default(),
        ],
    }
}

/// Keep the persistent typed IRs on the production O2 path even while native
/// code generation is migrated operation-by-operation.  This turns their
/// structural and proof verifiers into a hard compiler gate instead of
/// allowing the new representations to drift as test-only scaffolding.
fn verify_persistent_ir(module: &MirModule, ctx: &mut PassContext) -> Result<(), String> {
    crate::mir::low::verify_type_layouts(&module.type_layouts)
        .map_err(|error| format!("LowMIR type layout verification: {error}"))?;
    let sccs = super::type_scc::compute_type_sccs(&module.type_layouts);
    let call_abis = ctx.call_abis().clone();
    let call_abis_opt = (!call_abis.is_empty()).then_some(&call_abis);
    let emit_proofs = ctx.enable_sscc_elision;
    for function in &module.functions {
        let mid = crate::mir::mid::MidFunction::from_mir(function)
            .map_err(|error| format!("MidMIR lowering '{}': {}", function.name, error))?;
        mid.verify()
            .map_err(|error| format!("MidMIR verification '{}': {}", function.name, error))?;
        let mut low = crate::mir::low::LowFunction::from_mid_with_abis(
            &mid,
            &module.type_layouts,
            call_abis_opt,
        )
        .map_err(|error| format!("LowMIR lowering '{}': {}", function.name, error))?;
        let stats = super::acyclic_witness::analyze_and_attach_witnesses(
            &mut low,
            &mid,
            &sccs,
            call_abis_opt,
            emit_proofs,
        )
        .map_err(|error| format!("LowMIR witness analysis '{}': {}", function.name, error))?;
        ctx.record_sscc_compile_stats(stats);
        // `from_mid_with_abis` already verified `low`, and `attach_verified_proofs`
        // re-verifies whenever new proofs are appended (`#81` #9).
    }
    Ok(())
}

fn merge_compile_time_diagnostics(
    diagnostics: &mut ModuleDiagnostics,
    events: &[CompileTimeDiagnostic],
) {
    for event in events {
        let Some(function) = diagnostics
            .functions
            .iter_mut()
            .find(|stats| stats.name == event.function)
        else {
            continue;
        };
        for record in records_for_diagnostic_marker(&event.marker, event.block, event.local) {
            function.optimization_candidates += 1;
            function.optimization_hits += 1;
            function.optimization_records.push(record.diagnostic());
            *function
                .optimization_records_by_candidate
                .entry(record.candidate.label().to_string())
                .or_insert(0) += 1;
            diagnostics.totals.optimization_candidates += 1;
            diagnostics.totals.optimization_hits += 1;
        }
    }
}

pub fn collect_stats(module: &MirModule) -> ModuleStats {
    collect_diagnostics(module).totals
}

fn collect_stats_with_diagnostics(
    module: &MirModule,
    events: &[CompileTimeDiagnostic],
) -> ModuleStats {
    let mut diagnostics = collect_diagnostics(module);
    merge_compile_time_diagnostics(&mut diagnostics, events);
    diagnostics.totals
}

pub fn collect_diagnostics(module: &MirModule) -> ModuleDiagnostics {
    let call_graph = analyze_call_graph(module);
    let mut totals = ModuleStats {
        functions: module.functions.len(),
        ..ModuleStats::default()
    };
    let mut functions = Vec::with_capacity(module.functions.len());

    for func in &module.functions {
        let stats = analyze_function(func, &call_graph);
        totals.locals += stats.locals;
        totals.blocks += stats.blocks;
        totals.statements += stats.statements;
        totals.direct_calls += stats.direct_calls;
        totals.inlineable_callsites += stats.inlineable_callsites;
        totals.closure_calls += stats.closure_calls;
        totals.loop_headers += stats.loop_headers;
        totals.back_edges += stats.back_edges;
        totals.runtime_calls += stats.runtime_calls;
        totals.arc_runtime_calls += stats.arc_runtime_calls;
        totals.allocation_runtime_calls += stats.allocation_runtime_calls;
        totals.task_runtime_calls += stats.task_runtime_calls;
        totals.task_slot_gets += stats.task_slot_gets;
        totals.task_slot_sets += stats.task_slot_sets;
        totals.async_resume_blocks += stats.async_resume_blocks;
        totals.await_sites += stats.await_sites;
        totals.state_tests += stats.state_tests;
        totals.async_ready_immediate_pure += stats.async_ready_immediate_pure;
        totals.async_ready_immediate_side_effectful += stats.async_ready_immediate_side_effectful;
        totals.async_single_await_linear += stats.async_single_await_linear;
        totals.async_multi_await_linear += stats.async_multi_await_linear;
        totals.async_branchy_await += stats.async_branchy_await;
        totals.async_maybe_pending += stats.async_maybe_pending;
        totals.async_timer_or_host_dependent += stats.async_timer_or_host_dependent;
        totals.ownership_non_escaping += stats.ownership_non_escaping;
        totals.ownership_consumed += stats.ownership_consumed;
        totals.ownership_borrowed += stats.ownership_borrowed;
        totals.ownership_maybe_escaping += stats.ownership_maybe_escaping;
        totals.ownership_handoff_candidates += stats.ownership_handoff_candidates;
        totals.iterator_runtime_calls += stats.iterator_runtime_calls;
        totals.range_runtime_calls += stats.range_runtime_calls;
        totals.induction_var_candidates += stats.induction_var_candidates;
        totals.runtime_intrinsic_calls += stats.runtime_intrinsic_calls;
        totals.backend_fast_path_len_loads += stats.backend_fast_path_len_loads;
        totals.backend_fast_path_guarded_loads += stats.backend_fast_path_guarded_loads;
        totals.backend_fast_path_identities += stats.backend_fast_path_identities;
        totals.backend_runtime_intrinsic_fallbacks += stats.backend_runtime_intrinsic_fallbacks;
        totals.shape_known_lists += stats.shape_known_lists;
        totals.shape_fixed_vectors += stats.shape_fixed_vectors;
        totals.shape_strings += stats.shape_strings;
        totals.shape_string_builder_candidates += stats.shape_string_builder_candidates;
        totals.shape_short_lived_objects += stats.shape_short_lived_objects;
        totals.shape_tasks += stats.shape_tasks;
        totals.shape_unknown += stats.shape_unknown;
        totals.shape_invalidations += stats.shape_invalidations;
        totals.escape_non_escaping += stats.escape_non_escaping;
        totals.escape_returned += stats.escape_returned;
        totals.escape_stored_to_container += stats.escape_stored_to_container;
        totals.escape_stored_to_object_field += stats.escape_stored_to_object_field;
        totals.escape_captured_closure += stats.escape_captured_closure;
        totals.escape_task_spilled += stats.escape_task_spilled;
        totals.escape_runtime_callback_args += stats.escape_runtime_callback_args;
        totals.escape_unknown_call_args += stats.escape_unknown_call_args;
        totals.optimization_candidates += stats.optimization_candidates;
        totals.optimization_hits += stats.optimization_hits;
        totals.optimization_misses += stats.optimization_misses;
        functions.push(stats);
    }

    ModuleDiagnostics { totals, functions }
}

fn analyze_function(func: &crate::mir::MirFunction, call_graph: &CallGraph) -> FunctionStats {
    let mut runtime_calls_by_callee = BTreeMap::new();
    let mut runtime_calls_by_effect = BTreeMap::new();
    let mut back_edge_targets = BTreeSet::new();
    let mut statements = 0usize;
    let mut direct_calls = 0usize;
    let mut closure_calls = 0usize;
    let mut runtime_calls = 0usize;
    let mut runtime_intrinsic_calls = 0usize;
    let mut backend_fast_path_len_loads = 0usize;
    let mut backend_fast_path_guarded_loads = 0usize;
    let mut backend_fast_path_identities = 0usize;
    let mut backend_runtime_intrinsic_fallbacks = 0usize;
    let mut arc_runtime_calls = 0usize;
    let mut allocation_runtime_calls = 0usize;
    let mut task_runtime_calls = 0usize;
    let mut task_slot_gets = 0usize;
    let mut task_slot_sets = 0usize;
    let mut await_sites = 0usize;
    let mut state_tests = 0usize;
    let mut iterator_runtime_calls = 0usize;
    let mut range_runtime_calls = 0usize;
    let mut back_edges = 0usize;
    let mut task_state_locals = BTreeSet::new();

    for block in &func.blocks {
        statements += block.stmts.len();

        for stmt in &block.stmts {
            match stmt {
                MirStmt::Assign(_, MirRValue::Call { .. }) => {
                    direct_calls += 1;
                }
                MirStmt::Assign(_, MirRValue::ClosureCall { .. }) => {
                    closure_calls += 1;
                }
                MirStmt::Assign(
                    dst,
                    MirRValue::RuntimeCall {
                        func: callee, args, ..
                    },
                ) => {
                    runtime_calls += 1;
                    if is_intrinsic_runtime_call(callee) {
                        runtime_intrinsic_calls += 1;
                        match backend_fast_path_shape(callee, args) {
                            Some(BackendFastPathShape::LenLoad) => {
                                backend_fast_path_len_loads += 1;
                            }
                            Some(
                                BackendFastPathShape::GuardedLoad
                                | BackendFastPathShape::UncheckedLoad,
                            ) => {
                                backend_fast_path_guarded_loads += 1;
                            }
                            Some(BackendFastPathShape::Identity) => {
                                backend_fast_path_identities += 1;
                            }
                            None => {
                                backend_runtime_intrinsic_fallbacks += 1;
                            }
                        }
                    }
                    *runtime_calls_by_callee.entry(callee.clone()).or_insert(0) += 1;
                    let effect = classify_runtime_call(callee);
                    *runtime_calls_by_effect
                        .entry(runtime_effect_label(effect).to_string())
                        .or_insert(0) += 1;
                    if effect == RuntimeEffect::RetainRelease {
                        arc_runtime_calls += 1;
                    }
                    if effect == RuntimeEffect::AllocOnly
                        || is_allocation_heavy_runtime_call(callee)
                    {
                        allocation_runtime_calls += 1;
                    }
                    if callee.starts_with("talqor_task_") || callee.starts_with("talqor_timer_") {
                        task_runtime_calls += 1;
                    }
                    if is_task_slot_get(callee) {
                        task_slot_gets += 1;
                    }
                    if is_task_slot_set(callee) {
                        task_slot_sets += 1;
                    }
                    if callee == "talqor_task_get_state" {
                        task_state_locals.insert(*dst);
                    }
                    if func.is_async_resume && is_await_state_set(callee, args) {
                        await_sites += 1;
                    }
                    if is_iterator_runtime_call(callee) {
                        iterator_runtime_calls += 1;
                    }
                    if callee == "talqor_range" {
                        range_runtime_calls += 1;
                    }
                }
                MirStmt::Assign(_, MirRValue::StringBuilderAppendLiteral { .. }) => {
                    let callee = MirRuntimeIntrinsic::StringBuilderAppendLiteral.runtime_name();
                    runtime_calls += 1;
                    runtime_intrinsic_calls += 1;
                    backend_runtime_intrinsic_fallbacks += 1;
                    *runtime_calls_by_callee
                        .entry(callee.to_string())
                        .or_insert(0) += 1;
                    *runtime_calls_by_effect
                        .entry(runtime_effect_label(RuntimeEffect::Impure).to_string())
                        .or_insert(0) += 1;
                }
                MirStmt::Assign(_, MirRValue::BinaryOp(BinaryOp::Eq, left, right, _))
                    if func.is_async_resume
                        && is_async_state_test(left, right, &task_state_locals) =>
                {
                    state_tests += 1;
                }
                MirStmt::Assign(_, _) => {}
            }
        }

        if let Some(term) = &block.terminator {
            match term {
                MirTerminator::Goto(target) => {
                    note_back_edge(block.id, *target, &mut back_edges, &mut back_edge_targets);
                }
                MirTerminator::Branch {
                    then_block,
                    else_block,
                    ..
                } => {
                    note_back_edge(
                        block.id,
                        *then_block,
                        &mut back_edges,
                        &mut back_edge_targets,
                    );
                    note_back_edge(
                        block.id,
                        *else_block,
                        &mut back_edges,
                        &mut back_edge_targets,
                    );
                }
                MirTerminator::Return(_) | MirTerminator::ReturnVoid => {}
            }
        }
    }

    let cfg = analyze_control_flow(func);
    let dom = DominatorTree::compute(func, &cfg);
    let loops = analyze_loops(func, &cfg, &dom);
    let induction_candidates = analyze_induction_variables(func, &loops)
        .into_iter()
        .map(|info| info.local)
        .collect::<BTreeSet<_>>();
    let ownership = analyze_ownership(func);
    let shapes = analyze_shapes(func);
    let shape_diagnostics = shapes
        .diagnostics
        .iter()
        .map(|diag| format!("%{} {}: {}", diag.local, diag.shape.label(), diag.reason))
        .collect::<Vec<_>>();
    let escape = analyze_escape_v2(func);
    let escape_diagnostics = escape
        .diagnostics
        .iter()
        .map(|diag| format!("%{} {}: {}", diag.local, diag.class.label(), diag.reason))
        .collect::<Vec<_>>();
    let optimization_records = analyze_optimization_records(func);
    let optimization_hits = optimization_records
        .iter()
        .filter(|record| record.outcome == OptimizationOutcome::Hit)
        .count();
    let optimization_misses = optimization_records
        .iter()
        .filter(|record| record.outcome == OptimizationOutcome::Miss)
        .count();
    let mut optimization_records_by_candidate = BTreeMap::new();
    let mut optimization_misses_by_reason = BTreeMap::new();
    for record in &optimization_records {
        *optimization_records_by_candidate
            .entry(record.candidate.label().to_string())
            .or_insert(0) += 1;
        if record.outcome == OptimizationOutcome::Miss {
            *optimization_misses_by_reason
                .entry(record.reason.label().to_string())
                .or_insert(0) += 1;
        }
    }
    let optimization_record_diagnostics = optimization_records
        .iter()
        .map(|record| record.diagnostic())
        .collect::<Vec<_>>();
    let async_readiness = analyze_async_readiness(func);
    let (
        async_ready_immediate_pure,
        async_ready_immediate_side_effectful,
        async_single_await_linear,
        async_multi_await_linear,
        async_branchy_await,
        async_maybe_pending,
        async_timer_or_host_dependent,
    ) = async_class_counts(async_readiness.class);

    FunctionStats {
        name: func.name.clone(),
        locals: func.locals.len(),
        blocks: func.blocks.len(),
        statements,
        direct_calls,
        inlineable_callsites: call_graph
            .inlineable_callsites_by_caller
            .get(&func.name)
            .copied()
            .unwrap_or(0),
        closure_calls,
        call_density_per_1000_stmts: call_graph
            .functions
            .get(&func.name)
            .map(|info| info.call_density_per_1000_stmts)
            .unwrap_or(0),
        helper_shape: call_graph
            .functions
            .get(&func.name)
            .map(|info| info.helper_shape.to_string())
            .unwrap_or_else(|| "unknown".to_string()),
        call_eligible: call_graph
            .functions
            .get(&func.name)
            .map(|info| info.eligibility.eligible)
            .unwrap_or(false),
        call_excluded_reason: call_graph
            .functions
            .get(&func.name)
            .and_then(|info| info.eligibility.excluded_reason)
            .map(str::to_string),
        loop_headers: back_edge_targets.len(),
        back_edges,
        runtime_calls,
        runtime_intrinsic_calls,
        backend_fast_path_len_loads,
        backend_fast_path_guarded_loads,
        backend_fast_path_identities,
        backend_runtime_intrinsic_fallbacks,
        arc_runtime_calls,
        allocation_runtime_calls,
        task_runtime_calls,
        task_slot_gets,
        task_slot_sets,
        async_resume_blocks: if func.is_async_resume {
            func.blocks.len()
        } else {
            0
        },
        await_sites,
        state_tests,
        async_classification: async_readiness.class.label().to_string(),
        async_classification_reason: async_readiness.reason,
        async_ready_immediate_pure,
        async_ready_immediate_side_effectful,
        async_single_await_linear,
        async_multi_await_linear,
        async_branchy_await,
        async_maybe_pending,
        async_timer_or_host_dependent,
        ownership_non_escaping: ownership.non_escaping,
        ownership_consumed: ownership.consumed,
        ownership_borrowed: ownership.borrowed,
        ownership_maybe_escaping: ownership.maybe_escaping,
        ownership_handoff_candidates: ownership.handoff_candidates,
        iterator_runtime_calls,
        range_runtime_calls,
        induction_var_candidates: induction_candidates.len(),
        shape_known_lists: shapes.counts.known_lists,
        shape_fixed_vectors: shapes.counts.fixed_vectors,
        shape_strings: shapes.counts.strings,
        shape_string_builder_candidates: shapes.counts.string_builder_candidates,
        shape_short_lived_objects: shapes.counts.short_lived_objects,
        shape_tasks: shapes.counts.tasks,
        shape_unknown: shapes.counts.unknown,
        shape_invalidations: shapes.counts.invalidations,
        escape_non_escaping: escape.counts.non_escaping,
        escape_returned: escape.counts.returned,
        escape_stored_to_container: escape.counts.stored_to_container,
        escape_stored_to_object_field: escape.counts.stored_to_object_field,
        escape_captured_closure: escape.counts.captured_closure,
        escape_task_spilled: escape.counts.task_spilled,
        escape_runtime_callback_args: escape.counts.runtime_callback_args,
        escape_unknown_call_args: escape.counts.unknown_call_args,
        shape_diagnostics,
        escape_diagnostics,
        optimization_candidates: optimization_records.len(),
        optimization_hits,
        optimization_misses,
        optimization_records: optimization_record_diagnostics,
        optimization_records_by_candidate,
        optimization_misses_by_reason,
        runtime_calls_by_callee,
        runtime_calls_by_effect,
    }
}

fn async_class_counts(
    class: AsyncReadinessClass,
) -> (usize, usize, usize, usize, usize, usize, usize) {
    match class {
        AsyncReadinessClass::ReadyImmediatePure => (1, 0, 0, 0, 0, 0, 0),
        AsyncReadinessClass::ReadyImmediateSideEffectful => (0, 1, 0, 0, 0, 0, 0),
        AsyncReadinessClass::SingleAwaitLinear => (0, 0, 1, 0, 0, 0, 0),
        AsyncReadinessClass::MultiAwaitLinear => (0, 0, 0, 1, 0, 0, 0),
        AsyncReadinessClass::BranchyAwait => (0, 0, 0, 0, 1, 0, 0),
        AsyncReadinessClass::MaybePending => (0, 0, 0, 0, 0, 1, 0),
        AsyncReadinessClass::TimerOrHostDependent => (0, 0, 0, 0, 0, 0, 1),
        AsyncReadinessClass::NonAsync => (0, 0, 0, 0, 0, 0, 0),
    }
}

fn note_back_edge(
    source: u32,
    target: u32,
    back_edges: &mut usize,
    back_edge_targets: &mut BTreeSet<u32>,
) {
    if target <= source {
        *back_edges += 1;
        back_edge_targets.insert(target);
    }
}

fn is_iterator_runtime_call(func: &str) -> bool {
    func.starts_with("talqor_iter_")
}

fn is_allocation_heavy_runtime_call(func: &str) -> bool {
    matches!(
        func,
        "talqor_str_lit"
            | "talqor_str_from_bool"
            | "talqor_str_upper"
            | "talqor_str_lower"
            | "talqor_str_trim"
            | "talqor_str_replace"
            | "talqor_str_byte_slice"
            | "talqor_str_byte_slice_checked"
            | "talqor_str_char_at"
            | "talqor_str_split"
            | "talqor_json_loads_object"
            | "talqor_json_loads_array"
            | "talqor_json_dumps_dict"
            | "talqor_json_dumps_list"
    )
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BackendFastPathShape {
    LenLoad,
    GuardedLoad,
    UncheckedLoad,
    Identity,
}

fn backend_fast_path_shape(func: &str, args: &[MirOperand]) -> Option<BackendFastPathShape> {
    match func {
        "talqor_intrinsic_list_len_known" | "talqor_intrinsic_vector_len_known" => {
            Some(BackendFastPathShape::LenLoad)
        }
        "talqor_intrinsic_vector_get_unchecked_guarded"
        | "talqor_intrinsic_list_get_data_fused_i64" => Some(BackendFastPathShape::GuardedLoad),
        "talqor_intrinsic_vector_load_unchecked" => Some(BackendFastPathShape::UncheckedLoad),
        "talqor_intrinsic_typed_list_load_i64"
        | "talqor_intrinsic_typed_list_load_f64"
        | "talqor_intrinsic_typed_list_load_ptr"
        | "talqor_intrinsic_typed_list_store_i64"
        | "talqor_intrinsic_typed_list_store_f64"
        | "talqor_intrinsic_typed_list_store_ptr" => {
            if args.last() == Some(&MirOperand::ConstInt(0)) {
                Some(BackendFastPathShape::UncheckedLoad)
            } else {
                Some(BackendFastPathShape::GuardedLoad)
            }
        }
        "talqor_intrinsic_string_builder_finish" => Some(BackendFastPathShape::Identity),
        _ => None,
    }
}

fn is_task_slot_get(func: &str) -> bool {
    matches!(
        func,
        "talqor_task_get_local_i64" | "talqor_task_get_local_f64"
    )
}

fn is_task_slot_set(func: &str) -> bool {
    matches!(
        func,
        "talqor_task_set_local_i64" | "talqor_task_set_local_f64"
    )
}

fn is_await_state_set(func: &str, args: &[MirOperand]) -> bool {
    func == "talqor_task_set_state"
        && matches!(args, [_, MirOperand::ConstInt(state)] if *state > 0)
}

fn is_async_state_test(
    left: &MirOperand,
    right: &MirOperand,
    state_locals: &BTreeSet<u32>,
) -> bool {
    matches!(
        (left, right),
        (MirOperand::Local(local), MirOperand::ConstInt(_))
            | (MirOperand::ConstInt(_), MirOperand::Local(local))
            if state_locals.contains(local)
    )
}

fn runtime_effect_label(effect: RuntimeEffect) -> &'static str {
    match effect {
        RuntimeEffect::Pure => "pure",
        RuntimeEffect::ReadOnly => "read_only",
        RuntimeEffect::AllocOnly => "alloc_only",
        RuntimeEffect::RetainRelease => "retain_release",
        RuntimeEffect::MayRaise => "may_raise",
        RuntimeEffect::Impure => "impure",
    }
}

fn dump_module(title: &str, module: &MirModule) {
    eprintln!("=== {} ===", title);
    eprintln!("{}", render_module(module));
}

fn render_module(module: &MirModule) -> String {
    let mut out = String::new();
    for func in &module.functions {
        let _ = writeln!(
            out,
            "fn {}({}) -> {:?}",
            func.name,
            func.sig
                .params
                .iter()
                .map(|ty| format!("{:?}", ty))
                .collect::<Vec<_>>()
                .join(", "),
            func.sig.return_ty
        );
        if !func.locals.is_empty() {
            let _ = writeln!(out, "  locals:");
            for local in &func.locals {
                let _ = writeln!(out, "    %{} {}: {:?}", local.id, local.name, local.ty);
            }
        }
        for block in &func.blocks {
            let _ = writeln!(out, "  b{}:", block.id);
            for stmt in &block.stmts {
                let _ = writeln!(out, "    {}", render_stmt(stmt));
            }
            if let Some(term) = &block.terminator {
                let _ = writeln!(out, "    {}", render_terminator(term));
            }
        }
        let _ = writeln!(out);
    }
    out
}

fn render_stmt(stmt: &MirStmt) -> String {
    match stmt {
        MirStmt::Assign(dst, rvalue) => format!("%{} = {}", dst, render_rvalue(rvalue)),
    }
}

fn render_rvalue(rvalue: &MirRValue) -> String {
    match rvalue {
        MirRValue::Use(op) => format!("use {}", render_operand(op)),
        MirRValue::BinaryOp(op, left, right, ty) => format!(
            "{:?} {}, {} : {:?}",
            op,
            render_operand(left),
            render_operand(right),
            ty
        ),
        MirRValue::UnaryOp(op, operand, ty) => {
            format!("{:?} {} : {:?}", op, render_operand(operand), ty)
        }
        MirRValue::Call { func, args, ret_ty } => format!(
            "call {}({}) -> {:?}",
            func,
            render_operand_list(args),
            ret_ty
        ),
        MirRValue::RuntimeCall {
            func, args, ret_ty, ..
        } => {
            if let Some(intrinsic) = MirRuntimeIntrinsic::from_runtime_name(func) {
                format!(
                    "intrinsic {}({}) -> {:?}",
                    intrinsic.name(),
                    render_operand_list(args),
                    ret_ty
                )
            } else {
                format!(
                    "rtcall {}({}) -> {:?}",
                    func,
                    render_operand_list(args),
                    ret_ty
                )
            }
        }
        MirRValue::FuncAddr(name) => format!("func_addr {}", name),
        MirRValue::ClosureCall {
            closure,
            args,
            ret_ty,
            ..
        } => format!(
            "closure_call {}({}) -> {:?}",
            render_operand(closure),
            render_operand_list(args),
            ret_ty
        ),
        MirRValue::PrintInt(op) => format!("print_int {}", render_operand(op)),
        MirRValue::PrintFloat(op) => format!("print_float {}", render_operand(op)),
        MirRValue::PrintBool(op) => format!("print_bool {}", render_operand(op)),
        MirRValue::PrintStr(op) => format!("print_str {}", render_operand(op)),
        MirRValue::StrFromInt(op) => format!("str_from_int {}", render_operand(op)),
        MirRValue::StrFromFloat(op) => format!("str_from_float {}", render_operand(op)),
        MirRValue::StrConcat(left, right) => {
            format!(
                "str_concat {}, {}",
                render_operand(left),
                render_operand(right)
            )
        }
        MirRValue::StringLit(text) => format!("string_lit {:?}", text),
        MirRValue::ImmortalStringLit(text) => format!("immortal_string_lit {:?}", text),
        MirRValue::StringBuilderAppendLiteral { builder, text } => format!(
            "intrinsic string_builder_append_literal({}, {:?}) -> String",
            render_operand(builder),
            text
        ),
        MirRValue::PowInt(left, right) => {
            format!(
                "pow_int {}, {}",
                render_operand(left),
                render_operand(right)
            )
        }
        MirRValue::PowFloat(left, right) => {
            format!(
                "pow_float {}, {}",
                render_operand(left),
                render_operand(right)
            )
        }
    }
}

fn render_terminator(term: &MirTerminator) -> String {
    match term {
        MirTerminator::Return(op) => format!("return {}", render_operand(op)),
        MirTerminator::ReturnVoid => "return_void".to_string(),
        MirTerminator::Goto(target) => format!("goto b{}", target),
        MirTerminator::Branch {
            cond,
            then_block,
            else_block,
        } => format!(
            "branch {} -> b{}, b{}",
            render_operand(cond),
            then_block,
            else_block
        ),
    }
}

fn render_operand_list(operands: &[MirOperand]) -> String {
    operands
        .iter()
        .map(render_operand)
        .collect::<Vec<_>>()
        .join(", ")
}

fn render_operand(operand: &MirOperand) -> String {
    match operand {
        MirOperand::Local(local) => format!("%{}", local),
        MirOperand::ConstInt(value) => value.to_string(),
        MirOperand::ConstFloat(value) => value.to_string(),
        MirOperand::ConstBool(value) => value.to_string(),
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::hir::TyKind;
    use crate::mir::{MirBlock, MirFuncSig, MirFunction, MirLocal};

    use super::*;

    #[test]
    fn optimized_module_reports_marker_hits_without_executable_calls() {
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

        let report = optimize_module(
            &mut module,
            OptimizeOptions::new(OptLevel::O1).with_stats_mode(MirStatsMode::Summary),
        )
        .unwrap();

        assert!(module.functions.iter().all(|function| function
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .all(|stmt| !matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if MirRuntimeIntrinsic::from_runtime_name(func)
                        .is_some_and(MirRuntimeIntrinsic::is_diagnostic_marker)
            ))));
        let stats = &report.after_diagnostics.functions[0];
        assert_eq!(stats.runtime_calls, 0);
        assert_eq!(stats.optimization_hits, 1);
        assert_eq!(
            stats
                .optimization_records_by_candidate
                .get("async_ready_rewrite"),
            Some(&1)
        );
        assert_eq!(report.after.optimization_hits, 1);
    }

    #[test]
    fn stats_modes_gate_summary_and_per_pass_diagnostics_accurately() {
        let marker = MirRuntimeIntrinsic::TaskElisionHit;
        let base_module = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
                name: "__talqor_main".to_string(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Int64,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "dead".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 1,
                        name: "ret".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 2,
                        name: "hit".to_string(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign(
                            0,
                            MirRValue::BinaryOp(
                                BinaryOp::Add,
                                MirOperand::ConstInt(2),
                                MirOperand::ConstInt(3),
                                TyKind::Int64,
                            ),
                        ),
                        MirStmt::Assign(
                            2,
                            MirRValue::RuntimeCall {
                                func: marker.runtime_name().to_string(),
                                args: vec![MirOperand::ConstInt(0)],
                                arg_types: marker.arg_types(),
                                ret_ty: marker.ret_ty(),
                            },
                        ),
                        MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(7))),
                    ],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(1))),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
        };

        let expected_before = collect_stats(&base_module);

        // Default None mode skips all stats collection while still running passes.
        let mut none_module = base_module.clone();
        let none_report =
            optimize_module(&mut none_module, OptimizeOptions::new(OptLevel::O2)).unwrap();
        assert_eq!(none_report.before, ModuleStats::default());
        assert_eq!(none_report.after, ModuleStats::default());
        assert_eq!(none_report.before_diagnostics, ModuleDiagnostics::default());
        assert_eq!(none_report.after_diagnostics, ModuleDiagnostics::default());
        assert!(!none_report.passes.is_empty());
        assert!(none_report.passes.iter().any(|pass| pass.changed));
        assert!(none_report
            .passes
            .iter()
            .all(|pass| pass.before == ModuleStats::default()
                && pass.after == ModuleStats::default()));

        // Summary mode collects entry/exit diagnostics (including lowered markers) without per-pass stats.
        let mut summary_module = base_module.clone();
        let summary_report = optimize_module(
            &mut summary_module,
            OptimizeOptions::new(OptLevel::O2).with_stats_mode(MirStatsMode::Summary),
        )
        .unwrap();
        assert_eq!(summary_report.before, expected_before);
        assert!(summary_report.after.statements < summary_report.before.statements);
        assert_eq!(summary_report.after.optimization_hits, 1);
        assert_eq!(summary_report.before_diagnostics.functions.len(), 1);
        assert_eq!(summary_report.after_diagnostics.functions.len(), 1);
        assert!(summary_report
            .passes
            .iter()
            .all(|pass| pass.before == ModuleStats::default()
                && pass.after == ModuleStats::default()));

        // PerPass mode chains stats across passes, merges compile-time diagnostics, and matches after.
        let mut per_pass_module = base_module;
        let per_pass_report = optimize_module(
            &mut per_pass_module,
            OptimizeOptions::new(OptLevel::O2).with_stats_mode(MirStatsMode::PerPass),
        )
        .unwrap();
        assert_eq!(per_pass_report.before, expected_before);
        assert_eq!(per_pass_report.after, summary_report.after);
        assert_eq!(per_pass_report.after.optimization_hits, 1);
        assert_eq!(
            per_pass_report.passes.first().unwrap().before,
            per_pass_report.before
        );
        assert_eq!(
            per_pass_report.passes.last().unwrap().after,
            per_pass_report.after
        );
        for window in per_pass_report.passes.windows(2) {
            assert_eq!(window[1].before, window[0].after);
        }
        for pass in &per_pass_report.passes {
            if !pass.changed {
                assert_eq!(pass.before, pass.after);
            }
        }
    }

    #[test]
    fn backend_fast_path_shape_classifies_typed_list_loads_and_stores_by_check_mode() {
        for callee in [
            "talqor_intrinsic_typed_list_load_i64",
            "talqor_intrinsic_typed_list_load_f64",
            "talqor_intrinsic_typed_list_load_ptr",
            "talqor_intrinsic_typed_list_store_i64",
            "talqor_intrinsic_typed_list_store_f64",
            "talqor_intrinsic_typed_list_store_ptr",
        ] {
            assert_eq!(
                backend_fast_path_shape(
                    callee,
                    &[MirOperand::Local(0), MirOperand::Local(1), MirOperand::ConstInt(0)],
                ),
                Some(BackendFastPathShape::UncheckedLoad)
            );
            assert_eq!(
                backend_fast_path_shape(
                    callee,
                    &[MirOperand::Local(0), MirOperand::Local(1), MirOperand::ConstInt(1)],
                ),
                Some(BackendFastPathShape::GuardedLoad)
            );
        }
    }

    #[test]
    fn diagnostics_classify_string_byte_primitives_and_module_const_calls() {
        let module = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
                name: "byte_and_const_ops".to_string(),
                sig: MirFuncSig {
                    params: vec![TyKind::String],
                    return_ty: TyKind::Int64,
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
                        ty: TyKind::String,
                    },
                    MirLocal {
                        id: 2,
                        name: "ch".to_string(),
                        ty: TyKind::String,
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
                            3,
                            MirRValue::RuntimeCall {
                                func: "talqor_str_byte_len".to_string(),
                                args: vec![MirOperand::Local(0)],
                                arg_types: vec![TyKind::String],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            3,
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
                                func: "talqor_module_const_set".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(0),
                                    MirOperand::ConstInt(crate::runtime::TAG_STRING),
                                    MirOperand::Local(1),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::String],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            3,
                            MirRValue::RuntimeCall {
                                func: "talqor_module_const_get_tag".to_string(),
                                args: vec![MirOperand::ConstInt(0)],
                                arg_types: vec![TyKind::Int64],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            3,
                            MirRValue::RuntimeCall {
                                func: "talqor_module_const_get".to_string(),
                                args: vec![MirOperand::ConstInt(0)],
                                arg_types: vec![TyKind::Int64],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                    ],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(3))),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
        };

        let diag = collect_diagnostics(&module);
        let stats = &diag.functions[0];
        assert_eq!(stats.runtime_calls, 7);
        // Only `talqor_str_byte_slice` and `talqor_str_char_at` count as allocation runtime calls;
        // `talqor_str_byte_len` and `talqor_str_byte_at` are zero-allocation O(1) primitives.
        assert_eq!(stats.allocation_runtime_calls, 2);
        assert_eq!(stats.runtime_calls_by_effect.get("read_only"), Some(&2));
        assert_eq!(stats.runtime_calls_by_effect.get("may_raise"), Some(&3));
        assert_eq!(stats.runtime_calls_by_effect.get("impure"), Some(&2));
        assert_eq!(stats.shape_strings, 3);
        assert_eq!(stats.escape_non_escaping, 2);
        assert_eq!(stats.escape_stored_to_container, 1);
    }

    #[test]
    fn diagnostics_classify_checked_byte_slice_and_any_tag_channel_calls() {
        let module = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
                name: "checked_slice_and_any_tags".to_string(),
                sig: MirFuncSig {
                    params: vec![TyKind::String],
                    return_ty: TyKind::String,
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
                        ty: TyKind::String,
                    },
                    MirLocal {
                        id: 2,
                        name: "tag".to_string(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign(
                            2,
                            MirRValue::RuntimeCall {
                                func: "talqor_take_any_arg_tag".to_string(),
                                args: vec![MirOperand::ConstInt(0)],
                                arg_types: vec![TyKind::Int64],
                                ret_ty: TyKind::Int64,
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
                            2,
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
                            2,
                            MirRValue::RuntimeCall {
                                func: "talqor_set_any_ret_tag".to_string(),
                                args: vec![MirOperand::ConstInt(crate::runtime::TAG_STRING)],
                                arg_types: vec![TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            2,
                            MirRValue::RuntimeCall {
                                func: "talqor_take_any_ret_tag".to_string(),
                                args: vec![],
                                arg_types: vec![],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                    ],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(1))),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
        };

        let diag = collect_diagnostics(&module);
        let stats = &diag.functions[0];
        assert_eq!(stats.runtime_calls, 5);
        assert_eq!(stats.allocation_runtime_calls, 1);
        assert_eq!(stats.runtime_calls_by_effect.get("may_raise"), Some(&1));
        assert_eq!(stats.runtime_calls_by_effect.get("impure"), Some(&4));
        assert_eq!(stats.shape_strings, 2);
        assert_eq!(stats.escape_non_escaping, 1);
        assert_eq!(stats.escape_returned, 1);
    }

    #[test]
    fn sroa_does_not_scalar_replace_objects_targeted_by_weak_downgrade_or_obj_store_weak() {
        let make_dynamic_weak_fn = |name: &str, use_store_weak: bool| MirFunction {
            name: name.to_string(),
            sig: MirFuncSig {
                params: vec![],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "target".to_string(),
                    ty: TyKind::Object,
                },
                MirLocal {
                    id: 1,
                    name: "holder".to_string(),
                    ty: TyKind::Object,
                },
                MirLocal {
                    id: 2,
                    name: "cb".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 3,
                    name: "val".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 4,
                    name: "sink".to_string(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: {
                    let mut stmts = vec![
                        MirStmt::Assign(
                            0,
                            MirRValue::RuntimeCall {
                                func: "talqor_obj_new".to_string(),
                                args: vec![MirOperand::ConstInt(1), MirOperand::ConstInt(1)],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Object,
                            },
                        ),
                        MirStmt::Assign(
                            4,
                            MirRValue::RuntimeCall {
                                func: "talqor_obj_set".to_string(),
                                args: vec![
                                    MirOperand::Local(0),
                                    MirOperand::ConstInt(0),
                                    MirOperand::ConstInt(42),
                                ],
                                arg_types: vec![TyKind::Object, TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            4,
                            MirRValue::RuntimeCall {
                                func: "talqor_obj_set_tag".to_string(),
                                args: vec![
                                    MirOperand::Local(0),
                                    MirOperand::ConstInt(0),
                                    MirOperand::ConstInt(crate::runtime::TAG_INT),
                                ],
                                arg_types: vec![TyKind::Object, TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                    ];
                    if !use_store_weak {
                        stmts.push(MirStmt::Assign(
                            2,
                            MirRValue::RuntimeCall {
                                func: "talqor_weak_downgrade".to_string(),
                                args: vec![MirOperand::Local(0)],
                                arg_types: vec![TyKind::Object],
                                ret_ty: TyKind::Int64,
                            },
                        ));
                        stmts.push(MirStmt::Assign(
                            4,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_release".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(crate::runtime::TAG_WEAK),
                                    MirOperand::Local(2),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                    } else {
                        stmts.push(MirStmt::Assign(
                            1,
                            MirRValue::RuntimeCall {
                                func: "talqor_obj_new".to_string(),
                                args: vec![MirOperand::ConstInt(2), MirOperand::ConstInt(1)],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Object,
                            },
                        ));
                        stmts.push(MirStmt::Assign(
                            4,
                            MirRValue::RuntimeCall {
                                func: "talqor_obj_store_weak".to_string(),
                                args: vec![
                                    MirOperand::Local(1),
                                    MirOperand::ConstInt(24),
                                    MirOperand::Local(0),
                                    MirOperand::ConstInt(0),
                                ],
                                arg_types: vec![
                                    TyKind::Object,
                                    TyKind::Int64,
                                    TyKind::Object,
                                    TyKind::Int64,
                                ],
                                ret_ty: TyKind::Void,
                            },
                        ));
                        stmts.push(MirStmt::Assign(
                            4,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_release".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                    MirOperand::Local(1),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                    }
                    stmts.push(MirStmt::Assign(
                        3,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_get".to_string(),
                            args: vec![MirOperand::Local(0), MirOperand::ConstInt(0)],
                            arg_types: vec![TyKind::Object, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    stmts.push(MirStmt::Assign(
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_gc_collect".to_string(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    stmts.push(MirStmt::Assign(
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_arc_release".to_string(),
                            args: vec![
                                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                MirOperand::Local(0),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    stmts
                },
                terminator: Some(MirTerminator::Return(MirOperand::Local(3))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };

        let fixed_weak_fn = MirFunction {
            name: "fixed_alloc_weak_downgrade".to_string(),
            sig: MirFuncSig {
                params: vec![],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "target".to_string(),
                    ty: TyKind::Class("Node".to_string()),
                },
                MirLocal {
                    id: 1,
                    name: "cb".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 2,
                    name: "val".to_string(),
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
                            args: vec![MirOperand::ConstInt(1), MirOperand::ConstInt(1)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        3,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_mem_store_i64".to_string(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt(24),
                                MirOperand::ConstInt(99),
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
                            func: "talqor_intrinsic_mem_load_i64".to_string(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt(24),
                                MirOperand::ConstInt(0),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                ],
                terminator: Some(MirTerminator::Return(MirOperand::Local(2))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };

        let mut module = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![
                make_dynamic_weak_fn("weak_downgrade_blocks_sroa", false),
                make_dynamic_weak_fn("obj_store_weak_blocks_sroa", true),
                fixed_weak_fn,
            ],
        };

        let diag = collect_diagnostics(&module);
        assert_eq!(diag.functions[0].escape_stored_to_container, 1);
        assert_eq!(diag.functions[1].escape_stored_to_object_field, 1);
        assert_eq!(diag.functions[1].escape_non_escaping, 1);
        assert_eq!(diag.functions[2].escape_stored_to_container, 1);
        assert_eq!(diag.functions[2].shape_short_lived_objects, 1);

        let mut ctx = PassContext::new(OptLevel::O2);
        ScalarReplacementPass::default().run(&mut module, &mut ctx);

        let has_alloc = |fn_idx: usize, alloc_callee: &str| {
            module.functions[fn_idx].blocks[0].stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. })
                        if func == alloc_callee
                            && args.first() == Some(&MirOperand::ConstInt(1))
                )
            })
        };

        assert!(
            has_alloc(0, "talqor_obj_new"),
            "object targeted by talqor_weak_downgrade must NOT be scalar-replaced by SROA"
        );
        assert!(
            has_alloc(1, "talqor_obj_new"),
            "object targeted by talqor_obj_store_weak must NOT be scalar-replaced by SROA"
        );
        assert!(
            has_alloc(2, "talqor_intrinsic_obj_alloc_fixed"),
            "fixed-layout object targeted by talqor_weak_downgrade must NOT be scalar-replaced by SROA"
        );
    }
}
