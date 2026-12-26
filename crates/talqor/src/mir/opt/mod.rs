mod acyclic_witness;
mod analysis;
mod analysis_manager;
mod arc_cleanup;
mod async_ready;
mod async_shadow;
mod async_spill;
mod bounds;
pub mod br_live_root_filter;
mod call_graph;
mod call_summary;
mod cfg;
mod compact_locals;
mod const_prop;
mod dce;
mod devirt;
mod effect;
mod escape_v2;
mod fusion;
mod inline;
mod intrinsic;
mod literal_pool;
mod liveness;
mod mid_arc_opt;
mod mid_bce;
mod mid_gvn;
mod mid_inline;
mod mid_licm;
mod mid_opt;
mod mid_sccp;
mod miss;
mod ownership;
mod ownership_ssa;
mod pass;
mod pipeline;
mod runtime_abi;
mod shape;
mod specialize;
mod sroa;
mod string_builder;
pub(crate) mod type_scc;
mod verify;

pub use crate::mir::low::{FunctionCallAbiSummary, ModuleCallAbiMap, SsccCompileStats};
pub use acyclic_witness::{
    analyze_and_attach_witnesses, analyze_and_attach_witnesses_timed,
    analyze_and_attach_witnesses_with_hazards, audit_function_tcb,
    SiteTcbAudit, WitnessAssumptionMask, RULE_BIT_DIFFSCC, RULE_BIT_FRESH, RULE_BIT_LEAF,
    RULE_BIT_UNIQUE,
};

pub use analysis::{
    analyze_control_flow, analyze_induction_variables, analyze_loops, compute_dominance_frontiers,
    ControlFlowInfo, DominatorTree, InductionUpdateOp, InductionVariableInfo, LoopInfo,
};
pub use analysis_manager::{AnalysisKind, AnalysisManager, PreservedAnalyses};
pub use arc_cleanup::ArcCleanupPass;
pub use async_ready::{analyze_async_readiness, AsyncReadiness, AsyncReadinessClass};
pub use async_shadow::AsyncShadowRewritePass;
pub use async_spill::{
    analyze_async_frame_layout, verify_async_frame_layout, AsyncFrameLayout, AsyncFrameSlot,
    AsyncFrameSlotKind, AsyncSpillNarrowingPass, AsyncSuspensionFrame,
};
pub use bounds::BoundsCheckHoistingPass;
pub use br_live_root_filter::{analyze_br_live_root_filtered_releases, BrLiveRootFilterStats};
pub use call_graph::{
    analyze_call_graph, CallGraph, CallsiteInfo, FunctionCallGraphInfo, FunctionEligibility,
    FunctionOptHints,
};
pub use call_summary::{
    analyze_function_summary, analyze_module_summaries, compute_module_call_abis, ArgSet,
    CallSummary, EffectSummary, FieldWriteSummary, ReturnAlias,
};
pub use cfg::CfgSimplifyPass;
pub use compact_locals::CompactLocalsPass;
pub use const_prop::LocalConstCopyPropPass;
pub use dce::DeadAssignElimPass;
pub use devirt::{run_mid_devirt, run_mid_devirt_with_stats, DevirtStats};
pub use effect::{classify_runtime_call, RuntimeEffect};
pub use escape_v2::{
    analyze_escape_v2, EscapeAnalysis, EscapeClass, EscapeCounts, EscapeDiagnostic, EscapeReason,
};
pub use fusion::ListDirectIterationPass;
pub use inline::InlineSmallLeafPass;
pub use intrinsic::{
    is_intrinsic_runtime_call, DiagnosticMarkerLoweringPass, MirRuntimeIntrinsic,
    RuntimeIntrinsicRecognitionPass,
};
pub use literal_pool::LiteralPoolPass;
pub use liveness::{analyze_function_liveness, LivenessInfo};
pub use mid_arc_opt::MidArcOptPass;
pub use mid_bce::{MidBceProof, MidBoundsUpperSource};
pub use mid_opt::{MidModule, MidOptPass};
pub use mid_sccp::{analyze_mid_sccp, MidConst, MidConstLattice};
pub use miss::{
    analyze_optimization_records, OptimizationCandidateKind, OptimizationMissReason,
    OptimizationOutcome, OptimizationRecord,
};
pub use ownership::{analyze_ownership, OwnershipSummary};
pub use ownership_ssa::{OwnershipSsa, OwnershipState, OwnershipValueFact};
pub use pass::{
    CompileTimeDiagnostic, MirDumpConfig, MirPass, MirStatsMode, OptLevel, OptimizeOptions,
    PassContext, PassResult,
};
pub use pipeline::{
    collect_diagnostics, collect_stats, optimize_module, FunctionStats, ModuleDiagnostics,
    ModuleStats, OptimizationReport, PassReport,
};
pub use runtime_abi::{
    display_signature, intrinsic_signature, kind_for_ty, signature_for_types,
    signature_matches_intrinsic, RuntimeAbiSignature, RuntimeArgKind,
};
pub use shape::{
    analyze_shapes, operand_has_shape, operand_shape, RuntimeShape, ShapeAnalysis, ShapeCounts,
    ShapeDiagnostic,
};
pub use specialize::ArgSpecializationPass;
pub use sroa::ScalarReplacementPass;
pub use string_builder::StringBuilderLoweringPass;
pub use type_scc::{compute_type_sccs, sharpen_meta_may_cycle, ReachabilityState, TypeSccGraph};
pub use verify::{verify_function, verify_module};
