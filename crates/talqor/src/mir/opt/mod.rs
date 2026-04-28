mod analysis;
mod arc_cleanup;
mod async_ready;
mod async_spill;
mod bounds;
mod call_graph;
mod cfg;
mod compact_locals;
mod const_prop;
mod dce;
mod effect;
mod escape_v2;
mod fusion;
mod inline;
mod intrinsic;
mod liveness;
mod ownership;
mod pass;
mod pipeline;
mod scalar_loop;
mod shape;
mod specialize;
mod sroa;
mod ssa;
mod string_builder;
mod verify;

pub use analysis::{
    analyze_control_flow, analyze_induction_variables, analyze_loops, analyze_scalar_eligibility,
    compute_dominance_frontiers, ControlFlowInfo, DominatorTree, InductionUpdateOp,
    InductionVariableInfo, LoopInfo, ScalarEligibility,
};
pub use arc_cleanup::ArcCleanupPass;
pub use async_ready::{analyze_async_readiness, AsyncReadiness, AsyncReadinessClass};
pub use async_spill::AsyncSpillNarrowingPass;
pub use bounds::BoundsCheckHoistingPass;
pub use call_graph::{
    analyze_call_graph, CallGraph, CallsiteInfo, FunctionCallGraphInfo, FunctionEligibility,
    FunctionOptHints,
};
pub use cfg::CfgSimplifyPass;
pub use compact_locals::CompactLocalsPass;
pub use const_prop::LocalConstCopyPropPass;
pub use dce::DeadAssignElimPass;
pub use effect::{classify_runtime_call, RuntimeEffect};
pub use escape_v2::{
    analyze_escape_v2, EscapeAnalysis, EscapeClass, EscapeCounts, EscapeDiagnostic, EscapeReason,
};
pub use fusion::ListDirectIterationPass;
pub use inline::InlineSmallLeafPass;
pub use intrinsic::{
    is_intrinsic_runtime_call, MirRuntimeIntrinsic, RuntimeIntrinsicRecognitionPass,
};
pub use liveness::{analyze_function_liveness, LivenessInfo};
pub use ownership::{analyze_ownership, OwnershipSummary};
pub use pass::{MirDumpConfig, MirPass, OptLevel, OptimizeOptions, PassContext, PassResult};
pub use pipeline::{
    collect_diagnostics, optimize_module, FunctionStats, ModuleDiagnostics, ModuleStats,
    OptimizationReport, PassReport,
};
pub use scalar_loop::ScalarSsaOptimizationPass;
pub use shape::{
    analyze_shapes, operand_has_shape, operand_shape, RuntimeShape, ShapeAnalysis, ShapeCounts,
    ShapeDiagnostic,
};
pub use specialize::ArgSpecializationPass;
pub use sroa::ScalarReplacementPass;
pub use ssa::{
    ScalarSsaBlock, ScalarSsaFunction, ScalarSsaOperand, ScalarSsaRValue, ScalarSsaTerminator,
    ScalarSsaValue, ScalarSsaValueId, ScalarSsaValueKind,
};
pub use string_builder::StringBuilderLoweringPass;
pub use verify::{verify_function, verify_module};
