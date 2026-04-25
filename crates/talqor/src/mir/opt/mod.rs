mod analysis;
mod arc_cleanup;
mod async_spill;
mod cfg;
mod compact_locals;
mod const_prop;
mod dce;
mod effect;
mod inline;
mod liveness;
mod pass;
mod pipeline;
mod scalar_loop;
mod ssa;
mod verify;

pub use analysis::{
    analyze_control_flow, analyze_induction_variables, analyze_loops, analyze_scalar_eligibility,
    compute_dominance_frontiers, ControlFlowInfo, DominatorTree, InductionUpdateOp,
    InductionVariableInfo, LoopInfo, ScalarEligibility,
};
pub use arc_cleanup::ArcCleanupPass;
pub use async_spill::AsyncSpillNarrowingPass;
pub use cfg::CfgSimplifyPass;
pub use compact_locals::CompactLocalsPass;
pub use const_prop::LocalConstCopyPropPass;
pub use dce::DeadAssignElimPass;
pub use effect::{classify_runtime_call, RuntimeEffect};
pub use inline::InlineSmallLeafPass;
pub use liveness::{analyze_function_liveness, LivenessInfo};
pub use pass::{MirDumpConfig, MirPass, OptLevel, OptimizeOptions, PassContext, PassResult};
pub use pipeline::{
    collect_diagnostics, optimize_module, FunctionStats, ModuleDiagnostics, ModuleStats,
    OptimizationReport, PassReport,
};
pub use scalar_loop::ScalarSsaOptimizationPass;
pub use ssa::{
    ScalarSsaBlock, ScalarSsaFunction, ScalarSsaOperand, ScalarSsaRValue, ScalarSsaTerminator,
    ScalarSsaValue, ScalarSsaValueId, ScalarSsaValueKind,
};
pub use verify::{verify_function, verify_module};
