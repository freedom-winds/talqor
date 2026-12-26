use crate::mir::low::low_prepare::SsccElisionMode;
use crate::mir::low::{ModuleCallAbiMap, SsccCompileStats};
use crate::mir::{BlockId, LocalId, MirModule};

use super::analysis_manager::{AnalysisManager, PreservedAnalyses};

/// A diagnostic-only intrinsic that was consumed during MIR optimization.
///
/// These records deliberately live in the pass context rather than the MIR so
/// code generation can never turn optimization telemetry into hot-path work.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompileTimeDiagnostic {
    pub function: String,
    pub marker: String,
    pub block: BlockId,
    pub local: Option<LocalId>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OptLevel {
    O0,
    O1,
    O2,
}

impl OptLevel {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::O0 => "O0",
            Self::O1 => "O1",
            Self::O2 => "O2",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Default)]
pub enum MirStatsMode {
    #[default]
    None,
    Summary,
    PerPass,
}

#[derive(Debug, Clone, Copy, Default)]
pub struct MirDumpConfig {
    pub before_optimization: bool,
    pub after_optimization: bool,
    pub after_each_pass: bool,
}

impl MirDumpConfig {
    pub const fn none() -> Self {
        Self {
            before_optimization: false,
            after_optimization: false,
            after_each_pass: false,
        }
    }

    pub const fn before_and_after() -> Self {
        Self {
            before_optimization: true,
            after_optimization: true,
            after_each_pass: false,
        }
    }

    pub const fn with_pass_dumps() -> Self {
        Self {
            before_optimization: true,
            after_optimization: true,
            after_each_pass: true,
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct OptimizeOptions {
    pub opt_level: OptLevel,
    pub stats_mode: MirStatsMode,
    pub dump: MirDumpConfig,
    pub verify_module: bool,
    pub verify_after_each_pass: bool,
    /// Deprecated no-op retained for CLI/API compatibility after removing legacy `ScalarSsaOptimizationPass`.
    pub enable_scalar_ssa: bool,
    pub enable_inlining: bool,
    pub enable_ip_specialization: bool,
    pub enable_runtime_intrinsics: bool,
    pub enable_sroa: bool,
    pub enable_bounds: bool,
    pub enable_container_fusion: bool,
    pub enable_string_builder: bool,
    pub enable_mid_opt: bool,
    pub enable_ownership_opt: bool,
    pub enable_sscc_elision: bool,
    pub sscc_elision_mode: SsccElisionMode,
    /// Opt-in Experiment B compile-overhead ablation (`--no-low-verifier`, default `false`).
    pub skip_low_verifier: bool,
}

impl OptimizeOptions {
    pub const fn new(opt_level: OptLevel) -> Self {
        Self {
            opt_level,
            stats_mode: MirStatsMode::None,
            dump: MirDumpConfig::none(),
            verify_module: true,
            verify_after_each_pass: true,
            enable_scalar_ssa: true,
            enable_inlining: true,
            enable_ip_specialization: true,
            enable_runtime_intrinsics: true,
            enable_sroa: true,
            enable_bounds: true,
            enable_container_fusion: true,
            enable_string_builder: true,
            enable_mid_opt: true,
            enable_ownership_opt: true,
            enable_sscc_elision: true,
            sscc_elision_mode: SsccElisionMode::Full,
            skip_low_verifier: false,
        }
    }

    pub const fn with_skip_low_verifier(mut self, skip_low_verifier: bool) -> Self {
        self.skip_low_verifier = skip_low_verifier;
        self
    }

    pub const fn with_stats_mode(mut self, stats_mode: MirStatsMode) -> Self {
        self.stats_mode = stats_mode;
        self
    }

    pub const fn with_mid_opt(mut self, enable_mid_opt: bool) -> Self {
        self.enable_mid_opt = enable_mid_opt;
        self
    }

    pub const fn with_ownership_opt(mut self, enable_ownership_opt: bool) -> Self {
        self.enable_ownership_opt = enable_ownership_opt;
        self
    }

    pub const fn with_sscc_elision(mut self, enable_sscc_elision: bool) -> Self {
        self.enable_sscc_elision = enable_sscc_elision;
        self.sscc_elision_mode = if enable_sscc_elision {
            SsccElisionMode::Full
        } else {
            SsccElisionMode::Off
        };
        self
    }

    pub const fn with_sscc_elision_mode(mut self, mode: SsccElisionMode) -> Self {
        self.sscc_elision_mode = mode;
        self.enable_sscc_elision = mode.is_enabled();
        self
    }

    pub const fn effective_sscc_elision_mode(self) -> SsccElisionMode {
        if self.enable_sscc_elision {
            self.sscc_elision_mode
        } else {
            SsccElisionMode::Off
        }
    }
}

impl Default for OptimizeOptions {
    fn default() -> Self {
        Self::new(OptLevel::O1)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PassResult {
    pub changed: bool,
    pub preserved_analyses: PreservedAnalyses,
}

impl PassResult {
    pub const fn changed() -> Self {
        Self {
            changed: true,
            preserved_analyses: PreservedAnalyses::none(),
        }
    }

    pub const fn unchanged() -> Self {
        Self {
            changed: false,
            preserved_analyses: PreservedAnalyses::all(),
        }
    }

    pub const fn changed_with_preserved(preserved_analyses: PreservedAnalyses) -> Self {
        Self {
            changed: true,
            preserved_analyses,
        }
    }
}

impl Default for PassResult {
    fn default() -> Self {
        Self::unchanged()
    }
}

#[derive(Debug)]
pub struct PassContext {
    pub opt_level: OptLevel,
    pub enable_inlining: bool,
    pub enable_ip_specialization: bool,
    pub enable_runtime_intrinsics: bool,
    pub enable_sroa: bool,
    pub enable_bounds: bool,
    pub enable_container_fusion: bool,
    pub enable_string_builder: bool,
    pub enable_mid_opt: bool,
    pub enable_ownership_opt: bool,
    pub enable_sscc_elision: bool,
    pub sscc_elision_mode: SsccElisionMode,
    pub skip_low_verifier: bool,
    analysis_manager: AnalysisManager,
    compile_time_diagnostics: Vec<CompileTimeDiagnostic>,
    call_abis: ModuleCallAbiMap,
    sscc_compile_stats: SsccCompileStats,
}

impl Clone for PassContext {
    fn clone(&self) -> Self {
        Self {
            opt_level: self.opt_level,
            enable_inlining: self.enable_inlining,
            enable_ip_specialization: self.enable_ip_specialization,
            enable_runtime_intrinsics: self.enable_runtime_intrinsics,
            enable_sroa: self.enable_sroa,
            enable_bounds: self.enable_bounds,
            enable_container_fusion: self.enable_container_fusion,
            enable_string_builder: self.enable_string_builder,
            enable_mid_opt: self.enable_mid_opt,
            enable_ownership_opt: self.enable_ownership_opt,
            enable_sscc_elision: self.enable_sscc_elision,
            sscc_elision_mode: self.sscc_elision_mode,
            skip_low_verifier: self.skip_low_verifier,
            analysis_manager: AnalysisManager::new(),
            compile_time_diagnostics: self.compile_time_diagnostics.clone(),
            call_abis: self.call_abis.clone(),
            sscc_compile_stats: self.sscc_compile_stats,
        }
    }
}

impl PassContext {
    pub const fn new(opt_level: OptLevel) -> Self {
        Self {
            opt_level,
            enable_inlining: true,
            enable_ip_specialization: true,
            enable_runtime_intrinsics: true,
            enable_sroa: true,
            enable_bounds: true,
            enable_container_fusion: true,
            enable_string_builder: true,
            enable_mid_opt: true,
            enable_ownership_opt: true,
            enable_sscc_elision: true,
            sscc_elision_mode: SsccElisionMode::Full,
            skip_low_verifier: false,
            analysis_manager: AnalysisManager::new(),
            compile_time_diagnostics: Vec::new(),
            call_abis: ModuleCallAbiMap::new(),
            sscc_compile_stats: SsccCompileStats::ZERO,
        }
    }

    pub const fn with_skip_low_verifier(mut self, skip_low_verifier: bool) -> Self {
        self.skip_low_verifier = skip_low_verifier;
        self
    }

    pub const fn with_inlining(mut self, enable_inlining: bool) -> Self {
        self.enable_inlining = enable_inlining;
        self
    }

    pub const fn with_ip_specialization(mut self, enable_ip_specialization: bool) -> Self {
        self.enable_ip_specialization = enable_ip_specialization;
        self
    }

    pub const fn with_runtime_intrinsics(mut self, enable_runtime_intrinsics: bool) -> Self {
        self.enable_runtime_intrinsics = enable_runtime_intrinsics;
        self
    }

    pub const fn with_sroa(mut self, enable_sroa: bool) -> Self {
        self.enable_sroa = enable_sroa;
        self
    }

    pub const fn with_bounds(mut self, enable_bounds: bool) -> Self {
        self.enable_bounds = enable_bounds;
        self
    }

    pub const fn with_container_fusion(mut self, enable_container_fusion: bool) -> Self {
        self.enable_container_fusion = enable_container_fusion;
        self
    }

    pub const fn with_string_builder(mut self, enable_string_builder: bool) -> Self {
        self.enable_string_builder = enable_string_builder;
        self
    }

    pub const fn with_mid_opt(mut self, enable_mid_opt: bool) -> Self {
        self.enable_mid_opt = enable_mid_opt;
        self
    }

    pub const fn with_ownership_opt(mut self, enable_ownership_opt: bool) -> Self {
        self.enable_ownership_opt = enable_ownership_opt;
        self
    }

    pub const fn with_sscc_elision(mut self, enable_sscc_elision: bool) -> Self {
        self.enable_sscc_elision = enable_sscc_elision;
        self.sscc_elision_mode = if enable_sscc_elision {
            SsccElisionMode::Full
        } else {
            SsccElisionMode::Off
        };
        self
    }

    pub const fn with_sscc_elision_mode(mut self, mode: SsccElisionMode) -> Self {
        self.sscc_elision_mode = mode;
        self.enable_sscc_elision = mode.is_enabled();
        self
    }

    pub const fn effective_sscc_elision_mode(&self) -> SsccElisionMode {
        if self.enable_sscc_elision {
            self.sscc_elision_mode
        } else {
            SsccElisionMode::Off
        }
    }

    pub fn call_abis(&self) -> &ModuleCallAbiMap {
        &self.call_abis
    }

    pub fn set_call_abis(&mut self, call_abis: ModuleCallAbiMap) {
        self.call_abis = call_abis;
    }

    pub const fn sscc_compile_stats(&self) -> SsccCompileStats {
        self.sscc_compile_stats
    }

    pub fn record_sscc_compile_stats(&mut self, stats: SsccCompileStats) {
        self.sscc_compile_stats.merge(stats);
    }

    pub fn record_compile_time_diagnostic(&mut self, diagnostic: CompileTimeDiagnostic) {
        if !self.compile_time_diagnostics.contains(&diagnostic) {
            self.compile_time_diagnostics.push(diagnostic);
        }
    }

    pub fn compile_time_diagnostics(&self) -> &[CompileTimeDiagnostic] {
        &self.compile_time_diagnostics
    }

    pub fn analysis_manager(&self) -> &AnalysisManager {
        &self.analysis_manager
    }

    pub fn analysis_manager_mut(&mut self) -> &mut AnalysisManager {
        &mut self.analysis_manager
    }
}

pub trait MirPass {
    fn name(&self) -> &'static str;
    fn run(&self, module: &mut MirModule, ctx: &mut PassContext) -> PassResult;
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::hir::TyKind;
    use crate::mir::{MirBlock, MirFuncSig, MirFunction, MirModule, MirTerminator};

    use super::*;

    fn module_with_function() -> MirModule {
        MirModule {
            externs: Vec::new(),
            type_layouts: Default::default(),
            functions: vec![MirFunction {
                name: "function".to_string(),
                sig: MirFuncSig {
                    params: Vec::new(),
                    return_ty: TyKind::Void,
                },
                locals: Vec::new(),
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: Vec::new(),
                    terminator: Some(MirTerminator::ReturnVoid),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
        }
    }

    #[test]
    fn pass_result_defaults_match_change_contract() {
        let changed = PassResult::changed();
        assert!(changed.changed);
        assert_eq!(changed.preserved_analyses, PreservedAnalyses::none());

        let unchanged = PassResult::unchanged();
        assert!(!unchanged.changed);
        assert_eq!(unchanged.preserved_analyses, PreservedAnalyses::all());
        assert_eq!(PassResult::default(), unchanged);

        let preserved = PreservedAnalyses::only(super::super::AnalysisKind::ControlFlow);
        assert_eq!(
            PassResult::changed_with_preserved(preserved).preserved_analyses,
            preserved
        );
    }

    #[test]
    fn cloned_context_starts_with_an_empty_analysis_cache() {
        let module = module_with_function();
        let mut context = PassContext::new(OptLevel::O2);
        let cached_cfg = context.analysis_manager_mut().cfg(&module, 0);

        let mut clone = context.clone();
        let cloned_cfg = clone.analysis_manager_mut().cfg(&module, 0);

        assert!(!std::sync::Arc::ptr_eq(&cached_cfg, &cloned_cfg));
    }

    #[test]
    fn optimize_options_default_to_no_stats_and_support_builder() {
        assert_eq!(OptimizeOptions::new(OptLevel::O2).stats_mode, MirStatsMode::None);
        assert_eq!(OptimizeOptions::default().stats_mode, MirStatsMode::None);
        assert_eq!(
            OptimizeOptions::new(OptLevel::O2)
                .with_stats_mode(MirStatsMode::Summary)
                .stats_mode,
            MirStatsMode::Summary
        );
        assert_eq!(
            OptimizeOptions::new(OptLevel::O2)
                .with_stats_mode(MirStatsMode::PerPass)
                .stats_mode,
            MirStatsMode::PerPass
        );
    }
}
