#![recursion_limit = "256"]

pub mod ast;
pub mod codegen;
pub mod common;
pub mod hir;
pub mod lexer;
pub mod mir;
pub mod parser;
pub mod runtime;

use std::path::Path;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

pub use mir::low::low_prepare::{
    snapshot_last_compile_timings, CompileStageTimingsSnapshot, LowPrepareTimings, SsccElisionMode,
};
pub use mir::lean_export::{export_production_coreir_lean, export_production_coreir_lean_for_function};
pub use mir::opt::{
    FunctionStats, MirDumpConfig, MirStatsMode, ModuleDiagnostics, OptLevel, OptimizationReport,
    OptimizeOptions, PassReport,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LlvmOptLevel {
    O2,
    O3,
}

impl LlvmOptLevel {
    pub const fn as_flag(self) -> &'static str {
        match self {
            Self::O2 => "-O2",
            Self::O3 => "-O3",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LlvmCpuTarget {
    Generic,
    Native,
    Named(String),
}

impl LlvmCpuTarget {
    pub fn as_cli_value(&self) -> &str {
        match self {
            Self::Generic => "generic",
            Self::Native => "native",
            Self::Named(name) => name.as_str(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LlvmLtoMode {
    Off,
    Fat,
    Thin,
}

impl LlvmLtoMode {
    pub const fn as_cli_value(self) -> &'static str {
        match self {
            Self::Off => "off",
            Self::Fat => "fat",
            Self::Thin => "thin",
        }
    }

    pub const fn clang_flag(self) -> Option<&'static str> {
        match self {
            Self::Off => None,
            Self::Fat => Some("-flto"),
            Self::Thin => Some("-flto=thin"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LlvmCodegenOptions {
    pub opt_level: LlvmOptLevel,
    pub cpu: LlvmCpuTarget,
    pub fast_math: bool,
    pub lto: LlvmLtoMode,
    pub pgo_generate: Option<String>,
    pub pgo_use: Option<String>,
}

impl Default for LlvmCodegenOptions {
    fn default() -> Self {
        Self {
            opt_level: LlvmOptLevel::O2,
            cpu: LlvmCpuTarget::Generic,
            fast_math: false,
            lto: LlvmLtoMode::Off,
            pgo_generate: None,
            pgo_use: None,
        }
    }
}

impl LlvmCodegenOptions {
    pub fn uses_llvm_only_build_flags(&self) -> bool {
        self.opt_level != LlvmCodegenOptions::default().opt_level
            || self.cpu != LlvmCodegenOptions::default().cpu
            || self.fast_math
            || self.lto != LlvmLtoMode::Off
            || self.pgo_generate.is_some()
            || self.pgo_use.is_some()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MirStatsOutput {
    None,
    Text,
    Json,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum CycleCollectorMode {
    #[default]
    BrFixed,
    BrAdaptive,
    Sscc,
    SsccAllocReg,
}

impl CycleCollectorMode {
    pub const fn as_cli_value(self) -> &'static str {
        match self {
            Self::BrFixed => "br-fixed",
            Self::BrAdaptive => "br-adaptive",
            Self::Sscc => "sscc",
            Self::SsccAllocReg => "sscc-alloc-reg",
        }
    }

    pub fn from_cli_value(value: &str) -> Option<Self> {
        match value {
            "br-fixed" => Some(Self::BrFixed),
            "br-adaptive" => Some(Self::BrAdaptive),
            "sscc" => Some(Self::Sscc),
            "sscc-alloc-reg" | "sscc_alloc_reg" => Some(Self::SsccAllocReg),
            _ => None,
        }
    }

    pub const fn as_abi_i64(self) -> i64 {
        match self {
            Self::BrFixed => runtime::CYCLE_COLLECTOR_BR_FIXED as i64,
            Self::BrAdaptive => runtime::CYCLE_COLLECTOR_BR_ADAPTIVE as i64,
            Self::Sscc => runtime::CYCLE_COLLECTOR_SSCC as i64,
            Self::SsccAllocReg => runtime::CYCLE_COLLECTOR_SSCC_ALLOC_REG as i64,
        }
    }

    /// True for both store-side `Sscc` and allocation-registered `SsccAllocReg`
    /// (shared pure-acyclic non-zero decref, zero purple buffering, and SSCC collector backend).
    pub const fn is_sscc_family(self) -> bool {
        matches!(self, Self::Sscc | Self::SsccAllocReg)
    }

    /// True ONLY for store-side `Sscc` (emits SSCC store-site witness barriers).
    /// Strictly `false` for `SsccAllocReg` (`W = C` has zero store barriers).
    pub const fn emits_sscc_store_barriers(self) -> bool {
        matches!(self, Self::Sscc)
    }

    pub const fn is_alloc_reg(self) -> bool {
        matches!(self, Self::SsccAllocReg)
    }
}

/// Deliberately unsafe hazard ablation modes for Phase Fix-5A Experiment 4
/// (`--sscc-unsafe-hazard=<rc1|no-self-check>`). Always `None` in sound builds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SsccUnsafeHazard {
    /// Hazard A: skip SSCC store-barrier witness registration when runtime `rc(u) == 1`.
    Rc1,
    /// Hazard B: omit Guardrail B (`MayNotAlias(u, v)` / `u != v`) in `FreshDisjoint`/`UniqueOwnedDisjoint`.
    NoSelfCheck,
}

impl SsccUnsafeHazard {
    pub const fn as_cli_value(self) -> &'static str {
        match self {
            Self::Rc1 => "rc1",
            Self::NoSelfCheck => "no-self-check",
        }
    }

    pub fn from_cli_value(value: &str) -> Option<Self> {
        match value {
            "rc1" => Some(Self::Rc1),
            "no-self-check" | "no_self_check" => Some(Self::NoSelfCheck),
            _ => None,
        }
    }

    pub const fn as_abi_i64(self) -> i64 {
        match self {
            Self::Rc1 => runtime::SSCC_UNSAFE_HAZARD_RC1,
            Self::NoSelfCheck => runtime::SSCC_UNSAFE_HAZARD_NO_SELF_CHECK,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum AllocatorMode {
    System,
    #[default]
    Slab,
}

impl AllocatorMode {
    pub const fn as_cli_value(self) -> &'static str {
        match self {
            Self::System => "system",
            Self::Slab => "slab",
        }
    }

    pub fn from_cli_value(value: &str) -> Option<Self> {
        match value {
            "system" => Some(Self::System),
            "slab" => Some(Self::Slab),
            _ => None,
        }
    }

    pub const fn as_abi_i64(self) -> i64 {
        match self {
            Self::System => runtime::ALLOCATOR_SYSTEM as i64,
            Self::Slab => runtime::ALLOCATOR_SLAB as i64,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum GcAdjMode {
    Legacy,
    #[default]
    Csr,
}

impl GcAdjMode {
    pub const fn as_cli_value(self) -> &'static str {
        match self {
            Self::Legacy => "legacy",
            Self::Csr => "csr",
        }
    }

    pub fn from_cli_value(value: &str) -> Option<Self> {
        match value {
            "legacy" => Some(Self::Legacy),
            "csr" => Some(Self::Csr),
            _ => None,
        }
    }

    pub const fn as_abi_i64(self) -> i64 {
        match self {
            Self::Legacy => runtime::GC_ADJ_LEGACY,
            Self::Csr => runtime::GC_ADJ_CSR,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum SsccMajorBudgetMode {
    #[default]
    Coupled,
    Decoupled,
    Fixed,
    AntiInversion,
}

impl SsccMajorBudgetMode {
    pub const fn as_cli_value(self) -> &'static str {
        match self {
            Self::Coupled => "coupled",
            Self::Decoupled => "decoupled",
            Self::Fixed => "fixed",
            Self::AntiInversion => "anti-inversion",
        }
    }

    pub fn from_cli_value(value: &str) -> Option<Self> {
        match value {
            "coupled" => Some(Self::Coupled),
            "decoupled" => Some(Self::Decoupled),
            "fixed" => Some(Self::Fixed),
            "anti-inversion" | "anti_inversion" => Some(Self::AntiInversion),
            _ => None,
        }
    }

    pub const fn as_abi_i64(self) -> i64 {
        match self {
            Self::Coupled => runtime::SSCC_MAJOR_BUDGET_COUPLED,
            Self::Decoupled => runtime::SSCC_MAJOR_BUDGET_DECOUPLED,
            Self::Fixed => runtime::SSCC_MAJOR_BUDGET_FIXED,
            Self::AntiInversion => runtime::SSCC_MAJOR_BUDGET_ANTI_INVERSION,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum SsccCascadeMode {
    #[default]
    DirtySeed,
    FullDrain,
    WideDirtySeed,
    NarrowCasc,
}

impl SsccCascadeMode {
    pub const fn as_cli_value(self) -> &'static str {
        match self {
            Self::DirtySeed => "dirty-seed",
            Self::FullDrain => "full-drain",
            Self::WideDirtySeed => "wide-dirty-seed",
            Self::NarrowCasc => "narrow-casc",
        }
    }

    pub fn from_cli_value(value: &str) -> Option<Self> {
        match value {
            "dirty-seed" | "dirty_seed" => Some(Self::DirtySeed),
            "full-drain" | "full_drain" => Some(Self::FullDrain),
            "wide-dirty-seed" | "wide_dirty_seed" => Some(Self::WideDirtySeed),
            "narrow-casc" | "narrow_casc" => Some(Self::NarrowCasc),
            _ => None,
        }
    }

    pub const fn as_abi_i64(self) -> i64 {
        match self {
            Self::DirtySeed => runtime::SSCC_CASCADE_DIRTY_SEED,
            Self::FullDrain => runtime::SSCC_CASCADE_FULL_DRAIN,
            Self::WideDirtySeed => runtime::SSCC_CASCADE_WIDE_DIRTY_SEED,
            Self::NarrowCasc => runtime::SSCC_CASCADE_NARROW_CASC,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RuntimeConfigOptions {
    pub cycle_collector: CycleCollectorMode,
    pub allocator: AllocatorMode,
    pub compact_list: bool,
    pub inline_list_release: bool,
    pub sscc_compress_scc: bool,
    pub sscc_diag_cycles: bool,
    pub sscc_compress_fvs: bool,
    pub gc_adj_mode: GcAdjMode,
    pub sscc_major_budget: SsccMajorBudgetMode,
    pub sscc_major_fixed_interval: u64,
    pub sscc_minor_backoff: bool,
    pub gc_budget_objects: u64,
    pub gc_budget_bytes: u64,
    pub sscc_total_alloc_backstop_bytes: u64,
    pub sscc_cascade: SsccCascadeMode,
    /// Opt-in Joisha ISMM 2007 §3.4 conservative live-root filter (`--br-live-root-filter`).
    pub br_live_root_filter: bool,
    /// Phase Fix-5A Experiment 4 deliberately unsafe hazard test mode (`--sscc-unsafe-hazard`).
    pub sscc_unsafe_hazard: Option<SsccUnsafeHazard>,
}

impl Default for RuntimeConfigOptions {
    fn default() -> Self {
        Self {
            cycle_collector: CycleCollectorMode::BrFixed,
            allocator: AllocatorMode::Slab,
            compact_list: true,
            inline_list_release: true,
            sscc_compress_scc: false,
            sscc_diag_cycles: false,
            sscc_compress_fvs: false,
            gc_adj_mode: GcAdjMode::Csr,
            sscc_major_budget: SsccMajorBudgetMode::Coupled,
            sscc_major_fixed_interval: 0,
            sscc_minor_backoff: false,
            gc_budget_objects: 0,
            gc_budget_bytes: 0,
            sscc_total_alloc_backstop_bytes: 0,
            sscc_cascade: SsccCascadeMode::DirtySeed,
            br_live_root_filter: false,
            sscc_unsafe_hazard: None,
        }
    }
}

impl RuntimeConfigOptions {
    pub const fn compact_list_abi_i64(self) -> i64 {
        if self.compact_list {
            runtime::COMPACT_LIST_ON as i64
        } else {
            runtime::COMPACT_LIST_OFF as i64
        }
    }

    pub const fn sscc_compress_scc_abi_i64(self) -> i64 {
        if self.sscc_compress_scc {
            1
        } else {
            0
        }
    }

    pub const fn sscc_diag_cycles_abi_i64(self) -> i64 {
        if self.sscc_diag_cycles {
            1
        } else {
            0
        }
    }

    pub const fn sscc_compress_fvs_abi_i64(self) -> i64 {
        if self.sscc_compress_fvs {
            1
        } else {
            0
        }
    }

    pub const fn gc_adj_mode_abi_i64(self) -> i64 {
        self.gc_adj_mode.as_abi_i64()
    }

    pub const fn sscc_major_budget_abi_i64(self) -> i64 {
        self.sscc_major_budget.as_abi_i64()
    }

    pub const fn sscc_major_fixed_interval_abi_i64(self) -> i64 {
        if self.sscc_major_fixed_interval > i64::MAX as u64 {
            i64::MAX
        } else {
            self.sscc_major_fixed_interval as i64
        }
    }

    pub const fn sscc_minor_backoff_abi_i64(self) -> i64 {
        if self.sscc_minor_backoff {
            1
        } else {
            0
        }
    }

    pub const fn gc_budget_objects_abi_i64(self) -> i64 {
        if self.gc_budget_objects > i64::MAX as u64 {
            i64::MAX
        } else {
            self.gc_budget_objects as i64
        }
    }

    pub const fn gc_budget_bytes_abi_i64(self) -> i64 {
        if self.gc_budget_bytes > i64::MAX as u64 {
            i64::MAX
        } else {
            self.gc_budget_bytes as i64
        }
    }

    pub const fn sscc_total_alloc_backstop_bytes_abi_i64(self) -> i64 {
        if self.sscc_total_alloc_backstop_bytes > i64::MAX as u64 {
            i64::MAX
        } else {
            self.sscc_total_alloc_backstop_bytes as i64
        }
    }

    pub const fn sscc_cascade_abi_i64(self) -> i64 {
        self.sscc_cascade.as_abi_i64()
    }

    pub const fn sscc_unsafe_hazard_abi_i64(self) -> i64 {
        match self.sscc_unsafe_hazard {
            Some(h) => h.as_abi_i64(),
            None => runtime::SSCC_UNSAFE_HAZARD_NONE,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CodegenRuntimeConfig {
    pub cycle_collector: CycleCollectorMode,
    /// When `false` (e.g. `--runtime-counters-json` builds), disables inline ARC
    /// retain/release fast paths so `arc_retain_calls`/`arc_release_calls` are exact.
    pub inline_arc_fast_paths: bool,
    /// Layer 1 ablation toggle for inline `TAG_LIST` release fast-path (`+40 flags & 66`).
    pub inline_list_release: bool,
    /// Layer 2 escape-promotion toggle for non-escaping fixed-capacity scalar lists
    /// (gated on `enable_mid_opt && enable_ownership_opt` at `-O1`/`-O2`, independent of
    /// `inline_arc_fast_paths` so `--runtime-counters-json` measures stack-promoted code).
    pub stack_scalar_lists: bool,
    /// Opt-in Milestone 3C SSCC compressed-SCC single-representative retention (`--sscc-compress-scc`).
    pub sscc_compress_scc: bool,
    /// Opt-in Milestone 3C SSCC `.rodata` witness-site diagnostics (`--sscc-diag-cycles`).
    pub sscc_diag_cycles: bool,
    /// Opt-in Phase 7B instrumentation-only per-site execution counter profiler (`--sscc-site-profile`).
    /// Never enabled in wall-time binaries.
    pub sscc_site_profile: bool,
    /// Opt-in Joisha ISMM 2007 §3.4 conservative live-root filter (`--br-live-root-filter`)
    /// for `BrFixed`/`BrAdaptive` baselines.
    pub br_live_root_filter: bool,
    /// Opt-in Phase Fix-5A Experiment 4 hazard shadow probe instrumentation (`--sscc-hazard-shadow`).
    pub sscc_hazard_shadow: bool,
    /// Opt-in Phase Fix-5A Experiment 4 deliberately unsafe hazard mode (`--sscc-unsafe-hazard`).
    pub sscc_unsafe_hazard: Option<SsccUnsafeHazard>,
    /// Opt-in Experiment B compile-overhead ablation (`--no-low-verifier`, default `false`).
    pub skip_low_verifier: bool,
}

impl Default for CodegenRuntimeConfig {
    fn default() -> Self {
        Self {
            cycle_collector: CycleCollectorMode::BrFixed,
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
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RuntimeCountersOutput {
    None,
    Json,
}

#[derive(Debug, Clone)]
pub struct CompilationOptions {
    pub optimize: OptimizeOptions,
    pub print_timings: bool,
    pub mir_stats: MirStatsOutput,
    pub runtime_counters: RuntimeCountersOutput,
    pub runtime: RuntimeConfigOptions,
    pub llvm: LlvmCodegenOptions,
    pub talqor_profile_generate: Option<String>,
    pub talqor_profile_use: Option<String>,
    /// Opt-in Phase 7B per-site TCB counterfactual audit JSON output path (`--sscc-tcb-audit-json=<path>`).
    pub sscc_tcb_audit_json: Option<String>,
    /// Opt-in Phase 7B instrumentation-only per-site dynamic profiler output path (`--sscc-site-profile=<path>`).
    pub sscc_site_profile: Option<String>,
    /// Opt-in Phase Fix-5A Experiment 4 hazard shadow probe instrumentation (`--sscc-hazard-shadow`).
    pub sscc_hazard_shadow: bool,
}

impl CompilationOptions {
    pub fn run_defaults() -> Self {
        Self {
            optimize: OptimizeOptions::new(OptLevel::O1),
            print_timings: false,
            mir_stats: MirStatsOutput::None,
            runtime_counters: RuntimeCountersOutput::None,
            runtime: RuntimeConfigOptions::default(),
            llvm: LlvmCodegenOptions::default(),
            talqor_profile_generate: None,
            talqor_profile_use: None,
            sscc_tcb_audit_json: None,
            sscc_site_profile: None,
            sscc_hazard_shadow: false,
        }
    }

    pub fn build_defaults() -> Self {
        Self {
            optimize: OptimizeOptions::new(OptLevel::O2),
            print_timings: false,
            mir_stats: MirStatsOutput::None,
            runtime_counters: RuntimeCountersOutput::None,
            runtime: RuntimeConfigOptions::default(),
            llvm: LlvmCodegenOptions::default(),
            talqor_profile_generate: None,
            talqor_profile_use: None,
            sscc_tcb_audit_json: None,
            sscc_site_profile: None,
            sscc_hazard_shadow: false,
        }
    }

    pub fn codegen_runtime_config(&self) -> CodegenRuntimeConfig {
        let inline_arc_fast_paths = !matches!(self.runtime_counters, RuntimeCountersOutput::Json);
        let stack_scalar_lists = !matches!(self.optimize.opt_level, OptLevel::O0)
            && self.optimize.enable_mid_opt
            && self.optimize.enable_ownership_opt;
        CodegenRuntimeConfig {
            cycle_collector: self.runtime.cycle_collector,
            inline_arc_fast_paths,
            inline_list_release: self.runtime.inline_list_release && inline_arc_fast_paths,
            stack_scalar_lists,
            sscc_compress_scc: self.runtime.sscc_compress_scc,
            sscc_diag_cycles: self.runtime.sscc_diag_cycles,
            sscc_site_profile: self.sscc_site_profile.is_some(),
            br_live_root_filter: self.runtime.br_live_root_filter,
            sscc_hazard_shadow: self.sscc_hazard_shadow,
            sscc_unsafe_hazard: self.runtime.sscc_unsafe_hazard,
            skip_low_verifier: self.optimize.skip_low_verifier,
        }
    }
}

#[derive(Debug, Clone)]
struct TalqorProfileUseSummary {
    path: String,
    schema_version: String,
    function_count: usize,
}

#[derive(Debug, Clone)]
pub struct CompilationReport {
    pub mir_build_time: Duration,
    pub optimization: OptimizationReport,
    pub low_codegen: Option<mir::low::LowCodegenSummary>,
}

impl CompilationReport {
    pub fn print_timings(&self) {
        eprintln!(
            "timing: MIR build {} | MIR optimize {} ({})",
            format_duration(self.mir_build_time),
            format_duration(self.optimization.total_time),
            self.optimization.opt_level.as_str(),
        );
        for pass in &self.optimization.passes {
            let change_label = if pass.changed { "changed" } else { "unchanged" };
            eprintln!(
                "timing: pass {:<24} {} | {} | blocks {} -> {} | stmts {} -> {} | calls {} -> {} | inline-sites {} -> {} | rtcalls {} -> {} | arc {} -> {} | alloc {} -> {} | task-slots g/s {}:{} -> {}:{}",
                pass.name,
                format_duration(pass.elapsed),
                change_label,
                pass.before.blocks,
                pass.after.blocks,
                pass.before.statements,
                pass.after.statements,
                pass.before.direct_calls,
                pass.after.direct_calls,
                pass.before.inlineable_callsites,
                pass.after.inlineable_callsites,
                pass.before.runtime_calls,
                pass.after.runtime_calls,
                pass.before.arc_runtime_calls,
                pass.after.arc_runtime_calls,
                pass.before.allocation_runtime_calls,
                pass.after.allocation_runtime_calls,
                pass.before.task_slot_gets,
                pass.before.task_slot_sets,
                pass.after.task_slot_gets,
                pass.after.task_slot_sets,
            );
        }
    }

    pub fn print_mir_stats(&self, output: MirStatsOutput) {
        match output {
            MirStatsOutput::None => {}
            MirStatsOutput::Text => {
                eprintln!(
                    "=== MIR stats before optimization ({}) ===",
                    self.optimization.opt_level.as_str()
                );
                eprintln!(
                    "{}",
                    render_module_diagnostics(&self.optimization.before_diagnostics)
                );
                eprintln!(
                    "=== MIR stats after optimization ({}) ===",
                    self.optimization.opt_level.as_str()
                );
                eprintln!(
                    "{}",
                    render_module_diagnostics(&self.optimization.after_diagnostics)
                );
                if let Some(low) = &self.low_codegen {
                    eprintln!(
                        "=== LowMIR backend selection ===\nlowered functions: {}\nfallback functions: {}",
                        low.lowered_functions, low.fallback_functions
                    );
                    for diagnostic in &low.diagnostics {
                        eprintln!("{diagnostic}");
                    }
                }
            }
            MirStatsOutput::Json => {
                eprintln!("MIR_STATS_JSON {}", self.to_mir_stats_json());
            }
        }
    }

    fn to_mir_stats_json(&self) -> String {
        let passes = self
            .optimization
            .passes
            .iter()
            .map(|pass| {
                serde_json::json!({
                    "name": pass.name,
                    "changed": pass.changed,
                    "elapsed_ms": duration_ms(pass.elapsed),
                    "before": module_stats_json(pass.before),
                    "after": module_stats_json(pass.after),
                })
            })
            .collect::<Vec<_>>();

        let sscc = self.optimization.sscc_compile_stats;
        serde_json::json!({
            "opt_level": self.optimization.opt_level.as_str(),
            "mir_build_ms": duration_ms(self.mir_build_time),
            "mir_optimize_ms": duration_ms(self.optimization.total_time),
            "before": module_diagnostics_json(&self.optimization.before_diagnostics),
            "after": module_diagnostics_json(&self.optimization.after_diagnostics),
            "passes": passes,
            "sscc_compile_stats": {
                "emitted": sscc.emitted,
                "eliminated_diffscc": sscc.eliminated_diffscc,
                "eliminated_fresh": sscc.eliminated_fresh,
                "eliminated_unique": sscc.eliminated_unique,
                "eliminated_leaf": sscc.eliminated_leaf,
                "total": sscc.total(),
            },
            "low_codegen": self.low_codegen.as_ref().map(|low| serde_json::json!({
                "lowered_functions": low.lowered_functions,
                "fallback_functions": low.fallback_functions,
                "diagnostics": low.diagnostics,
            })),
        })
        .to_string()
    }

    fn to_talqor_profile_json(
        &self,
        source_path: Option<&Path>,
        profile_use: Option<&TalqorProfileUseSummary>,
    ) -> String {
        let after = &self.optimization.after_diagnostics;
        let functions = after
            .functions
            .iter()
            .map(|func| {
                serde_json::json!({
                    "name": func.name,
                    "statements": func.statements,
                    "runtime_calls": func.runtime_calls,
                    "runtime_intrinsic_calls": func.runtime_intrinsic_calls,
                    "backend_fast_path_len_loads": func.backend_fast_path_len_loads,
                    "backend_fast_path_guarded_loads": func.backend_fast_path_guarded_loads,
                    "backend_fast_path_identities": func.backend_fast_path_identities,
                    "backend_runtime_intrinsic_fallbacks": func.backend_runtime_intrinsic_fallbacks,
                    "allocation_runtime_calls": func.allocation_runtime_calls,
                    "task_runtime_calls": func.task_runtime_calls,
                    "await_sites": func.await_sites,
                    "async_classification": func.async_classification,
                    "async_classification_reason": func.async_classification_reason,
                    "shape_known_lists": func.shape_known_lists,
                    "shape_fixed_vectors": func.shape_fixed_vectors,
                    "shape_strings": func.shape_strings,
                    "shape_string_builder_candidates": func.shape_string_builder_candidates,
                    "shape_short_lived_objects": func.shape_short_lived_objects,
                    "escape_non_escaping": func.escape_non_escaping,
                    "escape_returned": func.escape_returned,
                    "optimization_candidates": func.optimization_candidates,
                    "optimization_hits": func.optimization_hits,
                    "optimization_misses": func.optimization_misses,
                    "optimization_misses_by_reason": func.optimization_misses_by_reason,
                    "runtime_calls_by_callee": func.runtime_calls_by_callee,
                    "runtime_calls_by_effect": func.runtime_calls_by_effect,
                })
            })
            .collect::<Vec<_>>();
        let profile_use = profile_use.map(|summary| {
            serde_json::json!({
                "path": summary.path,
                "schema_version": summary.schema_version,
                "function_count": summary.function_count,
            })
        });

        serde_json::json!({
            "schema_version": "talqor-profile-v1",
            "generated_unix_seconds": SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map(|duration| duration.as_secs())
                .unwrap_or(0),
            "source_path": source_path.map(|path| path.display().to_string()),
            "opt_level": self.optimization.opt_level.as_str(),
            "mir_build_ms": duration_ms(self.mir_build_time),
            "mir_optimize_ms": duration_ms(self.optimization.total_time),
            "profile_use": profile_use,
            "totals": module_stats_json(after.totals),
            "functions": functions,
            "passes": self.optimization.passes.iter().map(|pass| {
                serde_json::json!({
                    "name": pass.name,
                    "changed": pass.changed,
                    "elapsed_ms": duration_ms(pass.elapsed),
                })
            }).collect::<Vec<_>>(),
        })
        .to_string()
    }

    fn write_talqor_profile(
        &self,
        path: &str,
        source_path: Option<&Path>,
        profile_use: Option<&TalqorProfileUseSummary>,
    ) -> Result<(), String> {
        let out = Path::new(path);
        if let Some(parent) = out.parent() {
            if !parent.as_os_str().is_empty() {
                std::fs::create_dir_all(parent).map_err(|error| {
                    format!(
                        "cannot create Talqor profile directory '{}': {}",
                        parent.display(),
                        error
                    )
                })?;
            }
        }
        std::fs::write(out, self.to_talqor_profile_json(source_path, profile_use))
            .map_err(|error| format!("cannot write Talqor profile '{}': {}", out.display(), error))
    }
}

/// Compile and JIT-execute a Talqor source string (no module resolution).
///
/// Pipeline: Source -> Lexer -> Parser -> AST -> HIR -> MIR -> MIR Opt -> Cranelift JIT -> execute
pub fn run_source(source: &str) -> Result<(), String> {
    run_source_with_module_context_and_options(
        source,
        hir::ModuleResolutionContext::new(None),
        CompilationOptions::run_defaults(),
    )
}

pub fn run_source_with_options(source: &str, options: CompilationOptions) -> Result<(), String> {
    run_source_with_module_context_and_options(
        source,
        hir::ModuleResolutionContext::new(None),
        options,
    )
}

/// Compile and JIT-execute a Talqor source string with an explicit module
/// resolution context.
pub fn run_source_with_module_context(
    source: &str,
    module_context: hir::ModuleResolutionContext,
) -> Result<(), String> {
    run_source_with_module_context_and_options(
        source,
        module_context,
        CompilationOptions::run_defaults(),
    )
}

pub fn run_source_with_module_context_and_options(
    source: &str,
    module_context: hir::ModuleResolutionContext,
    options: CompilationOptions,
) -> Result<(), String> {
    run_source_with_path_and_context(source, None, module_context, options)
}

/// Compile and JIT-execute a Talqor source file with module resolution support.
pub fn run_file(path: &Path) -> Result<(), String> {
    run_file_with_module_context_and_options(
        path,
        hir::ModuleResolutionContext::new(path.parent()),
        CompilationOptions::run_defaults(),
    )
}

pub fn run_file_with_options(path: &Path, options: CompilationOptions) -> Result<(), String> {
    run_file_with_module_context_and_options(
        path,
        hir::ModuleResolutionContext::new(path.parent()),
        options,
    )
}

/// Compile and JIT-execute a Talqor source file with an explicit module
/// resolution context.
pub fn run_file_with_module_context(
    path: &Path,
    module_context: hir::ModuleResolutionContext,
) -> Result<(), String> {
    run_file_with_module_context_and_options(
        path,
        module_context,
        CompilationOptions::run_defaults(),
    )
}

pub fn run_file_with_module_context_and_options(
    path: &Path,
    module_context: hir::ModuleResolutionContext,
    options: CompilationOptions,
) -> Result<(), String> {
    let source = std::fs::read_to_string(path)
        .map_err(|e| format!("cannot read '{}': {}", path.display(), e))?;
    run_source_with_path_and_context(&source, Some(path), module_context, options)
}

struct RuntimeConfigResetGuard;

impl Drop for RuntimeConfigResetGuard {
    fn drop(&mut self) {
        // Disable and reset any opt-in Shadow Graph Oracle sink before cleanup GC so
        // host teardown doesn't emit spurious snapshots or leak registry state across JIT runs.
        runtime::oracle_reset_and_disable();
        // Reclaim any cycles buffered under the active collector mode (e.g. SSCC `S_NEW`/`S_OLD`)
        // before resetting global collector configuration and unregistering witness sites.
        let _ = runtime::talqor_gc_collect_exit_cleanup();
        let defaults = RuntimeConfigOptions::default();
        runtime::talqor_rt_configure(
            defaults.cycle_collector.as_abi_i64(),
            defaults.allocator.as_abi_i64(),
            defaults.compact_list_abi_i64(),
        );
        runtime::talqor_rt_configure_sscc(
            defaults.sscc_compress_scc_abi_i64(),
            defaults.sscc_diag_cycles_abi_i64(),
        );
        runtime::talqor_rt_configure_sscc_ext(
            defaults.sscc_compress_fvs_abi_i64(),
            defaults.gc_adj_mode_abi_i64(),
        );
        runtime::talqor_rt_configure_sscc_schedule(
            defaults.sscc_major_budget_abi_i64(),
            defaults.sscc_major_fixed_interval_abi_i64(),
            defaults.sscc_minor_backoff_abi_i64(),
        );
        runtime::talqor_rt_configure_gc_budget(
            defaults.gc_budget_objects_abi_i64(),
            defaults.gc_budget_bytes_abi_i64(),
            defaults.sscc_cascade_abi_i64(),
        );
        runtime::talqor_rt_configure_sscc_total_alloc_backstop(
            defaults.sscc_total_alloc_backstop_bytes_abi_i64(),
        );
        runtime::talqor_rt_configure_sscc_hazard(defaults.sscc_unsafe_hazard_abi_i64());
        runtime::talqor_sscc_register_witness_sites(0, 0);
        runtime::talqor_sscc_register_site_profile(0, 0);
        runtime::talqor_sscc_register_hazard_sites(0, 0);
        runtime::rt_reset_fix5a_diagnostics();
    }
}

/// Internal: compile and JIT-execute with optional file path for module resolution.
fn run_source_with_path_and_context(
    source: &str,
    file_path: Option<&Path>,
    module_context: hir::ModuleResolutionContext,
    options: CompilationOptions,
) -> Result<(), String> {
    let print_timings = options.print_timings;
    let mir_stats = options.mir_stats;
    let runtime_counters = options.runtime_counters;
    let runtime_cfg = options.runtime;
    let codegen_cfg = options.codegen_runtime_config();
    let sscc_elision_mode = options.optimize.effective_sscc_elision_mode();
    let sscc_site_profile_path = options.sscc_site_profile.clone();
    let (mir_module, report) = lower_source_to_mir(source, file_path, module_context, options)?;
    if print_timings {
        report.print_timings();
    }
    report.print_mir_stats(mir_stats);

    let codegen_metadata = codegen::CodegenModuleMetadata {
        call_abis: Some(&report.optimization.call_abis),
        sscc_compile_stats: report.optimization.sscc_compile_stats,
        enable_sscc_elision: sscc_elision_mode.is_enabled(),
        sscc_elision_mode,
    };
    let mut jit = codegen::JitCompiler::new_with_config(codegen_cfg)?;
    let _rt_guard = RuntimeConfigResetGuard;
    runtime::talqor_rt_configure(
        runtime_cfg.cycle_collector.as_abi_i64(),
        runtime_cfg.allocator.as_abi_i64(),
        runtime_cfg.compact_list_abi_i64(),
    );
    runtime::talqor_rt_configure_sscc(
        runtime_cfg.sscc_compress_scc_abi_i64(),
        runtime_cfg.sscc_diag_cycles_abi_i64(),
    );
    runtime::talqor_rt_configure_sscc_ext(
        runtime_cfg.sscc_compress_fvs_abi_i64(),
        runtime_cfg.gc_adj_mode_abi_i64(),
    );
    runtime::talqor_rt_configure_sscc_schedule(
        runtime_cfg.sscc_major_budget_abi_i64(),
        runtime_cfg.sscc_major_fixed_interval_abi_i64(),
        runtime_cfg.sscc_minor_backoff_abi_i64(),
    );
    runtime::talqor_rt_configure_gc_budget(
        runtime_cfg.gc_budget_objects_abi_i64(),
        runtime_cfg.gc_budget_bytes_abi_i64(),
        runtime_cfg.sscc_cascade_abi_i64(),
    );
    runtime::talqor_rt_configure_sscc_total_alloc_backstop(
        runtime_cfg.sscc_total_alloc_backstop_bytes_abi_i64(),
    );
    runtime::talqor_rt_configure_sscc_hazard(runtime_cfg.sscc_unsafe_hazard_abi_i64());
    runtime::sscc_ext_apply_env_overrides();
    runtime::oracle_configure_log_from_env();
    let collect_runtime_counters = matches!(runtime_counters, RuntimeCountersOutput::Json);
    #[cfg(not(any(feature = "runtime-counters", test)))]
    if collect_runtime_counters {
        return Err(
            "runtime counters are compiled out in this build; rebuild with --features runtime-counters to use --runtime-counters-json\n"
                .to_string(),
        );
    }
    if collect_runtime_counters {
        runtime::runtime_counters_reset();
        runtime::runtime_counters_set_enabled(true);
    }
    let run_result = jit.compile_and_run_with_metadata(&mir_module, codegen_metadata);
    if let Some(ref prof_path) = sscc_site_profile_path {
        runtime::talqor_sscc_site_profile_dump(
            prof_path.as_ptr() as i64,
            prof_path.len() as i64,
        );
    }
    if run_result.is_ok() {
        runtime::talqor_rt_finalize();
    }
    if collect_runtime_counters {
        runtime::runtime_counters_set_enabled(false);
        eprintln!("RUNTIME_COUNTERS_JSON {}", runtime::runtime_counters_json());
    }
    run_result?;

    Ok(())
}

/// Compile a Talqor source file to a native object file (AOT).
/// Returns the path to the generated object file.
pub fn compile_to_object(
    source: &str,
    file_path: Option<&Path>,
    output: &Path,
) -> Result<(), String> {
    compile_to_object_with_module_context_and_options(
        source,
        file_path,
        hir::ModuleResolutionContext::new(file_path.and_then(|p| p.parent())),
        CompilationOptions::build_defaults(),
        output,
    )
}

pub fn compile_to_object_with_options(
    source: &str,
    file_path: Option<&Path>,
    options: CompilationOptions,
    output: &Path,
) -> Result<(), String> {
    compile_to_object_with_module_context_and_options(
        source,
        file_path,
        hir::ModuleResolutionContext::new(file_path.and_then(|p| p.parent())),
        options,
        output,
    )
}

/// Compile a Talqor source file to a native object file (AOT) with an explicit
/// module resolution context.
pub fn compile_to_object_with_module_context(
    source: &str,
    file_path: Option<&Path>,
    module_context: hir::ModuleResolutionContext,
    output: &Path,
) -> Result<(), String> {
    compile_to_object_with_module_context_and_options(
        source,
        file_path,
        module_context,
        CompilationOptions::build_defaults(),
        output,
    )
}

pub fn compile_to_object_with_module_context_and_options(
    source: &str,
    file_path: Option<&Path>,
    module_context: hir::ModuleResolutionContext,
    options: CompilationOptions,
    output: &Path,
) -> Result<(), String> {
    let print_timings = options.print_timings;
    let mir_stats = options.mir_stats;
    let codegen_cfg = options.codegen_runtime_config();
    let sscc_elision_mode = options.optimize.effective_sscc_elision_mode();
    let (mir_module, report) = lower_source_to_mir(source, file_path, module_context, options)?;
    if print_timings {
        report.print_timings();
    }
    report.print_mir_stats(mir_stats);

    let codegen_metadata = codegen::CodegenModuleMetadata {
        call_abis: Some(&report.optimization.call_abis),
        sscc_compile_stats: report.optimization.sscc_compile_stats,
        enable_sscc_elision: sscc_elision_mode.is_enabled(),
        sscc_elision_mode,
    };
    let aot = codegen::AotCompiler::new_with_config(codegen_cfg)?;
    aot.compile_to_object_with_metadata(&mir_module, output, codegen_metadata)?;

    Ok(())
}

/// Compile a Talqor source file to a native object file via the LLVM backend
/// (ADR 0002). Gated behind the `llvm` cargo feature. Callable only when
/// `talqor` is built with `--features llvm`.
#[cfg(feature = "llvm")]
pub fn compile_to_object_llvm(
    source: &str,
    file_path: Option<&Path>,
    output: &Path,
) -> Result<(), String> {
    compile_to_object_llvm_with_module_context_and_options(
        source,
        file_path,
        hir::ModuleResolutionContext::new(file_path.and_then(|p| p.parent())),
        CompilationOptions::build_defaults(),
        output,
    )
}

#[cfg(feature = "llvm")]
pub fn compile_to_object_llvm_with_options(
    source: &str,
    file_path: Option<&Path>,
    options: CompilationOptions,
    output: &Path,
) -> Result<(), String> {
    compile_to_object_llvm_with_module_context_and_options(
        source,
        file_path,
        hir::ModuleResolutionContext::new(file_path.and_then(|p| p.parent())),
        options,
        output,
    )
}

/// Compile a Talqor source file to a native object file via the LLVM backend
/// with an explicit module resolution context.
#[cfg(feature = "llvm")]
pub fn compile_to_object_llvm_with_module_context(
    source: &str,
    file_path: Option<&Path>,
    module_context: hir::ModuleResolutionContext,
    output: &Path,
) -> Result<(), String> {
    compile_to_object_llvm_with_module_context_and_options(
        source,
        file_path,
        module_context,
        CompilationOptions::build_defaults(),
        output,
    )
}

#[cfg(feature = "llvm")]
pub fn compile_to_object_llvm_with_module_context_and_options(
    source: &str,
    file_path: Option<&Path>,
    module_context: hir::ModuleResolutionContext,
    options: CompilationOptions,
    output: &Path,
) -> Result<(), String> {
    let print_timings = options.print_timings;
    let mir_stats = options.mir_stats;
    let llvm_options = options.llvm.clone();
    let codegen_cfg = options.codegen_runtime_config();
    let sscc_elision_mode = options.optimize.effective_sscc_elision_mode();
    let (mir_module, report) = lower_source_to_mir(source, file_path, module_context, options)?;
    if print_timings {
        report.print_timings();
    }
    report.print_mir_stats(mir_stats);

    let codegen_metadata = codegen::CodegenModuleMetadata {
        call_abis: Some(&report.optimization.call_abis),
        sscc_compile_stats: report.optimization.sscc_compile_stats,
        enable_sscc_elision: sscc_elision_mode.is_enabled(),
        sscc_elision_mode,
    };
    codegen::LlvmCompiler::compile_to_object_with_metadata(
        &mir_module,
        output,
        &llvm_options,
        codegen_cfg,
        codegen_metadata,
    )
}

fn lower_source_to_mir(
    source: &str,
    file_path: Option<&Path>,
    module_context: hir::ModuleResolutionContext,
    options: CompilationOptions,
) -> Result<(mir::MirModule, CompilationReport), String> {
    let file_name = file_path
        .map(|p| p.display().to_string())
        .unwrap_or_else(|| "<input>".to_string());

    mir::low::reset_last_compile_timings();
    let parse_hir_start = Instant::now();
    let (program, parse_diag) = parser::parse(source);
    if parse_diag.has_errors() {
        return Err(parse_diag.format(source, &file_name));
    }

    let hir_module = hir::HirLowering::new_with_module_resolution_context(module_context)
        .lower(&program)
        .map_err(|diag| diag.format(source, &file_name))?;
    let parse_hir_time = parse_hir_start.elapsed();

    let mir_build_start = Instant::now();
    let mut mir_module = mir::MirBuilder::lower_module(&hir_module);
    let mir_build_time = mir_build_start.elapsed();

    let profile_use = load_talqor_profile_use(options.talqor_profile_use.as_deref())?;
    let required_stats_mode =
        if options.print_timings || matches!(options.mir_stats, MirStatsOutput::Json) {
            MirStatsMode::PerPass
        } else if !matches!(options.mir_stats, MirStatsOutput::None)
            || options.talqor_profile_generate.is_some()
        {
            MirStatsMode::Summary
        } else {
            MirStatsMode::None
        };
    let mut optimize_options = options.optimize;
    if required_stats_mode > optimize_options.stats_mode {
        optimize_options.stats_mode = required_stats_mode;
    }
    let optimization = mir::opt::optimize_module(&mut mir_module, optimize_options)?;
    mir::low::record_frontend_timings(
        parse_hir_time.as_micros().min(u64::MAX as u128) as u64,
        mir_build_time.as_micros().min(u64::MAX as u128) as u64,
        optimization.total_time.as_micros().min(u64::MAX as u128) as u64,
    );
    let low_codegen = if options.mir_stats == MirStatsOutput::None {
        None
    } else {
        Some(mir::low::summarize_module_for_codegen(&mir_module))
    };
    let report = CompilationReport {
        mir_build_time,
        optimization,
        low_codegen,
    };
    if let Some(path) = options.talqor_profile_generate.as_deref() {
        report.write_talqor_profile(path, file_path, profile_use.as_ref())?;
    }
    if let Some(audit_path) = options.sscc_tcb_audit_json.as_deref() {
        let call_abis_opt = (!report.optimization.call_abis.is_empty())
            .then_some(&report.optimization.call_abis);
        let audit_val = mir::low::low_prepare::run_sscc_tcb_audit(
            &mir_module,
            call_abis_opt,
            options.optimize.effective_sscc_elision_mode(),
        )?;
        let out_path = Path::new(audit_path);
        if let Some(parent) = out_path.parent() {
            if !parent.as_os_str().is_empty() {
                std::fs::create_dir_all(parent).map_err(|err| {
                    format!(
                        "cannot create parent directory for --sscc-tcb-audit-json '{}': {}",
                        out_path.display(),
                        err
                    )
                })?;
            }
        }
        let mut serialized = serde_json::to_string_pretty(&audit_val)
            .map_err(|err| format!("serialize --sscc-tcb-audit-json: {err}"))?;
        serialized.push('\n');
        std::fs::write(out_path, serialized.as_bytes()).map_err(|err| {
            format!(
                "cannot write --sscc-tcb-audit-json '{}': {}",
                out_path.display(),
                err
            )
        })?;
    }

    Ok((mir_module, report))
}

fn load_talqor_profile_use(path: Option<&str>) -> Result<Option<TalqorProfileUseSummary>, String> {
    let Some(path) = path else {
        return Ok(None);
    };
    let profile_path = Path::new(path);
    let text = std::fs::read_to_string(profile_path).map_err(|error| {
        format!(
            "cannot read Talqor profile '{}': {}",
            profile_path.display(),
            error
        )
    })?;
    let value = serde_json::from_str::<serde_json::Value>(&text).map_err(|error| {
        format!(
            "cannot parse Talqor profile '{}': {}",
            profile_path.display(),
            error
        )
    })?;
    let schema_version = value
        .get("schema_version")
        .and_then(|value| value.as_str())
        .unwrap_or("")
        .to_string();
    if schema_version != "talqor-profile-v1" {
        return Err(format!(
            "unsupported Talqor profile schema '{}' in '{}'",
            schema_version,
            profile_path.display()
        ));
    }
    let function_count = value
        .get("functions")
        .and_then(|value| value.as_array())
        .map_or(0, |functions| functions.len());
    Ok(Some(TalqorProfileUseSummary {
        path: profile_path.display().to_string(),
        schema_version,
        function_count,
    }))
}

fn format_duration(duration: Duration) -> String {
    format!("{:.3} ms", duration.as_secs_f64() * 1000.0)
}

fn duration_ms(duration: Duration) -> f64 {
    duration.as_secs_f64() * 1000.0
}

fn render_module_diagnostics(diag: &ModuleDiagnostics) -> String {
    let totals = diag.totals;
    let mut out = String::new();
    out.push_str(&format!(
        "module: functions {} | locals {} | blocks {} | stmts {} | calls {} | inline-sites {} | closure-calls {} | loops {} | back-edges {} | rtcalls {} | intrinsics {} | backend-fast len/get/id/fallback {}/{}/{}/{} | arc-rtcalls {} | alloc-rtcalls {} | task-rtcalls {} | task-slot-get/set {}/{} | async-resume-blocks {} | await-sites {} | state-tests {} | async classes ready-pure/ready-side/single/multi/branchy/maybe/timer {}/{}/{}/{}/{}/{}/{} | ownership non/consumed/borrowed/escape {}/{}/{}/{} | handoffs {} | iter-rtcalls {} | range-rtcalls {} | induction-candidates {} | shapes list/vector/string/builder/object/task/unknown {}/{}/{}/{}/{}/{}/{} invalidations {} | escape non/ret/container/field/closure/task/runtime/unknown {}/{}/{}/{}/{}/{}/{}/{}\n",
        totals.functions,
        totals.locals,
        totals.blocks,
        totals.statements,
        totals.direct_calls,
        totals.inlineable_callsites,
        totals.closure_calls,
        totals.loop_headers,
        totals.back_edges,
        totals.runtime_calls,
        totals.runtime_intrinsic_calls,
        totals.backend_fast_path_len_loads,
        totals.backend_fast_path_guarded_loads,
        totals.backend_fast_path_identities,
        totals.backend_runtime_intrinsic_fallbacks,
        totals.arc_runtime_calls,
        totals.allocation_runtime_calls,
        totals.task_runtime_calls,
        totals.task_slot_gets,
        totals.task_slot_sets,
        totals.async_resume_blocks,
        totals.await_sites,
        totals.state_tests,
        totals.async_ready_immediate_pure,
        totals.async_ready_immediate_side_effectful,
        totals.async_single_await_linear,
        totals.async_multi_await_linear,
        totals.async_branchy_await,
        totals.async_maybe_pending,
        totals.async_timer_or_host_dependent,
        totals.ownership_non_escaping,
        totals.ownership_consumed,
        totals.ownership_borrowed,
        totals.ownership_maybe_escaping,
        totals.ownership_handoff_candidates,
        totals.iterator_runtime_calls,
        totals.range_runtime_calls,
        totals.induction_var_candidates,
        totals.shape_known_lists,
        totals.shape_fixed_vectors,
        totals.shape_strings,
        totals.shape_string_builder_candidates,
        totals.shape_short_lived_objects,
        totals.shape_tasks,
        totals.shape_unknown,
        totals.shape_invalidations,
        totals.escape_non_escaping,
        totals.escape_returned,
        totals.escape_stored_to_container,
        totals.escape_stored_to_object_field,
        totals.escape_captured_closure,
        totals.escape_task_spilled,
        totals.escape_runtime_callback_args,
        totals.escape_unknown_call_args,
    ));

    for func in &diag.functions {
        let survivors = range_iterator_survivors(func);
        let survivor_label = if survivors.is_empty() {
            "none".to_string()
        } else {
            survivors.join(", ")
        };
        out.push_str(&format!(
            "  fn {}: locals {} | blocks {} | stmts {} | calls {} | inline-sites {} | call-density/1k {} | helper {} | eligible {}{} | loops {} | back-edges {} | rtcalls {} | intrinsics {} | backend-fast {}/{}/{}/{} | arc {} | alloc {} | task {} | task-slot-get/set {}/{} | async-blocks {} | await-sites {} | state-tests {} | async {} ({}) | ownership {}/{}/{}/{} | handoffs {} | iter {} | range {} | induction {} | shapes {}/{}/{}/{}/{}/{}/{} invalid {} | escape {}/{}/{}/{}/{}/{}/{}/{} | survivors {}\n",
            func.name,
            func.locals,
            func.blocks,
            func.statements,
            func.direct_calls,
            func.inlineable_callsites,
            func.call_density_per_1000_stmts,
            func.helper_shape,
            func.call_eligible,
            func.call_excluded_reason
                .as_ref()
                .map(|reason| format!(" ({})", reason))
                .unwrap_or_default(),
            func.loop_headers,
            func.back_edges,
            func.runtime_calls,
            func.runtime_intrinsic_calls,
            func.backend_fast_path_len_loads,
            func.backend_fast_path_guarded_loads,
            func.backend_fast_path_identities,
            func.backend_runtime_intrinsic_fallbacks,
            func.arc_runtime_calls,
            func.allocation_runtime_calls,
            func.task_runtime_calls,
            func.task_slot_gets,
            func.task_slot_sets,
            func.async_resume_blocks,
            func.await_sites,
            func.state_tests,
            func.async_classification,
            func.async_classification_reason,
            func.ownership_non_escaping,
            func.ownership_consumed,
            func.ownership_borrowed,
            func.ownership_maybe_escaping,
            func.ownership_handoff_candidates,
            func.iterator_runtime_calls,
            func.range_runtime_calls,
            func.induction_var_candidates,
            func.shape_known_lists,
            func.shape_fixed_vectors,
            func.shape_strings,
            func.shape_string_builder_candidates,
            func.shape_short_lived_objects,
            func.shape_tasks,
            func.shape_unknown,
            func.shape_invalidations,
            func.escape_non_escaping,
            func.escape_returned,
            func.escape_stored_to_container,
            func.escape_stored_to_object_field,
            func.escape_captured_closure,
            func.escape_task_spilled,
            func.escape_runtime_callback_args,
            func.escape_unknown_call_args,
            survivor_label,
        ));
    }

    out
}

fn range_iterator_survivors(func: &FunctionStats) -> Vec<String> {
    func.runtime_calls_by_callee
        .iter()
        .filter_map(|(name, count)| {
            if name == "talqor_range" || name.starts_with("talqor_iter_") {
                Some(format!("{}={}", name, count))
            } else {
                None
            }
        })
        .collect()
}

fn module_diagnostics_json(diag: &ModuleDiagnostics) -> serde_json::Value {
    serde_json::json!({
        "totals": module_stats_json(diag.totals),
        "functions": diag.functions.iter().map(function_stats_json).collect::<Vec<_>>(),
    })
}

fn module_stats_json(stats: mir::opt::ModuleStats) -> serde_json::Value {
    serde_json::json!({
        "functions": stats.functions,
        "locals": stats.locals,
        "blocks": stats.blocks,
        "statements": stats.statements,
        "direct_calls": stats.direct_calls,
        "inlineable_callsites": stats.inlineable_callsites,
        "closure_calls": stats.closure_calls,
        "loop_headers": stats.loop_headers,
        "back_edges": stats.back_edges,
        "runtime_calls": stats.runtime_calls,
        "runtime_intrinsic_calls": stats.runtime_intrinsic_calls,
        "backend_fast_path_len_loads": stats.backend_fast_path_len_loads,
        "backend_fast_path_guarded_loads": stats.backend_fast_path_guarded_loads,
        "backend_fast_path_identities": stats.backend_fast_path_identities,
        "backend_runtime_intrinsic_fallbacks": stats.backend_runtime_intrinsic_fallbacks,
        "arc_runtime_calls": stats.arc_runtime_calls,
        "allocation_runtime_calls": stats.allocation_runtime_calls,
        "task_runtime_calls": stats.task_runtime_calls,
        "task_slot_gets": stats.task_slot_gets,
        "task_slot_sets": stats.task_slot_sets,
        "async_resume_blocks": stats.async_resume_blocks,
        "await_sites": stats.await_sites,
        "state_tests": stats.state_tests,
        "async_ready_immediate_pure": stats.async_ready_immediate_pure,
        "async_ready_immediate_side_effectful": stats.async_ready_immediate_side_effectful,
        "async_single_await_linear": stats.async_single_await_linear,
        "async_multi_await_linear": stats.async_multi_await_linear,
        "async_branchy_await": stats.async_branchy_await,
        "async_maybe_pending": stats.async_maybe_pending,
        "async_timer_or_host_dependent": stats.async_timer_or_host_dependent,
        "ownership_non_escaping": stats.ownership_non_escaping,
        "ownership_consumed": stats.ownership_consumed,
        "ownership_borrowed": stats.ownership_borrowed,
        "ownership_maybe_escaping": stats.ownership_maybe_escaping,
        "ownership_handoff_candidates": stats.ownership_handoff_candidates,
        "iterator_runtime_calls": stats.iterator_runtime_calls,
        "range_runtime_calls": stats.range_runtime_calls,
        "induction_var_candidates": stats.induction_var_candidates,
        "shape_known_lists": stats.shape_known_lists,
        "shape_fixed_vectors": stats.shape_fixed_vectors,
        "shape_strings": stats.shape_strings,
        "shape_string_builder_candidates": stats.shape_string_builder_candidates,
        "shape_short_lived_objects": stats.shape_short_lived_objects,
        "shape_tasks": stats.shape_tasks,
        "shape_unknown": stats.shape_unknown,
        "shape_invalidations": stats.shape_invalidations,
        "escape_non_escaping": stats.escape_non_escaping,
        "escape_returned": stats.escape_returned,
        "escape_stored_to_container": stats.escape_stored_to_container,
        "escape_stored_to_object_field": stats.escape_stored_to_object_field,
        "escape_captured_closure": stats.escape_captured_closure,
        "escape_task_spilled": stats.escape_task_spilled,
        "escape_runtime_callback_args": stats.escape_runtime_callback_args,
        "escape_unknown_call_args": stats.escape_unknown_call_args,
        "optimization_candidates": stats.optimization_candidates,
        "optimization_hits": stats.optimization_hits,
        "optimization_misses": stats.optimization_misses,
        "raw_slice_loads": stats.backend_fast_path_guarded_loads,
        "typed_buffer_loads": stats.backend_fast_path_guarded_loads,
        "fused_unchecked_loads": stats.backend_fast_path_guarded_loads,
        "runtime_element_load_fallbacks": stats.backend_runtime_intrinsic_fallbacks,
        "sync_shadow_inlined_calls": stats.direct_calls.saturating_sub(stats.task_runtime_calls),
        "ready_chain_direct_exprs": stats.async_ready_immediate_pure + stats.async_single_await_linear + stats.async_multi_await_linear,
        "pending_runtime_preserved": stats.async_maybe_pending + stats.async_timer_or_host_dependent,
    })
}

fn function_stats_json(stats: &FunctionStats) -> serde_json::Value {
    serde_json::json!({
        "name": stats.name,
        "locals": stats.locals,
        "blocks": stats.blocks,
        "statements": stats.statements,
        "direct_calls": stats.direct_calls,
        "inlineable_callsites": stats.inlineable_callsites,
        "closure_calls": stats.closure_calls,
        "call_density_per_1000_stmts": stats.call_density_per_1000_stmts,
        "helper_shape": stats.helper_shape,
        "call_eligible": stats.call_eligible,
        "call_excluded_reason": stats.call_excluded_reason,
        "loop_headers": stats.loop_headers,
        "back_edges": stats.back_edges,
        "runtime_calls": stats.runtime_calls,
        "runtime_intrinsic_calls": stats.runtime_intrinsic_calls,
        "backend_fast_path_len_loads": stats.backend_fast_path_len_loads,
        "backend_fast_path_guarded_loads": stats.backend_fast_path_guarded_loads,
        "backend_fast_path_identities": stats.backend_fast_path_identities,
        "backend_runtime_intrinsic_fallbacks": stats.backend_runtime_intrinsic_fallbacks,
        "arc_runtime_calls": stats.arc_runtime_calls,
        "allocation_runtime_calls": stats.allocation_runtime_calls,
        "task_runtime_calls": stats.task_runtime_calls,
        "task_slot_gets": stats.task_slot_gets,
        "task_slot_sets": stats.task_slot_sets,
        "async_resume_blocks": stats.async_resume_blocks,
        "await_sites": stats.await_sites,
        "state_tests": stats.state_tests,
        "async_classification": stats.async_classification,
        "async_classification_reason": stats.async_classification_reason,
        "async_ready_immediate_pure": stats.async_ready_immediate_pure,
        "async_ready_immediate_side_effectful": stats.async_ready_immediate_side_effectful,
        "async_single_await_linear": stats.async_single_await_linear,
        "async_multi_await_linear": stats.async_multi_await_linear,
        "async_branchy_await": stats.async_branchy_await,
        "async_maybe_pending": stats.async_maybe_pending,
        "async_timer_or_host_dependent": stats.async_timer_or_host_dependent,
        "ownership_non_escaping": stats.ownership_non_escaping,
        "ownership_consumed": stats.ownership_consumed,
        "ownership_borrowed": stats.ownership_borrowed,
        "ownership_maybe_escaping": stats.ownership_maybe_escaping,
        "ownership_handoff_candidates": stats.ownership_handoff_candidates,
        "iterator_runtime_calls": stats.iterator_runtime_calls,
        "range_runtime_calls": stats.range_runtime_calls,
        "induction_var_candidates": stats.induction_var_candidates,
        "shape_known_lists": stats.shape_known_lists,
        "shape_fixed_vectors": stats.shape_fixed_vectors,
        "shape_strings": stats.shape_strings,
        "shape_string_builder_candidates": stats.shape_string_builder_candidates,
        "shape_short_lived_objects": stats.shape_short_lived_objects,
        "shape_tasks": stats.shape_tasks,
        "shape_unknown": stats.shape_unknown,
        "shape_invalidations": stats.shape_invalidations,
        "shape_diagnostics": stats.shape_diagnostics,
        "escape_non_escaping": stats.escape_non_escaping,
        "escape_returned": stats.escape_returned,
        "escape_stored_to_container": stats.escape_stored_to_container,
        "escape_stored_to_object_field": stats.escape_stored_to_object_field,
        "escape_captured_closure": stats.escape_captured_closure,
        "escape_task_spilled": stats.escape_task_spilled,
        "escape_runtime_callback_args": stats.escape_runtime_callback_args,
        "escape_unknown_call_args": stats.escape_unknown_call_args,
        "escape_diagnostics": stats.escape_diagnostics,
        "optimization_candidates": stats.optimization_candidates,
        "optimization_hits": stats.optimization_hits,
        "optimization_misses": stats.optimization_misses,
        "optimization_records": stats.optimization_records,
        "optimization_records_by_candidate": stats.optimization_records_by_candidate,
        "optimization_misses_by_reason": stats.optimization_misses_by_reason,
        "runtime_calls_by_callee": stats.runtime_calls_by_callee,
        "runtime_calls_by_effect": stats.runtime_calls_by_effect,
    })
}

#[cfg(test)]
mod phase40e_tests {
    use super::*;

    #[test]
    fn phase40e_buffered_boxed_cyclic_struct_eq_masks_gc_buf_slot() {
        let src = r#"
struct Wrap {
    v: any = 0
    fn _init(v: any) {
        self.v = v
    }
}

struct Other {
    v: any = 0
    fn _init(v: any) {
        self.v = v
    }
}

fn check_opt_eq(opt_s: Wrap?, a: any, oa: any) -> bool {
    let eq_ok = (opt_s == a)
    let neq_bad = (opt_s != a)
    let diff_eq = (opt_s == oa)
    return eq_ok && !neq_bad && !diff_eq
}

fn check_buffered_eq() -> bool {
    let s = Wrap(42)
    let a: any = s
    let b: any = a
    let before_eq = (s == a)
    let before_rev = (a == s)
    // Dropping `b` decrements the boxed cyclic struct's RC 2 -> 1, buffering
    // it in PURPLE_ROOTS (`gc_buf_slot != 0` at header offset +12) under BR.
    b = none
    let after_eq = (s == a)
    let after_neq = (s != a)
    let after_rev_eq = (a == s)
    let after_rev_neq = (a != s)

    let o = Other(42)
    let oa: any = o
    let ob: any = oa
    ob = none
    let diff_type_eq = (s == oa)
    let diff_type_rev = (oa == s)
    let opt_ok = check_opt_eq(s, a, oa)
    return before_eq && before_rev && after_eq && !after_neq
        && after_rev_eq && !after_rev_neq && !diff_type_eq && !diff_type_rev && opt_ok
}

if !check_buffered_eq() {
    raise "buffered boxed cyclic struct equality mismatch"
}
"#;
        for collector in [
            CycleCollectorMode::BrAdaptive,
            CycleCollectorMode::BrFixed,
            CycleCollectorMode::Sscc,
        ] {
            let mut opts = CompilationOptions::run_defaults();
            opts.optimize.opt_level = OptLevel::O2;
            opts.runtime.cycle_collector = collector;
            run_source_with_options(src, opts).unwrap_or_else(|e| {
                panic!(
                    "buffered boxed cyclic struct eq failed under {:?}: {e}",
                    collector
                )
            });
        }
    }
}
