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
use std::time::{Duration, Instant};

pub use mir::opt::{
    FunctionStats, MirDumpConfig, ModuleDiagnostics, OptLevel, OptimizationReport, OptimizeOptions,
    PassReport,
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
    pub llvm: LlvmCodegenOptions,
}

impl CompilationOptions {
    pub fn run_defaults() -> Self {
        Self {
            optimize: OptimizeOptions::new(OptLevel::O1),
            print_timings: false,
            mir_stats: MirStatsOutput::None,
            runtime_counters: RuntimeCountersOutput::None,
            llvm: LlvmCodegenOptions::default(),
        }
    }

    pub fn build_defaults() -> Self {
        Self {
            optimize: OptimizeOptions::new(OptLevel::O2),
            print_timings: false,
            mir_stats: MirStatsOutput::None,
            runtime_counters: RuntimeCountersOutput::None,
            llvm: LlvmCodegenOptions::default(),
        }
    }
}

#[derive(Debug, Clone)]
pub struct CompilationReport {
    pub mir_build_time: Duration,
    pub optimization: OptimizationReport,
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

        serde_json::json!({
            "opt_level": self.optimization.opt_level.as_str(),
            "mir_build_ms": duration_ms(self.mir_build_time),
            "mir_optimize_ms": duration_ms(self.optimization.total_time),
            "before": module_diagnostics_json(&self.optimization.before_diagnostics),
            "after": module_diagnostics_json(&self.optimization.after_diagnostics),
            "passes": passes,
        })
        .to_string()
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
    let (mir_module, report) = lower_source_to_mir(source, file_path, module_context, options)?;
    if print_timings {
        report.print_timings();
    }
    report.print_mir_stats(mir_stats);

    let mut jit = codegen::JitCompiler::new()?;
    let collect_runtime_counters = matches!(runtime_counters, RuntimeCountersOutput::Json);
    if collect_runtime_counters {
        runtime::runtime_counters_reset();
        runtime::runtime_counters_set_enabled(true);
    }
    let run_result = jit.compile_and_run(&mir_module);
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
    let (mir_module, report) = lower_source_to_mir(source, file_path, module_context, options)?;
    if print_timings {
        report.print_timings();
    }
    report.print_mir_stats(mir_stats);

    let aot = codegen::AotCompiler::new()?;
    aot.compile_to_object(&mir_module, output)?;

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
    let (mir_module, report) = lower_source_to_mir(source, file_path, module_context, options)?;
    if print_timings {
        report.print_timings();
    }
    report.print_mir_stats(mir_stats);

    codegen::LlvmCompiler::compile_to_object(&mir_module, output, &llvm_options)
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

    let (program, parse_diag) = parser::parse(source);
    if parse_diag.has_errors() {
        return Err(parse_diag.format(source, &file_name));
    }

    let hir_module = hir::HirLowering::new_with_module_resolution_context(module_context)
        .lower(&program)
        .map_err(|diag| diag.format(source, &file_name))?;

    let mir_build_start = Instant::now();
    let mut mir_module = mir::MirBuilder::lower_module(&hir_module);
    let mir_build_time = mir_build_start.elapsed();

    let optimization = mir::opt::optimize_module(&mut mir_module, options.optimize)?;

    Ok((
        mir_module,
        CompilationReport {
            mir_build_time,
            optimization,
        },
    ))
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
        "module: functions {} | locals {} | blocks {} | stmts {} | calls {} | inline-sites {} | closure-calls {} | loops {} | back-edges {} | rtcalls {} | intrinsics {} | arc-rtcalls {} | alloc-rtcalls {} | task-rtcalls {} | task-slot-get/set {}/{} | async-resume-blocks {} | await-sites {} | state-tests {} | ownership non/consumed/borrowed/escape {}/{}/{}/{} | handoffs {} | iter-rtcalls {} | range-rtcalls {} | induction-candidates {} | shapes list/vector/string/builder/object/task/unknown {}/{}/{}/{}/{}/{}/{} invalidations {}\n",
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
        totals.arc_runtime_calls,
        totals.allocation_runtime_calls,
        totals.task_runtime_calls,
        totals.task_slot_gets,
        totals.task_slot_sets,
        totals.async_resume_blocks,
        totals.await_sites,
        totals.state_tests,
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
    ));

    for func in &diag.functions {
        let survivors = range_iterator_survivors(func);
        let survivor_label = if survivors.is_empty() {
            "none".to_string()
        } else {
            survivors.join(", ")
        };
        out.push_str(&format!(
            "  fn {}: locals {} | blocks {} | stmts {} | calls {} | inline-sites {} | call-density/1k {} | helper {} | eligible {}{} | loops {} | back-edges {} | rtcalls {} | intrinsics {} | arc {} | alloc {} | task {} | task-slot-get/set {}/{} | async-blocks {} | await-sites {} | state-tests {} | ownership {}/{}/{}/{} | handoffs {} | iter {} | range {} | induction {} | shapes {}/{}/{}/{}/{}/{}/{} invalid {} | survivors {}\n",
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
            func.arc_runtime_calls,
            func.allocation_runtime_calls,
            func.task_runtime_calls,
            func.task_slot_gets,
            func.task_slot_sets,
            func.async_resume_blocks,
            func.await_sites,
            func.state_tests,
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
        "arc_runtime_calls": stats.arc_runtime_calls,
        "allocation_runtime_calls": stats.allocation_runtime_calls,
        "task_runtime_calls": stats.task_runtime_calls,
        "task_slot_gets": stats.task_slot_gets,
        "task_slot_sets": stats.task_slot_sets,
        "async_resume_blocks": stats.async_resume_blocks,
        "await_sites": stats.await_sites,
        "state_tests": stats.state_tests,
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
        "arc_runtime_calls": stats.arc_runtime_calls,
        "allocation_runtime_calls": stats.allocation_runtime_calls,
        "task_runtime_calls": stats.task_runtime_calls,
        "task_slot_gets": stats.task_slot_gets,
        "task_slot_sets": stats.task_slot_sets,
        "async_resume_blocks": stats.async_resume_blocks,
        "await_sites": stats.await_sites,
        "state_tests": stats.state_tests,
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
        "runtime_calls_by_callee": stats.runtime_calls_by_callee,
        "runtime_calls_by_effect": stats.runtime_calls_by_effect,
    })
}
