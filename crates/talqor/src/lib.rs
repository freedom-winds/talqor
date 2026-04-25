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

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LlvmCodegenOptions {
    pub opt_level: LlvmOptLevel,
    pub cpu: LlvmCpuTarget,
    pub fast_math: bool,
}

impl Default for LlvmCodegenOptions {
    fn default() -> Self {
        Self {
            opt_level: LlvmOptLevel::O2,
            cpu: LlvmCpuTarget::Generic,
            fast_math: false,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MirStatsOutput {
    None,
    Text,
    Json,
}

#[derive(Debug, Clone)]
pub struct CompilationOptions {
    pub optimize: OptimizeOptions,
    pub print_timings: bool,
    pub mir_stats: MirStatsOutput,
    pub llvm: LlvmCodegenOptions,
}

impl CompilationOptions {
    pub fn run_defaults() -> Self {
        Self {
            optimize: OptimizeOptions::new(OptLevel::O1),
            print_timings: false,
            mir_stats: MirStatsOutput::None,
            llvm: LlvmCodegenOptions::default(),
        }
    }

    pub fn build_defaults() -> Self {
        Self {
            optimize: OptimizeOptions::new(OptLevel::O2),
            print_timings: false,
            mir_stats: MirStatsOutput::None,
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
                "timing: pass {:<24} {} | {} | blocks {} -> {} | stmts {} -> {} | loops {} -> {} | rtcalls {} -> {} | iter {} -> {} | range {} -> {}",
                pass.name,
                format_duration(pass.elapsed),
                change_label,
                pass.before.blocks,
                pass.after.blocks,
                pass.before.statements,
                pass.after.statements,
                pass.before.loop_headers,
                pass.after.loop_headers,
                pass.before.runtime_calls,
                pass.after.runtime_calls,
                pass.before.iterator_runtime_calls,
                pass.after.iterator_runtime_calls,
                pass.before.range_runtime_calls,
                pass.after.range_runtime_calls,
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
    let (mir_module, report) = lower_source_to_mir(source, file_path, module_context, options)?;
    if print_timings {
        report.print_timings();
    }
    report.print_mir_stats(mir_stats);

    let mut jit = codegen::JitCompiler::new()?;
    jit.compile_and_run(&mir_module)?;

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
        "module: functions {} | locals {} | blocks {} | stmts {} | loops {} | back-edges {} | rtcalls {} | iter-rtcalls {} | range-rtcalls {} | induction-candidates {}\n",
        totals.functions,
        totals.locals,
        totals.blocks,
        totals.statements,
        totals.loop_headers,
        totals.back_edges,
        totals.runtime_calls,
        totals.iterator_runtime_calls,
        totals.range_runtime_calls,
        totals.induction_var_candidates,
    ));

    for func in &diag.functions {
        let survivors = range_iterator_survivors(func);
        let survivor_label = if survivors.is_empty() {
            "none".to_string()
        } else {
            survivors.join(", ")
        };
        out.push_str(&format!(
            "  fn {}: locals {} | blocks {} | stmts {} | loops {} | back-edges {} | rtcalls {} | iter-rtcalls {} | range-rtcalls {} | induction-candidates {} | survivors {}\n",
            func.name,
            func.locals,
            func.blocks,
            func.statements,
            func.loop_headers,
            func.back_edges,
            func.runtime_calls,
            func.iterator_runtime_calls,
            func.range_runtime_calls,
            func.induction_var_candidates,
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
        "loop_headers": stats.loop_headers,
        "back_edges": stats.back_edges,
        "runtime_calls": stats.runtime_calls,
        "iterator_runtime_calls": stats.iterator_runtime_calls,
        "range_runtime_calls": stats.range_runtime_calls,
        "induction_var_candidates": stats.induction_var_candidates,
    })
}

fn function_stats_json(stats: &FunctionStats) -> serde_json::Value {
    serde_json::json!({
        "name": stats.name,
        "locals": stats.locals,
        "blocks": stats.blocks,
        "statements": stats.statements,
        "loop_headers": stats.loop_headers,
        "back_edges": stats.back_edges,
        "runtime_calls": stats.runtime_calls,
        "iterator_runtime_calls": stats.iterator_runtime_calls,
        "range_runtime_calls": stats.range_runtime_calls,
        "induction_var_candidates": stats.induction_var_candidates,
        "runtime_calls_by_callee": stats.runtime_calls_by_callee,
    })
}
