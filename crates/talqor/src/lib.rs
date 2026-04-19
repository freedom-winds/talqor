pub mod common;
pub mod lexer;
pub mod ast;
pub mod parser;
pub mod hir;
pub mod mir;
pub mod codegen;
pub mod runtime;

use std::path::Path;
use std::time::{Duration, Instant};

pub use mir::opt::{MirDumpConfig, OptLevel, OptimizeOptions, OptimizationReport, PassReport};

#[derive(Debug, Clone, Copy)]
pub struct CompilationOptions {
    pub optimize: OptimizeOptions,
    pub print_timings: bool,
}

impl CompilationOptions {
    pub const fn run_defaults() -> Self {
        Self {
            optimize: OptimizeOptions::new(OptLevel::O1),
            print_timings: false,
        }
    }

    pub const fn build_defaults() -> Self {
        Self {
            optimize: OptimizeOptions::new(OptLevel::O2),
            print_timings: false,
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
                "timing: pass {:<24} {} | {} | blocks {} -> {} | stmts {} -> {}",
                pass.name,
                format_duration(pass.elapsed),
                change_label,
                pass.before.blocks,
                pass.after.blocks,
                pass.before.statements,
                pass.after.statements,
            );
        }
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
    run_source_with_module_context_and_options(source, hir::ModuleResolutionContext::new(None), options)
}

/// Compile and JIT-execute a Talqor source string with an explicit module
/// resolution context.
pub fn run_source_with_module_context(
    source: &str,
    module_context: hir::ModuleResolutionContext,
) -> Result<(), String> {
    run_source_with_module_context_and_options(source, module_context, CompilationOptions::run_defaults())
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
    run_file_with_module_context_and_options(path, module_context, CompilationOptions::run_defaults())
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
    let (mir_module, report) = lower_source_to_mir(source, file_path, module_context, options)?;
    if options.print_timings {
        report.print_timings();
    }

    let mut jit = codegen::JitCompiler::new()?;
    jit.compile_and_run(&mir_module)?;

    Ok(())
}

/// Compile a Talqor source file to a native object file (AOT).
/// Returns the path to the generated object file.
pub fn compile_to_object(source: &str, file_path: Option<&Path>, output: &Path) -> Result<(), String> {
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
    let (mir_module, report) = lower_source_to_mir(source, file_path, module_context, options)?;
    if options.print_timings {
        report.print_timings();
    }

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
    let (mir_module, report) = lower_source_to_mir(source, file_path, module_context, options)?;
    if options.print_timings {
        report.print_timings();
    }

    codegen::LlvmCompiler::compile_to_object(&mir_module, output)
}

fn lower_source_to_mir(
    source: &str,
    file_path: Option<&Path>,
    module_context: hir::ModuleResolutionContext,
    options: CompilationOptions,
) -> Result<(mir::MirModule, CompilationReport), String> {
    let file_name = file_path.map(|p| p.display().to_string()).unwrap_or_else(|| "<input>".to_string());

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
