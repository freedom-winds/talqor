pub mod common;
pub mod lexer;
pub mod ast;
pub mod parser;
pub mod hir;
pub mod mir;
pub mod codegen;
pub mod runtime;

use std::path::Path;

/// Compile and JIT-execute a Talqor source string (no module resolution).
///
/// Pipeline: Source -> Lexer -> Parser -> AST -> HIR -> MIR -> Cranelift JIT -> execute
pub fn run_source(source: &str) -> Result<(), String> {
    run_source_with_module_context(source, hir::ModuleResolutionContext::new(None))
}

/// Compile and JIT-execute a Talqor source string with an explicit module
/// resolution context.
pub fn run_source_with_module_context(
    source: &str,
    module_context: hir::ModuleResolutionContext,
) -> Result<(), String> {
    run_source_with_path_and_context(source, None, module_context)
}

/// Compile and JIT-execute a Talqor source file with module resolution support.
pub fn run_file(path: &Path) -> Result<(), String> {
    run_file_with_module_context(path, hir::ModuleResolutionContext::new(path.parent()))
}

/// Compile and JIT-execute a Talqor source file with an explicit module
/// resolution context.
pub fn run_file_with_module_context(
    path: &Path,
    module_context: hir::ModuleResolutionContext,
) -> Result<(), String> {
    let source = std::fs::read_to_string(path)
        .map_err(|e| format!("cannot read '{}': {}", path.display(), e))?;
    run_source_with_path_and_context(&source, Some(path), module_context)
}

/// Internal: compile and JIT-execute with optional file path for module resolution.
fn run_source_with_path_and_context(
    source: &str,
    file_path: Option<&Path>,
    module_context: hir::ModuleResolutionContext,
) -> Result<(), String> {
    let file_name = file_path.map(|p| p.display().to_string()).unwrap_or_else(|| "<input>".to_string());

    // 1. Lex + Parse -> AST
    let (program, parse_diag) = parser::parse(source);
    if parse_diag.has_errors() {
        return Err(parse_diag.format(source, &file_name));
    }

    // 2. AST -> HIR (name resolution, type resolution, desugaring, module imports)
    let hir_module = hir::HirLowering::new_with_module_resolution_context(module_context)
        .lower(&program)
        .map_err(|diag| diag.format(source, &file_name))?;

    // 3. HIR -> MIR (CFG with basic blocks)
    let mir_module = mir::MirBuilder::lower_module(&hir_module);

    // 4. MIR -> Cranelift JIT -> execute
    let mut jit = codegen::JitCompiler::new()?;
    jit.compile_and_run(&mir_module)?;

    Ok(())
}

/// Compile a Talqor source file to a native object file (AOT).
/// Returns the path to the generated object file.
pub fn compile_to_object(source: &str, file_path: Option<&Path>, output: &Path) -> Result<(), String> {
    compile_to_object_with_module_context(
        source,
        file_path,
        hir::ModuleResolutionContext::new(file_path.and_then(|p| p.parent())),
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
    let file_name = file_path.map(|p| p.display().to_string()).unwrap_or_else(|| "<input>".to_string());

    // 1. Lex + Parse -> AST
    let (program, parse_diag) = parser::parse(source);
    if parse_diag.has_errors() {
        return Err(parse_diag.format(source, &file_name));
    }

    // 2. AST -> HIR
    let hir_module = hir::HirLowering::new_with_module_resolution_context(module_context)
        .lower(&program)
        .map_err(|diag| diag.format(source, &file_name))?;

    // 3. HIR -> MIR
    let mir_module = mir::MirBuilder::lower_module(&hir_module);

    // 4. MIR -> Cranelift object file (AOT)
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
    compile_to_object_llvm_with_module_context(
        source,
        file_path,
        hir::ModuleResolutionContext::new(file_path.and_then(|p| p.parent())),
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

    let mir_module = mir::MirBuilder::lower_module(&hir_module);

    codegen::LlvmCompiler::compile_to_object(&mir_module, output)
}
