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
/// Pipeline: Source → Lexer → Parser → AST → HIR → MIR → Cranelift JIT → execute
pub fn run_source(source: &str) -> Result<(), String> {
    run_source_with_path(source, None)
}

/// Compile and JIT-execute a Talqor source file with module resolution support.
pub fn run_file(path: &Path) -> Result<(), String> {
    let source = std::fs::read_to_string(path)
        .map_err(|e| format!("cannot read '{}': {}", path.display(), e))?;
    run_source_with_path(&source, Some(path))
}

/// Internal: compile and JIT-execute with optional file path for module resolution.
fn run_source_with_path(source: &str, file_path: Option<&Path>) -> Result<(), String> {
    let file_name = file_path.map(|p| p.display().to_string()).unwrap_or_else(|| "<input>".to_string());

    // 1. Lex + Parse → AST
    let (program, parse_diag) = parser::parse(source);
    if parse_diag.has_errors() {
        return Err(parse_diag.format(source, &file_name));
    }

    // 2. AST → HIR (name resolution, type resolution, desugaring, module imports)
    let base_dir = file_path.and_then(|p| p.parent());
    let hir_module = hir::HirLowering::new_with_module_context(base_dir)
        .lower(&program)
        .map_err(|diag| diag.format(source, &file_name))?;

    // 3. HIR → MIR (CFG with basic blocks)
    let mir_module = mir::MirBuilder::lower_module(&hir_module);

    // 4. MIR → Cranelift JIT → execute
    let mut jit = codegen::JitCompiler::new()?;
    jit.compile_and_run(&mir_module)?;

    Ok(())
}

/// Compile a Talqor source file to a native object file (AOT).
/// Returns the path to the generated object file.
pub fn compile_to_object(source: &str, file_path: Option<&Path>, output: &Path) -> Result<(), String> {
    let file_name = file_path.map(|p| p.display().to_string()).unwrap_or_else(|| "<input>".to_string());

    // 1. Lex + Parse → AST
    let (program, parse_diag) = parser::parse(source);
    if parse_diag.has_errors() {
        return Err(parse_diag.format(source, &file_name));
    }

    // 2. AST → HIR
    let base_dir = file_path.and_then(|p| p.parent());
    let hir_module = hir::HirLowering::new_with_module_context(base_dir)
        .lower(&program)
        .map_err(|diag| diag.format(source, &file_name))?;

    // 3. HIR → MIR
    let mir_module = mir::MirBuilder::lower_module(&hir_module);

    // 4. MIR → Cranelift object file (AOT)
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
    let file_name = file_path
        .map(|p| p.display().to_string())
        .unwrap_or_else(|| "<input>".to_string());

    let (program, parse_diag) = parser::parse(source);
    if parse_diag.has_errors() {
        return Err(parse_diag.format(source, &file_name));
    }

    let base_dir = file_path.and_then(|p| p.parent());
    let hir_module = hir::HirLowering::new_with_module_context(base_dir)
        .lower(&program)
        .map_err(|diag| diag.format(source, &file_name))?;

    let mir_module = mir::MirBuilder::lower_module(&hir_module);

    codegen::LlvmCompiler::compile_to_object(&mir_module, output)
}
