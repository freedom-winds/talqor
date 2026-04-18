mod doc_tool;
mod format_tool;
mod import_tool;
mod lsp;
mod package_tool;
mod pretty;
mod symbols;
mod test_tool;
mod tooling;

use std::env;
use std::fs;
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};
use std::process;

#[derive(Copy, Clone, PartialEq, Eq)]
enum Backend {
    Cranelift,
    Llvm,
}

/// Dispatch to the LLVM backend when compiled with `--features llvm`,
/// otherwise error out with a build-flag hint.
#[cfg(feature = "llvm")]
fn compile_to_object_llvm_dispatch_with_context(
    source: &str,
    file_path: Option<&Path>,
    module_context: talqor::hir::ModuleResolutionContext,
    obj_path: &Path,
) -> Result<(), String> {
    talqor::compile_to_object_llvm_with_module_context(source, file_path, module_context, obj_path)
}

#[cfg(not(feature = "llvm"))]
fn compile_to_object_llvm_dispatch_with_context(
    _source: &str,
    _file_path: Option<&Path>,
    _module_context: talqor::hir::ModuleResolutionContext,
    _obj_path: &Path,
) -> Result<(), String> {
    Err("--backend=llvm requires talqor-cli built with --features llvm (ADR 0002)\n".to_string())
}

fn main() {
    let args: Vec<String> = env::args().collect();

    if args.len() < 2 {
        print_usage();
        process::exit(1);
    }

    match args[1].as_str() {
        "run" => cmd_run(&args[2..]),
        "build" => cmd_build(&args[2..]),
        "repl" => cmd_repl(),
        "test" => test_tool::cmd_test(&args[2..]),
        "fmt" => format_tool::cmd_fmt(&args[2..]),
        "doc" => doc_tool::cmd_doc(&args[2..]),
        "import" => import_tool::cmd_import(&args[2..]),
        "lsp" => lsp::cmd_lsp(),
        "init" => package_tool::cmd_init(&args[2..]),
        "add" => package_tool::cmd_add(&args[2..]),
        "install" => package_tool::cmd_install(&args[2..]),
        "uninstall" => package_tool::cmd_uninstall(&args[2..]),
        "search" => package_tool::cmd_search(&args[2..]),
        "publish" => package_tool::cmd_publish(&args[2..]),
        "registry" => package_tool::cmd_registry(&args[2..]),
        "version" | "--version" | "-v" => {
            println!("talqor {}", env!("CARGO_PKG_VERSION"));
        }
        "help" | "--help" | "-h" => print_usage(),
        other => {
            if other.ends_with(".tq") || other.ends_with(".talqor") {
                cmd_run(&args[1..]);
            } else {
                eprintln!("unknown command: {}", other);
                print_usage();
                process::exit(1);
            }
        }
    }
}

fn print_usage() {
    eprintln!(
        "\
Talqor — a native compiled high-level language

Usage:
  talqor run <file.tq>     JIT-compile and run a Talqor source file
  talqor build <file.tq>   Compile to native binary (AOT)
  talqor repl              Start interactive REPL (JIT)
  talqor test [paths...]   Run Talqor test files
  talqor fmt [paths...]    Format Talqor source files
  talqor doc [paths...]    Generate Markdown API docs
  talqor import ...        Import external ML/data assets into Talqor JSON assets
  talqor lsp               Run the Talqor LSP server over stdio
  talqor init [dir]        Initialize a new Talqor project
  talqor add <pkg>         Add a dependency and install it
  talqor install           Install project dependencies
  talqor install <pkg>     Install a dependency directly, pip-style
  talqor uninstall <pkg>   Remove a dependency and resync the lockfile
  talqor search [query]    Search packages in a registry index
  talqor publish [dir]     Publish the current package to a registry
  talqor registry serve    Run a simple Talqor package registry
  talqor registry index    Print the current registry index
  talqor <file.tq>          Shorthand for 'talqor run <file>'
  talqor version           Print version
  talqor help              Print this help

Options for build:
  -o <output>               Set output file name (default: input stem)
  --backend=<cranelift|llvm>
                            Choose code generator. Default: cranelift.
                            llvm requires talqor built with --features llvm.

Options for fmt:
  --check                   Exit non-zero if formatting changes are needed

Options for doc:
  -o, --output <dir>        Set output directory (default: target/talqor-docs)
"
    );
}

// ---------------------------------------------------------------------------
// talqor run — JIT compile and execute
// ---------------------------------------------------------------------------

fn cmd_run(args: &[String]) {
    if args.is_empty() {
        eprintln!("error: no input file specified");
        eprintln!("usage: talqor run <file.tq>");
        process::exit(1);
    }

    let path = Path::new(&args[0]);
    if let Err(e) = package_tool::run_file_with_project_context(path) {
        eprint!("{}", e);
        process::exit(1);
    }
}

// ---------------------------------------------------------------------------
// talqor build — AOT compile to native executable
// ---------------------------------------------------------------------------

fn cmd_build(args: &[String]) {
    if args.is_empty() {
        eprintln!("error: no input file specified");
        eprintln!("usage: talqor build <file.tq> [-o output] [--backend=cranelift|llvm]");
        process::exit(1);
    }

    // Pre-pass: extract --backend=<name> (consumed from args) so the
    // downstream -o parsing only sees positional flags.
    let mut filtered: Vec<String> = Vec::with_capacity(args.len());
    let mut backend = Backend::Cranelift;
    for a in args {
        if let Some(value) = a.strip_prefix("--backend=") {
            backend = match value {
                "cranelift" => Backend::Cranelift,
                "llvm" => Backend::Llvm,
                other => {
                    eprintln!("error: unknown --backend '{}' (expected cranelift|llvm)", other);
                    process::exit(1);
                }
            };
        } else {
            filtered.push(a.clone());
        }
    }
    let args = &filtered[..];

    if args.is_empty() {
        eprintln!("error: no input file specified");
        eprintln!("usage: talqor build <file.tq> [-o output] [--backend=cranelift|llvm]");
        process::exit(1);
    }

    let input_path = Path::new(&args[0]);
    let source = match fs::read_to_string(input_path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: cannot read '{}': {}", input_path.display(), e);
            process::exit(1);
        }
    };

    // Parse -o flag
    let output_name = if args.len() >= 3 && args[1] == "-o" {
        args[2].clone()
    } else {
        input_path
            .file_stem()
            .map(|s| s.to_string_lossy().to_string())
            .unwrap_or_else(|| "a.out".to_string())
    };

    // Determine platform-specific executable extension
    let exe_path = if cfg!(target_os = "windows") {
        PathBuf::from(format!("{}.exe", output_name))
    } else {
        PathBuf::from(&output_name)
    };

    let obj_path = PathBuf::from(format!("{}.o", output_name));
    let module_context = match package_tool::module_context_for_path(input_path) {
        Ok(context) => context,
        Err(error) => {
            eprintln!("build error: {}", error);
            process::exit(1);
        }
    };

    // Step 1: Compile to object file (backend-selected)
    let compile_result = match backend {
        Backend::Cranelift => {
            talqor::compile_to_object_with_module_context(
                &source,
                Some(input_path),
                module_context.clone(),
                &obj_path,
            )
        }
        Backend::Llvm => compile_to_object_llvm_dispatch_with_context(
            &source,
            Some(input_path),
            module_context,
            &obj_path,
        ),
    };
    if let Err(e) = compile_result {
        eprint!("{}", e);
        process::exit(1);
    }

    // Step 2: Link with system linker to produce executable
    if let Err(e) = link_executable(&obj_path, &exe_path) {
        eprintln!("link error: {}", e);
        // Clean up object file on link failure
        let _ = fs::remove_file(&obj_path);
        process::exit(1);
    }

    // Clean up object file
    let _ = fs::remove_file(&obj_path);

    println!("compiled: {}", exe_path.display());
}

/// Find the talqor-rt static library path.
fn find_runtime_lib() -> Result<PathBuf, String> {
    // The runtime library is built alongside the compiler.
    // Look in the same directory as the current executable.
    let exe_dir = env::current_exe()
        .map_err(|e| format!("cannot find current exe: {}", e))?
        .parent()
        .ok_or("cannot find exe directory")?
        .to_path_buf();

    // Check for the library in common locations
    let candidates = [
        exe_dir.join("talqor_rt.lib"),        // Windows MSVC
        exe_dir.join("libtalqor_rt.a"),        // Unix / MinGW
        exe_dir.join("../lib/talqor_rt.lib"),
        exe_dir.join("../lib/libtalqor_rt.a"),
    ];

    for path in &candidates {
        if path.exists() {
            return Ok(path.clone());
        }
    }

    // Also check deps directory
    let deps_dir = exe_dir.join("deps");
    if deps_dir.exists() {
        if let Ok(entries) = std::fs::read_dir(&deps_dir) {
            for entry in entries.flatten() {
                let name = entry.file_name();
                let name_str = name.to_string_lossy();
                if name_str.starts_with("talqor_rt") && (name_str.ends_with(".lib") || name_str.ends_with(".a")) {
                    return Ok(entry.path());
                }
            }
        }
    }

    Err(format!(
        "cannot find talqor runtime library (talqor_rt.lib or libtalqor_rt.a)\n\
         looked in: {}",
        exe_dir.display()
    ))
}

#[cfg(feature = "python")]
fn find_python_import_lib() -> Result<PathBuf, String> {
    let python = env::var("PYO3_PYTHON").unwrap_or_else(|_| "python".to_string());
    let output = process::Command::new(&python)
        .arg("-c")
        .arg("import sys, pathlib; print(pathlib.Path(sys.base_prefix) / 'libs'); print(f'python{sys.version_info[0]}{sys.version_info[1]}.lib')")
        .output()
        .map_err(|e| format!("cannot run {} to discover Python import lib: {}", python, e))?;

    if !output.status.success() {
        return Err(format!(
            "python import-lib probe failed:\n{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        ));
    }

    let stdout = String::from_utf8_lossy(&output.stdout);
    let mut lines = stdout.lines().map(str::trim).filter(|s| !s.is_empty());
    let lib_dir = PathBuf::from(lines.next().ok_or("python probe did not return a libs dir")?);
    let lib_name = lines.next().ok_or("python probe did not return an import-lib name")?;

    let exact = lib_dir.join(lib_name);
    if exact.exists() {
        return Ok(exact);
    }

    let generic = lib_dir.join("python3.lib");
    if generic.exists() {
        return Ok(generic);
    }

    Err(format!(
        "cannot find Python import library in '{}' (tried '{}' and '{}')",
        lib_dir.display(),
        exact.display(),
        generic.display()
    ))
}

/// Link an object file into a native executable using the system linker.
fn link_executable(obj_path: &Path, exe_path: &Path) -> Result<(), String> {
    let rt_lib = find_runtime_lib()?;
    #[cfg(feature = "python")]
    let python_lib = Some(find_python_import_lib()?);
    #[cfg(not(feature = "python"))]
    let python_lib: Option<PathBuf> = None;

    // Write a minimal Rust wrapper that calls into the Talqor object file.
    // The object file exports `main` (generated by AotCompiler::emit_c_main).
    // We use a Rust shim that calls it via extern.
    let wrapper_path = obj_path.with_extension("rs");
    std::fs::write(&wrapper_path,
        "extern \"C\" { fn __talqor_main(); }\n\
         fn main() { unsafe { __talqor_main(); } }\n"
    ).map_err(|e| format!("write wrapper: {}", e))?;

    // Use rustc as the linker driver — it knows how to find MSVC/gcc
    let mut cmd = process::Command::new("rustc");
    cmd.arg("--edition=2021")
        .arg("--crate-type=bin")
        .arg(&wrapper_path)
        .arg("-o")
        .arg(exe_path)
        .arg("-C")
        .arg(format!("link-arg={}", obj_path.display()))
        .arg("-C")
        .arg(format!("link-arg={}", rt_lib.display()));

    if let Some(py_lib) = python_lib {
        cmd.arg("-C")
            .arg(format!("link-arg={}", py_lib.display()));
    }

    let result = cmd.output();

    let _ = std::fs::remove_file(&wrapper_path);

    match result {
        Ok(output) if output.status.success() => Ok(()),
        Ok(output) => Err(format!(
            "rustc link failed:\n{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )),
        Err(e) => Err(format!(
            "cannot find rustc for linking: {}\n\
             Ensure Rust is installed (rustup.rs)",
            e
        )),
    }
}

// ---------------------------------------------------------------------------
// talqor repl — interactive JIT REPL
// ---------------------------------------------------------------------------

fn cmd_repl() {
    println!("Talqor REPL v{} (JIT compiled)", env!("CARGO_PKG_VERSION"));
    println!("Type expressions or statements. Use Ctrl+D (EOF) to exit.");
    println!();

    let stdin = io::stdin();

    loop {
        print!(">>> ");
        io::stdout().flush().unwrap();

        let mut line = String::new();
        match stdin.lock().read_line(&mut line) {
            Ok(0) => {
                println!();
                break;
            }
            Ok(_) => {}
            Err(e) => {
                eprintln!("read error: {}", e);
                break;
            }
        }

        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        if line == "exit" || line == "quit" {
            break;
        }

        if let Err(e) = talqor::run_source(line) {
            eprint!("{}", e);
        }
    }
}
