mod doc_tool;
mod format_tool;
mod import_tool;
mod lsp;
mod package_tool;
mod pretty;
mod py_translate;
mod symbols;
mod test_tool;
mod tooling;
mod translate_tool;

use std::env;
use std::fs;
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};
use std::process;
use std::time::Instant;

use sha2::{Digest, Sha256};

#[derive(Copy, Clone, PartialEq, Eq)]
enum Backend {
    Cranelift,
    Llvm,
}

impl Backend {
    const fn as_str(self) -> &'static str {
        match self {
            Self::Cranelift => "cranelift",
            Self::Llvm => "llvm",
        }
    }
}

/// Dispatch to the LLVM backend when compiled with `--features llvm`,
/// otherwise error out with a build-flag hint.
#[cfg(feature = "llvm")]
fn compile_to_object_llvm_dispatch_with_context(
    source: &str,
    file_path: Option<&Path>,
    module_context: talqor::hir::ModuleResolutionContext,
    options: talqor::CompilationOptions,
    obj_path: &Path,
) -> Result<(), String> {
    talqor::compile_to_object_llvm_with_module_context_and_options(
        source,
        file_path,
        module_context,
        options,
        obj_path,
    )
}

#[cfg(not(feature = "llvm"))]
fn compile_to_object_llvm_dispatch_with_context(
    _source: &str,
    _file_path: Option<&Path>,
    _module_context: talqor::hir::ModuleResolutionContext,
    _options: talqor::CompilationOptions,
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
        "translate" => translate_tool::cmd_translate(&args[2..]),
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
  talqor translate <pkg|path>
                            Translate a restricted pure-Python package subset into a local Talqor package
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
  -O0 | -O1 | -O2           MIR optimization level (run default: O1, build default: O2)
  --dump-mir                Dump MIR before and after optimization
  --dump-mir-after-each-pass
                            Dump MIR before optimization and after every pass
  --timings                 Print MIR build/optimization timing counters
  --mir-stats               Print loop/runtime-call MIR statistics before and after optimization
  --mir-stats-json          Emit the same MIR statistics as one JSON line on stderr
  --runtime-counters-json   Enable runtime counters for talqor run/build and emit one JSON line on stderr
  --cycle-collector=<br-fixed|br-adaptive|sscc|sscc-alloc-reg>
                            Select ARC cycle collector mode (default: br-fixed)
  --sscc-unsafe-hazard=<rc1|no-self-check>
                            Phase Fix-5A ablation: deliberately unsafe hazard mode (rc1 | no-self-check)
  --sscc-hazard-shadow      Phase Fix-5A instrumentation: emit store-site hazard shadow probes (TALQOR_HAZARD_SHADOW_JSON)
  --br-live-root-filter     Enable Joisha ISMM 2007 §3.4 conservative live-root filter on BR decrefs
  --allocator=<system|slab> Select small-object allocator mode (default: slab)
  --no-compact-list         Ablation: disable Layer 1 inline single-allocation TalqorList
  --no-inline-list-release  Ablation: disable Layer 1 inline TAG_LIST release fast-path
  --no-layer1               Ablation: disable all Layer 1 optimizations (system allocator + no compact list + no inline list release)
  --no-mid-opt              Ablation: disable Layer 2 MidMIR optimizer (SCCP/Inliner/GVN/LICM/BCE)
  --no-ownership-opt        Ablation: disable Layer 2 ownership/ARC transforms (Move ABI, forwarding, destructive take)
  --no-layer2               Ablation: disable all Layer 2 optimizations (--no-mid-opt + --no-ownership-opt)
  --sscc-elision=<full|type-local-ownership|type-scc-leaf-fresh|type-scc-leaf|type-scc|none>
                            Ablation: select compile-time SSCC witness elision mode (default: full)
  --sscc-tcb-audit-json=<path>
                            Phase 7B opt-in: write frozen site-map & per-site TCB counterfactual audit JSON
  --sscc-site-profile=<path>
                            Phase 7B opt-in (instrumentation-only): profile per-site eligible dynamic store counts to JSON
  --no-sscc-elision         Ablation: alias for --sscc-elision=none (emit all dynamic witnesses)
  --sscc-compress-scc       Opt-in SSCC mode: retain one representative per surviving cyclic SCC in S_old
  --sscc-compress-fvs       Opt-in SSCC mode (Major GC only): 3-color DFS-FVS safe witness compression (default: off)
  --sscc-adj=<legacy|csr>   Ablation: select GC subgraph adjacency representation (default: csr)
  --sscc-major-budget=<coupled|decoupled|fixed|anti-inversion>
                            Opt-in SSCC scheduling ablation: Major GC budget mode (default: coupled)
  --sscc-major-fixed-interval=<N>
                            Opt-in SSCC scheduling ablation: cycle-capable alloc interval for fixed Major (default: 0)
  --sscc-minor-backoff      Opt-in SSCC scheduling ablation: enable Minor empty-collection backoff (default: off)
  --gc-budget-objects=<N>   Unified fixed memory-budget trigger: cycle-capable objects allocated (default: 0 = off)
  --gc-budget-bytes=<N>     Unified fixed memory-budget trigger: cycle-capable bytes allocated (default: 0 = off)
  --sscc-total-alloc-backstop=<bytes>
                            Orthogonal SSCC total-allocated-bytes backstop (e.g. 4194304, 4MiB; default: 0 = off)
  --no-low-verifier         Ablation (Experiment B only): skip LowVerifier proof checks (default: verifier ON)
  --sscc-cascade=<dirty-seed|full-drain|wide-dirty-seed|narrow-casc>
                            SSCC Major GC cascade mode: narrow P_casc+ dirty-seed (default), full-drain, wide P_r, or narrow P_casc
  --sscc-diag-cycles        Opt-in SSCC mode: emit witness-site diagnostics when cycles are collected
  --no-scalar-ssa           Deprecated no-op (legacy scalar SSA pass removed; use --no-mid-opt)
  --no-inlining             Disable O2 helper inlining
  --no-ip-specialization    Disable O2 constant-argument specialization
  --no-runtime-intrinsics   Disable v1.4 MIR runtime intrinsic recognition
  --no-sroa                 Disable v1.4 escape/SROA allocation elimination
  --no-bounds               Disable v1.4 bounds/length hoisting
  --no-container-fusion     Disable v1.4 list direct-iteration/fusion passes
  --no-string-builder       Disable v1.4 string builder lowering
  --llvm-opt=O2|O3          LLVM AOT optimization level (build + --backend=llvm only)
  --cpu=generic|native|...  LLVM AOT CPU target (build + --backend=llvm only)
  --fast-math               Enable LLVM/clang fast-math (build + --backend=llvm only)
  --lto                     Enable LLVM fat LTO mode (build + --backend=llvm only)
  --thinlto                 Enable LLVM ThinLTO mode (build + --backend=llvm only)
  --pgo-generate[=path]     Build LLVM profile-instrumented code
  --pgo-use=<profdata>      Build LLVM code using merged profile data
  --talqor-profile-generate[=path]
                            Write Talqor MIR profile JSON (default: target/talqor-profile.json)
  --talqor-profile-use=<path>
                            Validate and attach a Talqor MIR profile for profile-guided diagnostics
  --build-report-json       Emit one machine-readable build report line on stderr

Options for fmt:
  --check                   Exit non-zero if formatting changes are needed

Options for doc:
  -o, --output <dir>        Set output directory (default: target/talqor-docs)

Options for translate:
  --version <version>       Select a PyPI release version
  --name <name>             Set the output package name for local paths
  --add                     Add the generated package as a path dependency
  --dry-run                 Report translation without writing files
  --deps=none|stub|translate
                            Dependency handling policy (default: stub)
"
    );
}

// ---------------------------------------------------------------------------
// talqor run — JIT compile and execute
// ---------------------------------------------------------------------------

fn cmd_run(args: &[String]) {
    let mut options = talqor::CompilationOptions::run_defaults();
    let mut input_path = None::<PathBuf>;

    for arg in args {
        if apply_compile_flag(arg, &mut options) {
            continue;
        }
        if arg.starts_with('-') {
            eprintln!("error: unknown run option '{}'", arg);
            eprintln!("usage: talqor run <file.tq> [-O0|-O1|-O2] [--dump-mir] [--dump-mir-after-each-pass] [--timings] [--mir-stats|--mir-stats-json] [--runtime-counters-json] [--cycle-collector=br-fixed|br-adaptive|sscc] [--allocator=system|slab] [--no-compact-list] [--no-inline-list-release] [--no-layer1] [--no-mid-opt] [--no-ownership-opt] [--no-layer2] [--no-sscc-elision] [--sscc-elision=full|type-scc-leaf-fresh|type-scc-leaf|type-scc|none] [--sscc-compress-scc] [--sscc-compress-fvs] [--sscc-adj=legacy|csr] [--sscc-diag-cycles] [--talqor-profile-generate[=path]] [--talqor-profile-use=<path>] [--no-scalar-ssa] [--no-inlining] [--no-ip-specialization] [--no-runtime-intrinsics] [--no-sroa] [--no-bounds] [--no-container-fusion] [--no-string-builder]");
            process::exit(1);
        }
        if input_path.is_some() {
            eprintln!("error: only one input file can be passed to 'talqor run'");
            process::exit(1);
        }
        input_path = Some(PathBuf::from(arg));
    }

    let Some(input_path) = input_path else {
        eprintln!("error: no input file specified");
        eprintln!("usage: talqor run <file.tq> [-O0|-O1|-O2] [--dump-mir] [--dump-mir-after-each-pass] [--timings] [--mir-stats|--mir-stats-json] [--runtime-counters-json] [--cycle-collector=br-fixed|br-adaptive|sscc] [--allocator=system|slab] [--no-compact-list] [--no-inline-list-release] [--no-layer1] [--no-mid-opt] [--no-ownership-opt] [--no-layer2] [--no-sscc-elision] [--sscc-elision=full|type-scc-leaf-fresh|type-scc-leaf|type-scc|none] [--sscc-compress-scc] [--sscc-compress-fvs] [--sscc-adj=legacy|csr] [--sscc-diag-cycles] [--talqor-profile-generate[=path]] [--talqor-profile-use=<path>] [--no-scalar-ssa] [--no-inlining] [--no-ip-specialization] [--no-runtime-intrinsics] [--no-sroa] [--no-bounds] [--no-container-fusion] [--no-string-builder]");
        process::exit(1);
    };

    #[cfg(not(feature = "runtime-counters"))]
    if matches!(options.runtime_counters, talqor::RuntimeCountersOutput::Json) {
        eprintln!("error: --runtime-counters-json requires a runtime-counters build (rebuild with --features runtime-counters)");
        process::exit(1);
    }

    if let Err(e) = package_tool::run_file_with_project_context_and_options(&input_path, options) {
        eprint!("{}", e);
        process::exit(1);
    }
}

// ---------------------------------------------------------------------------
// talqor build — AOT compile to native executable
// ---------------------------------------------------------------------------

fn cmd_build(args: &[String]) {
    let mut options = talqor::CompilationOptions::build_defaults();
    let mut backend = Backend::Cranelift;
    let mut input_path = None::<PathBuf>;
    let mut output_name = None::<String>;
    let mut build_report_json = false;

    let mut index = 0usize;
    while index < args.len() {
        let arg = &args[index];
        if apply_compile_flag(arg, &mut options) {
            index += 1;
            continue;
        }

        if let Some(value) = arg.strip_prefix("--backend=") {
            backend = match value {
                "cranelift" => Backend::Cranelift,
                "llvm" => Backend::Llvm,
                other => {
                    eprintln!(
                        "error: unknown --backend '{}' (expected cranelift|llvm)",
                        other
                    );
                    process::exit(1);
                }
            };
            index += 1;
            continue;
        }

        match arg.as_str() {
            "--build-report-json" => {
                build_report_json = true;
                index += 1;
            }
            "-o" => {
                let Some(value) = args.get(index + 1) else {
                    eprintln!("error: -o requires an output path");
                    process::exit(1);
                };
                output_name = Some(value.clone());
                index += 2;
            }
            value if value.starts_with('-') => {
                eprintln!("error: unknown build option '{}'", value);
                eprintln!("{}", build_usage());
                process::exit(1);
            }
            value => {
                if input_path.is_some() {
                    eprintln!("error: only one input file can be passed to 'talqor build'");
                    process::exit(1);
                }
                input_path = Some(PathBuf::from(value));
                index += 1;
            }
        }
    }

    let Some(input_path) = input_path else {
        eprintln!("error: no input file specified");
        eprintln!("{}", build_usage());
        process::exit(1);
    };

    #[cfg(not(feature = "runtime-counters"))]
    if matches!(options.runtime_counters, talqor::RuntimeCountersOutput::Json) {
        eprintln!("error: --runtime-counters-json requires a runtime-counters build (rebuild with --features runtime-counters)");
        process::exit(1);
    }

    if backend != Backend::Llvm && options.llvm.uses_llvm_only_build_flags() {
        eprintln!(
            "error: LLVM release-mode flags require --backend=llvm (selected backend: {})",
            backend.as_str()
        );
        process::exit(1);
    }
    if options.llvm.pgo_generate.is_some() && options.llvm.pgo_use.is_some() {
        eprintln!("error: --pgo-generate and --pgo-use cannot be used together");
        process::exit(1);
    }
    if let Some(profile) = &options.llvm.pgo_use {
        if !Path::new(profile).exists() {
            eprintln!("error: --pgo-use profile does not exist: {}", profile);
            process::exit(1);
        }
    }

    let input_path = input_path.as_path();
    let source = match fs::read_to_string(input_path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: cannot read '{}': {}", input_path.display(), e);
            process::exit(1);
        }
    };

    // Parse -o flag
    let output_name = output_name.unwrap_or_else(|| {
        input_path
            .file_stem()
            .map(|s| s.to_string_lossy().to_string())
            .unwrap_or_else(|| "a.out".to_string())
    });

    let mut exe_path = PathBuf::from(&output_name);
    if cfg!(target_os = "windows")
        && exe_path.extension().map_or(true, |ext| {
            ext.to_string_lossy().to_ascii_lowercase() != "exe"
        })
    {
        exe_path.set_extension("exe");
    }
    let obj_path = exe_path.with_extension("o");
    if let Some(parent) = obj_path.parent() {
        if !parent.as_os_str().is_empty() {
            if let Err(error) = fs::create_dir_all(parent) {
                eprintln!("build error: cannot create output directory: {}", error);
                process::exit(1);
            }
        }
    }
    let module_context = match package_tool::module_context_for_path(input_path) {
        Ok(context) => context,
        Err(error) => {
            eprintln!("build error: {}", error);
            process::exit(1);
        }
    };

    // Step 1: Compile to object file (backend-selected)
    let object_start = Instant::now();
    let compile_result = match backend {
        Backend::Cranelift => talqor::compile_to_object_with_module_context_and_options(
            &source,
            Some(input_path),
            module_context.clone(),
            options.clone(),
            &obj_path,
        ),
        Backend::Llvm => compile_to_object_llvm_dispatch_with_context(
            &source,
            Some(input_path),
            module_context,
            options.clone(),
            &obj_path,
        ),
    };
    if let Err(e) = compile_result {
        eprint!("{}", e);
        process::exit(1);
    }
    let object_time = object_start.elapsed();
    let stage_timings = talqor::snapshot_last_compile_timings();
    let object_bytes = fs::metadata(&obj_path).map(|meta| meta.len()).unwrap_or(0);

    // Step 2: Link with system linker to produce executable
    let link_start = Instant::now();
    let link_evidence =
        match link_executable(&obj_path, &exe_path, backend, &options, build_report_json) {
            Ok(evidence) => evidence,
            Err(e) => {
                eprintln!("link error: {}", e);
                // Clean up object file on link failure
                let _ = fs::remove_file(&obj_path);
                process::exit(1);
            }
        };
    let link_time = link_start.elapsed();
    let executable_bytes = fs::metadata(&exe_path).map(|meta| meta.len()).unwrap_or(0);

    if options.print_timings {
        eprintln!(
            "timing: low_prepare {:.3} ms | low_verifier {:.3} ms | acyclic_witness {:.3} ms | type_scc {:.3} ms (call1 {:.3} ms, call2 {:.3} ms)",
            stage_timings.low_prepare_ms(),
            stage_timings.low_verifier_ms(),
            stage_timings.acyclic_witness_ms(),
            stage_timings.type_scc_ms(),
            stage_timings.verify_persistent_ir.total_ms(),
            stage_timings.codegen.total_ms(),
        );
        eprintln!(
            "timing: AOT object {:.3} ms | link {:.3} ms | object {} bytes | executable {} bytes | backend {}{}",
            object_time.as_secs_f64() * 1000.0,
            link_time.as_secs_f64() * 1000.0,
            object_bytes,
            executable_bytes,
            backend.as_str(),
            llvm_build_label(backend, &options),
        );
    }
    if build_report_json {
        eprintln!(
            "BUILD_REPORT_JSON {}",
            serde_json::json!({
                "backend": backend.as_str(),
                "output": exe_path.display().to_string(),
                "object_bytes": object_bytes,
                "executable_bytes": executable_bytes,
                "object_ms": object_time.as_secs_f64() * 1000.0,
                "link_ms": link_time.as_secs_f64() * 1000.0,
                "parse_hir_ms": stage_timings.parse_hir_ms(),
                "mir_build_ms": stage_timings.mir_build_ms(),
                "mir_optimize_ms": stage_timings.mir_optimize_ms(),
                "low_prepare_ms": stage_timings.low_prepare_ms(),
                "low_verifier_ms": stage_timings.low_verifier_ms(),
                "acyclic_witness_ms": stage_timings.acyclic_witness_ms(),
                "type_scc_ms": stage_timings.type_scc_ms(),
                "verify_persistent_ir_low_prepare": stage_timings.verify_persistent_ir.to_json(),
                "codegen_low_prepare": stage_timings.codegen.to_json(),
                "optimize": {
                    "opt_level": options.optimize.opt_level.as_str(),
                    "enable_mid_opt": options.optimize.enable_mid_opt,
                    "enable_ownership_opt": options.optimize.enable_ownership_opt,
                    "enable_sscc_elision": options.optimize.enable_sscc_elision,
                    "sscc_elision_mode": options.optimize.effective_sscc_elision_mode().as_cli_value(),
                    "skip_low_verifier": options.optimize.skip_low_verifier,
                },
                "runtime": {
                    "cycle_collector": options.runtime.cycle_collector.as_cli_value(),
                    "br_live_root_filter": options.runtime.br_live_root_filter,
                    "allocator": options.runtime.allocator.as_cli_value(),
                    "compact_list": options.runtime.compact_list,
                    "inline_list_release": options.runtime.inline_list_release,
                    "sscc_compress_scc": options.runtime.sscc_compress_scc,
                    "sscc_compress_fvs": options.runtime.sscc_compress_fvs,
                    "gc_adj_mode": options.runtime.gc_adj_mode.as_cli_value(),
                    "sscc_major_budget": options.runtime.sscc_major_budget.as_cli_value(),
                    "sscc_major_fixed_interval": options.runtime.sscc_major_fixed_interval,
                    "sscc_minor_backoff": options.runtime.sscc_minor_backoff,
                    "gc_budget_objects": options.runtime.gc_budget_objects,
                    "gc_budget_bytes": options.runtime.gc_budget_bytes,
                    "sscc_total_alloc_backstop_bytes": options.runtime.sscc_total_alloc_backstop_bytes,
                    "sscc_diag_cycles": options.runtime.sscc_diag_cycles,
                    "sscc_unsafe_hazard": options.runtime.sscc_unsafe_hazard.map(|h| h.as_cli_value()),
                    "sscc_hazard_shadow": options.sscc_hazard_shadow,
                    "runtime_counters_json": matches!(
                        options.runtime_counters,
                        talqor::RuntimeCountersOutput::Json
                    ),
                },
                "llvm": {
                    "opt_level": options.llvm.opt_level.as_flag().trim_start_matches('-'),
                    "cpu": options.llvm.cpu.as_cli_value(),
                    "fast_math": options.llvm.fast_math,
                    "lto": options.llvm.lto.as_cli_value(),
                    "pgo_generate": options.llvm.pgo_generate.clone(),
                    "pgo_use": options.llvm.pgo_use.clone(),
                },
                "link": {
                    "driver": link_evidence.driver,
                    "args": link_evidence.args,
                    "runtime_artifact": link_evidence.runtime_artifact.display().to_string(),
                    "runtime_artifact_sha256": link_evidence.runtime_artifact_sha256,
                    "runtime_manifest": link_evidence.runtime_manifest.map(|path| path.display().to_string()),
                },
                "talqor_profile": {
                    "generate": options.talqor_profile_generate.clone(),
                    "use": options.talqor_profile_use.clone(),
                },
            })
        );
    }

    // Clean up object file
    let _ = fs::remove_file(&obj_path);

    println!("compiled: {}", exe_path.display());
}

fn build_usage() -> &'static str {
    "usage: talqor build <file.tq> [-o output] [--backend=cranelift|llvm] [-O0|-O1|-O2] [--dump-mir] [--dump-mir-after-each-pass] [--timings] [--mir-stats|--mir-stats-json] [--runtime-counters-json] [--cycle-collector=br-fixed|br-adaptive|sscc] [--allocator=system|slab] [--no-compact-list] [--no-inline-list-release] [--no-layer1] [--no-mid-opt] [--no-ownership-opt] [--no-layer2] [--no-sscc-elision] [--sscc-elision=full|type-scc-leaf-fresh|type-scc-leaf|type-scc|none] [--sscc-compress-scc] [--sscc-compress-fvs] [--sscc-adj=legacy|csr] [--sscc-diag-cycles] [--talqor-profile-generate[=path]] [--talqor-profile-use=<path>] [--no-scalar-ssa] [--no-inlining] [--no-ip-specialization] [--no-runtime-intrinsics] [--no-sroa] [--no-bounds] [--no-container-fusion] [--no-string-builder] [--llvm-opt=O2|O3] [--cpu=generic|native|...] [--fast-math] [--lto|--thinlto] [--pgo-generate[=path]] [--pgo-use=<profdata>] [--build-report-json]"
}

fn llvm_build_label(backend: Backend, options: &talqor::CompilationOptions) -> String {
    if backend != Backend::Llvm {
        return String::new();
    }
    format!(
        " | llvm opt={} cpu={} fast_math={} lto={} pgo_generate={} pgo_use={}",
        options.llvm.opt_level.as_flag().trim_start_matches('-'),
        options.llvm.cpu.as_cli_value(),
        options.llvm.fast_math,
        options.llvm.lto.as_cli_value(),
        options.llvm.pgo_generate.as_deref().unwrap_or("off"),
        options.llvm.pgo_use.as_deref().unwrap_or("off"),
    )
}

fn apply_compile_flag(arg: &str, options: &mut talqor::CompilationOptions) -> bool {
    if let Some(value) = arg.strip_prefix("--cycle-collector=") {
        options.runtime.cycle_collector = match talqor::CycleCollectorMode::from_cli_value(value) {
            Some(mode) => mode,
            None => {
                eprintln!(
                    "error: unknown --cycle-collector '{}' (expected br-fixed|br-adaptive|sscc|sscc-alloc-reg)",
                    value
                );
                process::exit(1);
            }
        };
        return true;
    }

    if let Some(value) = arg.strip_prefix("--sscc-unsafe-hazard=") {
        let lower = value.trim().to_ascii_lowercase();
        options.runtime.sscc_unsafe_hazard = if lower == "none" || lower == "off" {
            None
        } else {
            match talqor::SsccUnsafeHazard::from_cli_value(value) {
                Some(hazard) => Some(hazard),
                None => {
                    eprintln!(
                        "error: unknown --sscc-unsafe-hazard '{}' (expected none|rc1|no-self-check)",
                        value
                    );
                    process::exit(1);
                }
            }
        };
        return true;
    }

    if let Some(value) = arg.strip_prefix("--allocator=") {
        options.runtime.allocator = match talqor::AllocatorMode::from_cli_value(value) {
            Some(mode) => mode,
            None => {
                eprintln!(
                    "error: unknown --allocator '{}' (expected system|slab)",
                    value
                );
                process::exit(1);
            }
        };
        return true;
    }

    if let Some(value) = arg.strip_prefix("--llvm-opt=") {
        options.llvm.opt_level = match value {
            "O2" => talqor::LlvmOptLevel::O2,
            "O3" => talqor::LlvmOptLevel::O3,
            _ => {
                eprintln!("error: unknown --llvm-opt '{}' (expected O2|O3)", value);
                process::exit(1);
            }
        };
        return true;
    }

    if let Some(value) = arg.strip_prefix("--cpu=") {
        options.llvm.cpu = match value {
            "generic" => talqor::LlvmCpuTarget::Generic,
            "native" => talqor::LlvmCpuTarget::Native,
            other => talqor::LlvmCpuTarget::Named(other.to_string()),
        };
        return true;
    }

    if let Some(value) = arg.strip_prefix("--pgo-generate=") {
        options.llvm.pgo_generate = Some(value.to_string());
        return true;
    }

    if let Some(value) = arg.strip_prefix("--pgo-use=") {
        options.llvm.pgo_use = Some(value.to_string());
        return true;
    }

    if let Some(value) = arg.strip_prefix("--talqor-profile-generate=") {
        options.talqor_profile_generate = Some(value.to_string());
        return true;
    }

    if let Some(value) = arg.strip_prefix("--talqor-profile-use=") {
        options.talqor_profile_use = Some(value.to_string());
        return true;
    }

    if let Some(value) = arg.strip_prefix("--sscc-adj=") {
        options.runtime.gc_adj_mode = match talqor::GcAdjMode::from_cli_value(value) {
            Some(mode) => mode,
            None => {
                eprintln!(
                    "error: unknown --sscc-adj '{}' (expected legacy|csr)",
                    value
                );
                process::exit(1);
            }
        };
        return true;
    }

    if let Some(value) = arg.strip_prefix("--sscc-major-budget=") {
        options.runtime.sscc_major_budget = match talqor::SsccMajorBudgetMode::from_cli_value(value) {
            Some(mode) => mode,
            None => {
                eprintln!(
                    "error: unknown --sscc-major-budget '{}' (expected coupled|decoupled|fixed|anti-inversion)",
                    value
                );
                process::exit(1);
            }
        };
        return true;
    }

    if let Some(value) = arg.strip_prefix("--sscc-major-fixed-interval=") {
        options.runtime.sscc_major_fixed_interval = match value.parse::<u64>() {
            Ok(n) => n,
            Err(_) => {
                eprintln!(
                    "error: invalid --sscc-major-fixed-interval '{}' (expected non-negative integer)",
                    value
                );
                process::exit(1);
            }
        };
        return true;
    }

    if let Some(value) = arg.strip_prefix("--gc-budget-objects=") {
        options.runtime.gc_budget_objects = match value.parse::<u64>() {
            Ok(n) => n,
            Err(_) => {
                eprintln!(
                    "error: invalid --gc-budget-objects '{}' (expected non-negative integer)",
                    value
                );
                process::exit(1);
            }
        };
        return true;
    }

    if let Some(value) = arg.strip_prefix("--gc-budget-bytes=") {
        options.runtime.gc_budget_bytes = match value.parse::<u64>() {
            Ok(n) => n,
            Err(_) => {
                eprintln!(
                    "error: invalid --gc-budget-bytes '{}' (expected non-negative integer)",
                    value
                );
                process::exit(1);
            }
        };
        return true;
    }

    if let Some(value) = arg.strip_prefix("--sscc-total-alloc-backstop=") {
        options.runtime.sscc_total_alloc_backstop_bytes =
            match talqor::runtime::parse_byte_size_spec(value) {
                Some(n) => n,
                None => {
                    eprintln!(
                        "error: invalid --sscc-total-alloc-backstop '{}' (expected non-negative byte count or KiB/MiB/GiB suffix)",
                        value
                    );
                    process::exit(1);
                }
            };
        return true;
    }

    if let Some(value) = arg.strip_prefix("--sscc-cascade=") {
        options.runtime.sscc_cascade = match talqor::SsccCascadeMode::from_cli_value(value) {
            Some(mode) => mode,
            None => {
                eprintln!(
                    "error: unknown --sscc-cascade '{}' (expected dirty-seed|full-drain|wide-dirty-seed|narrow-casc)",
                    value
                );
                process::exit(1);
            }
        };
        return true;
    }

    if let Some(value) = arg.strip_prefix("--sscc-elision=") {
        let mode = match talqor::SsccElisionMode::from_cli_value(value) {
            Some(mode) => mode,
            None => {
                eprintln!(
                    "error: unknown --sscc-elision '{}' (expected full|type-local-ownership|type-scc-leaf-fresh|type-scc-leaf|type-scc|none)",
                    value
                );
                process::exit(1);
            }
        };
        options.optimize.sscc_elision_mode = mode;
        options.optimize.enable_sscc_elision = mode.is_enabled();
        return true;
    }

    if let Some(value) = arg.strip_prefix("--sscc-tcb-audit-json=") {
        options.sscc_tcb_audit_json = Some(value.to_string());
        return true;
    }

    if let Some(value) = arg.strip_prefix("--sscc-site-profile=") {
        options.sscc_site_profile = Some(value.to_string());
        return true;
    }

    match arg {
        "-O0" => {
            options.optimize.opt_level = talqor::OptLevel::O0;
            true
        }
        "-O1" => {
            options.optimize.opt_level = talqor::OptLevel::O1;
            true
        }
        "-O2" => {
            options.optimize.opt_level = talqor::OptLevel::O2;
            true
        }
        "--dump-mir" => {
            if !options.optimize.dump.after_each_pass {
                options.optimize.dump = talqor::MirDumpConfig::before_and_after();
            } else {
                options.optimize.dump.before_optimization = true;
                options.optimize.dump.after_optimization = true;
            }
            true
        }
        "--dump-mir-after-each-pass" => {
            options.optimize.dump = talqor::MirDumpConfig::with_pass_dumps();
            true
        }
        "--timings" => {
            options.print_timings = true;
            true
        }
        "--mir-stats" => {
            options.mir_stats = talqor::MirStatsOutput::Text;
            true
        }
        "--mir-stats-json" => {
            options.mir_stats = talqor::MirStatsOutput::Json;
            true
        }
        "--runtime-counters-json" => {
            options.runtime_counters = talqor::RuntimeCountersOutput::Json;
            true
        }
        "--no-compact-list" => {
            options.runtime.compact_list = false;
            true
        }
        "--no-inline-list-release" => {
            options.runtime.inline_list_release = false;
            true
        }
        "--no-layer1" => {
            options.runtime.allocator = talqor::AllocatorMode::System;
            options.runtime.compact_list = false;
            options.runtime.inline_list_release = false;
            true
        }
        "--no-mid-opt" => {
            options.optimize.enable_mid_opt = false;
            true
        }
        "--no-ownership-opt" => {
            options.optimize.enable_ownership_opt = false;
            true
        }
        "--no-layer2" => {
            options.optimize.enable_mid_opt = false;
            options.optimize.enable_ownership_opt = false;
            true
        }
        "--no-sscc-elision" => {
            options.optimize.sscc_elision_mode = talqor::SsccElisionMode::Off;
            options.optimize.enable_sscc_elision = false;
            true
        }
        "--br-live-root-filter" => {
            options.runtime.br_live_root_filter = true;
            true
        }
        "--sscc-compress-scc" => {
            options.runtime.sscc_compress_scc = true;
            true
        }
        "--sscc-compress-fvs" => {
            options.runtime.sscc_compress_fvs = true;
            true
        }
        "--sscc-minor-backoff" => {
            options.runtime.sscc_minor_backoff = true;
            true
        }
        "--sscc-diag-cycles" => {
            options.runtime.sscc_diag_cycles = true;
            true
        }
        "--sscc-hazard-shadow" => {
            options.sscc_hazard_shadow = true;
            true
        }
        "--no-low-verifier" => {
            options.optimize.skip_low_verifier = true;
            true
        }
        "--no-scalar-ssa" => {
            // Deprecated no-op: legacy ScalarSsaOptimizationPass was removed in Milestone 3D.
            options.optimize.enable_scalar_ssa = false;
            true
        }
        "--no-inlining" => {
            options.optimize.enable_inlining = false;
            true
        }
        "--no-ip-specialization" => {
            options.optimize.enable_ip_specialization = false;
            true
        }
        "--no-runtime-intrinsics" => {
            options.optimize.enable_runtime_intrinsics = false;
            true
        }
        "--no-sroa" => {
            options.optimize.enable_sroa = false;
            true
        }
        "--no-bounds" => {
            options.optimize.enable_bounds = false;
            true
        }
        "--no-container-fusion" => {
            options.optimize.enable_container_fusion = false;
            true
        }
        "--no-string-builder" => {
            options.optimize.enable_string_builder = false;
            true
        }
        "--fast-math" => {
            options.llvm.fast_math = true;
            true
        }
        "--lto" => {
            options.llvm.lto = talqor::LlvmLtoMode::Fat;
            true
        }
        "--thinlto" => {
            options.llvm.lto = talqor::LlvmLtoMode::Thin;
            true
        }
        "--no-lto" => {
            options.llvm.lto = talqor::LlvmLtoMode::Off;
            true
        }
        "--pgo-generate" => {
            options.llvm.pgo_generate = Some(String::new());
            true
        }
        "--talqor-profile-generate" => {
            options.talqor_profile_generate = Some("target/talqor-profile.json".to_string());
            true
        }
        _ => false,
    }
}

#[derive(Debug, serde::Deserialize)]
struct RuntimeLtoManifest {
    format_version: u32,
    artifact_kind: String,
    artifact_sha256: String,
    target: String,
    rustc_version: String,
    rustc_llvm_version: String,
    rustflags: Vec<String>,
    cargo_lock_sha256: String,
}

#[derive(Debug)]
struct RuntimeArtifact {
    path: PathBuf,
    sha256: String,
    manifest_path: Option<PathBuf>,
}

#[derive(Debug)]
struct LinkEvidence {
    driver: String,
    args: Vec<String>,
    runtime_artifact: PathBuf,
    runtime_artifact_sha256: String,
    runtime_manifest: Option<PathBuf>,
}

fn sha256_file(path: &Path) -> Result<String, String> {
    let bytes = fs::read(path)
        .map_err(|error| format!("cannot read '{}' for hashing: {}", path.display(), error))?;
    Ok(format!("{:x}", Sha256::digest(bytes)))
}

fn thinlto_manifest_path(archive: &Path) -> Result<PathBuf, String> {
    let stem = archive
        .file_stem()
        .and_then(|stem| stem.to_str())
        .ok_or_else(|| {
            format!(
                "runtime archive has no UTF-8 file stem: {}",
                archive.display()
            )
        })?;
    Ok(archive.with_file_name(format!("{}.manifest.json", stem)))
}

fn validate_thinlto_runtime(archive: PathBuf) -> Result<RuntimeArtifact, String> {
    if !archive.is_file() {
        return Err(format!(
            "ThinLTO runtime artifact does not exist: {}",
            archive.display()
        ));
    }
    let manifest_path = thinlto_manifest_path(&archive)?;
    let manifest_bytes = fs::read(&manifest_path).map_err(|error| {
        format!(
            "ThinLTO runtime manifest is required beside the artifact: {} ({})\n\
             build it with crates/talqor-rt/build-thinlto.ps1",
            manifest_path.display(),
            error
        )
    })?;
    let manifest_json = manifest_bytes
        .strip_prefix(&[0xef, 0xbb, 0xbf])
        .unwrap_or(&manifest_bytes);
    let manifest: RuntimeLtoManifest = serde_json::from_slice(manifest_json)
        .map_err(|error| format!("invalid ThinLTO runtime manifest: {}", error))?;
    if manifest.format_version != 1 || manifest.artifact_kind != "rust-linker-plugin-thinlto" {
        return Err(format!(
            "unsupported ThinLTO runtime manifest in '{}': format_version={}, artifact_kind='{}'",
            manifest_path.display(),
            manifest.format_version,
            manifest.artifact_kind
        ));
    }
    if !manifest
        .rustflags
        .iter()
        .any(|flag| flag == "-Clinker-plugin-lto")
    {
        return Err(format!(
            "ThinLTO runtime manifest '{}' lacks target/compiler/linker-plugin provenance",
            manifest_path.display()
        ));
    }
    let (active_target, active_rustc, active_llvm) = active_rustc_identity()?;
    if manifest.target != active_target
        || manifest.rustc_version != active_rustc
        || manifest.rustc_llvm_version != active_llvm
    {
        return Err(format!(
            "ThinLTO runtime toolchain mismatch in '{}': artifact target/rustc/LLVM is '{}/{}/{}', active toolchain is '{}/{}/{}'",
            manifest_path.display(),
            manifest.target,
            manifest.rustc_version,
            manifest.rustc_llvm_version,
            active_target,
            active_rustc,
            active_llvm
        ));
    }
    let compiler_lock_sha256 = format!(
        "{:x}",
        Sha256::digest(include_bytes!("../../../Cargo.lock"))
    );
    if !manifest
        .cargo_lock_sha256
        .eq_ignore_ascii_case(&compiler_lock_sha256)
    {
        return Err(format!(
            "ThinLTO runtime Cargo.lock mismatch in '{}': artifact {}, compiler {}",
            manifest_path.display(),
            manifest.cargo_lock_sha256,
            compiler_lock_sha256
        ));
    }
    let sha256 = sha256_file(&archive)?;
    if !sha256.eq_ignore_ascii_case(manifest.artifact_sha256.trim()) {
        return Err(format!(
            "ThinLTO runtime hash mismatch for '{}': manifest {}, actual {}",
            archive.display(),
            manifest.artifact_sha256,
            sha256
        ));
    }
    Ok(RuntimeArtifact {
        path: archive,
        sha256,
        manifest_path: Some(manifest_path),
    })
}

/// Find the ordinary talqor-rt static library. This path deliberately never
/// accepts the ThinLTO artifact, preserving the Cranelift/default build ABI.
fn find_runtime_lib(record_hash: bool) -> Result<RuntimeArtifact, String> {
    // The runtime library is built alongside the compiler.
    // Look in the same directory as the current executable.
    let exe_dir = env::current_exe()
        .map_err(|e| format!("cannot find current exe: {}", e))?
        .parent()
        .ok_or("cannot find exe directory")?
        .to_path_buf();

    // Check for the library in common locations
    let candidates = [
        exe_dir.join("talqor_rt.lib"),  // Windows MSVC
        exe_dir.join("libtalqor_rt.a"), // Unix / MinGW
        exe_dir.join("../lib/talqor_rt.lib"),
        exe_dir.join("../lib/libtalqor_rt.a"),
    ];

    for path in &candidates {
        if path.exists() {
            return Ok(RuntimeArtifact {
                path: path.clone(),
                sha256: if record_hash {
                    sha256_file(path)?
                } else {
                    String::new()
                },
                manifest_path: None,
            });
        }
    }

    // Also check deps directory
    let deps_dir = exe_dir.join("deps");
    if deps_dir.exists() {
        if let Ok(entries) = std::fs::read_dir(&deps_dir) {
            for entry in entries.flatten() {
                let name = entry.file_name();
                let name_str = name.to_string_lossy();
                if name_str.starts_with("talqor_rt")
                    && !name_str.contains("thinlto")
                    && (name_str.ends_with(".lib") || name_str.ends_with(".a"))
                {
                    let path = entry.path();
                    return Ok(RuntimeArtifact {
                        sha256: if record_hash {
                            sha256_file(&path)?
                        } else {
                            String::new()
                        },
                        path,
                        manifest_path: None,
                    });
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

/// Find a manifest-verified runtime archive containing Rust linker-plugin
/// bitcode. `--thinlto` must not silently fall back to the ordinary staticlib.
fn find_thinlto_runtime_lib() -> Result<RuntimeArtifact, String> {
    if let Some(explicit) = env::var_os("TALQOR_RT_THINLTO") {
        return validate_thinlto_runtime(PathBuf::from(explicit));
    }

    let exe_dir = env::current_exe()
        .map_err(|error| format!("cannot find current exe: {}", error))?
        .parent()
        .ok_or("cannot find exe directory")?
        .to_path_buf();
    let candidates = [
        exe_dir.join("talqor_rt_thinlto.lib"),
        exe_dir.join("libtalqor_rt_thinlto.a"),
        exe_dir.join("../lib/talqor_rt_thinlto.lib"),
        exe_dir.join("../lib/libtalqor_rt_thinlto.a"),
    ];
    for candidate in candidates {
        if candidate.is_file() {
            return validate_thinlto_runtime(candidate);
        }
    }

    Err(format!(
        "--thinlto requires a bitcode runtime artifact; no talqor_rt_thinlto archive was found beside '{}'\n\
         build one with crates/talqor-rt/build-thinlto.ps1, then set TALQOR_RT_THINLTO to its exact path",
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
    let lib_dir = PathBuf::from(
        lines
            .next()
            .ok_or("python probe did not return a libs dir")?,
    );
    let lib_name = lines
        .next()
        .ok_or("python probe did not return an import-lib name")?;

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

fn find_llvm_profile_runtime() -> Result<PathBuf, String> {
    let mut roots = Vec::<PathBuf>::new();
    if let Some(prefix) = option_env!("TALQOR_LLVM_PREFIX") {
        roots.push(PathBuf::from(prefix));
    }
    if let Ok(prefix) = env::var("TALQOR_LLVM_PREFIX") {
        roots.push(PathBuf::from(prefix));
    }
    if let Some(path_var) = env::var_os("PATH") {
        for dir in env::split_paths(&path_var) {
            let clang = if cfg!(windows) {
                dir.join("clang.exe")
            } else {
                dir.join("clang")
            };
            if clang.exists() {
                if let Some(root) = dir.parent() {
                    roots.push(root.to_path_buf());
                }
            }
        }
    }

    let lib_name = if cfg!(windows) {
        "clang_rt.profile-x86_64.lib"
    } else {
        "libclang_rt.profile-x86_64.a"
    };
    for root in roots {
        let clang_lib = root.join("lib").join("clang");
        if !clang_lib.exists() {
            continue;
        }
        if let Ok(versions) = fs::read_dir(&clang_lib) {
            for version in versions.flatten() {
                let candidate = if cfg!(windows) {
                    version.path().join("lib").join("windows").join(lib_name)
                } else {
                    version.path().join("lib").join("linux").join(lib_name)
                };
                if candidate.exists() {
                    return Ok(candidate);
                }
            }
        }
    }

    Err("cannot find LLVM profile runtime library for --pgo-generate".to_string())
}

fn active_rustc_identity() -> Result<(String, String, String), String> {
    let output = process::Command::new("rustc")
        .arg("-vV")
        .output()
        .map_err(|error| format!("cannot run rustc -vV: {}", error))?;
    if !output.status.success() {
        return Err(format!(
            "rustc -vV failed: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    let stdout = String::from_utf8_lossy(&output.stdout);
    let version = stdout
        .lines()
        .next()
        .map(str::to_owned)
        .ok_or_else(|| "rustc -vV did not report a version".to_string())?;
    let host = stdout
        .lines()
        .find_map(|line| line.strip_prefix("host: ").map(str::to_owned))
        .ok_or_else(|| "rustc -vV did not report a host triple".to_string())?;
    let llvm = stdout
        .lines()
        .find_map(|line| line.strip_prefix("LLVM version: ").map(str::to_owned))
        .ok_or_else(|| "rustc -vV did not report an LLVM version".to_string())?;
    Ok((host, version, llvm))
}

/// Use the LLD shipped with the active Rust toolchain so linker-plugin bitcode
/// is consumed by an LLVM version compatible with the Rust runtime artifact.
fn find_rust_lld_linker() -> Result<PathBuf, String> {
    if let Ok(override_path) = env::var("TALQOR_LLD_PATH") {
        let p = PathBuf::from(override_path);
        if p.is_file() {
            return Ok(p);
        }
    }
    let output = process::Command::new("rustc")
        .args(["--print", "sysroot"])
        .output()
        .map_err(|error| format!("cannot run rustc --print sysroot: {}", error))?;
    if !output.status.success() {
        return Err(format!(
            "rustc --print sysroot failed: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    let sysroot = PathBuf::from(String::from_utf8_lossy(&output.stdout).trim());
    let (host, _, _) = active_rustc_identity()?;
    let bin_dir = sysroot.join("lib").join("rustlib").join(host).join("bin");
    let candidate = if cfg!(windows) {
        bin_dir.join("rust-lld.exe")
    } else {
        let gcc_ld = bin_dir.join("gcc-ld").join("ld.lld");
        if gcc_ld.is_file() {
            gcc_ld
        } else {
            bin_dir.join("rust-lld")
        }
    };
    if candidate.is_file() {
        Ok(candidate)
    } else {
        Err(format!(
            "the active Rust toolchain has no compatible LLD driver at '{}'; refusing to link ThinLTO bitcode with an unknown LLVM version",
            candidate.display()
        ))
    }
}

fn aot_wrapper_source(options: &talqor::CompilationOptions) -> String {
    let cc = options.runtime.cycle_collector.as_abi_i64();
    let alloc = options.runtime.allocator.as_abi_i64();
    let compact = options.runtime.compact_list_abi_i64();
    let sscc_compress = options.runtime.sscc_compress_scc_abi_i64();
    let sscc_diag = options.runtime.sscc_diag_cycles_abi_i64();
    let sscc_fvs = options.runtime.sscc_compress_fvs_abi_i64();
    let gc_adj = options.runtime.gc_adj_mode_abi_i64();
    let sscc_major_budget = options.runtime.sscc_major_budget_abi_i64();
    let sscc_major_fixed = options.runtime.sscc_major_fixed_interval_abi_i64();
    let sscc_minor_backoff = options.runtime.sscc_minor_backoff_abi_i64();
    let gc_budget_objects = options.runtime.gc_budget_objects_abi_i64();
    let gc_budget_bytes = options.runtime.gc_budget_bytes_abi_i64();
    let sscc_total_alloc_backstop = options.runtime.sscc_total_alloc_backstop_bytes_abi_i64();
    let sscc_cascade = options.runtime.sscc_cascade_abi_i64();
    let sscc_unsafe_hazard = options.runtime.sscc_unsafe_hazard_abi_i64();
    let site_profile_decl = if options.sscc_site_profile.is_some() {
        "    fn talqor_sscc_site_profile_dump(default_path_ptr: i64, default_path_len: i64);\n"
    } else {
        ""
    };
    let site_profile_call = if let Some(ref prof_path) = options.sscc_site_profile {
        let escaped = format!("{:?}", prof_path);
        format!(
            "        let __sp: &str = {escaped};\n\
             \x20       talqor_sscc_site_profile_dump(__sp.as_ptr() as i64, __sp.len() as i64);\n"
        )
    } else {
        String::new()
    };
    if matches!(options.runtime_counters, talqor::RuntimeCountersOutput::Json) {
        format!(
            "extern \"C\" {{\n\
             \x20   fn talqor_rt_configure(cycle_collector: i64, allocator: i64, compact_list: i64);\n\
             \x20   fn talqor_rt_configure_sscc(compress_scc: i64, diag_cycles: i64);\n\
             \x20   fn talqor_rt_configure_sscc_ext(compress_fvs: i64, adj_mode: i64);\n\
             \x20   fn talqor_rt_configure_sscc_schedule(major_budget_mode: i64, fixed_alloc_interval: i64, minor_backoff: i64);\n\
             \x20   fn talqor_rt_configure_gc_budget(budget_objects: i64, budget_bytes: i64, sscc_cascade_mode: i64);\n\
             \x20   fn talqor_rt_configure_sscc_total_alloc_backstop(backstop_bytes: i64);\n\
             \x20   fn talqor_rt_configure_sscc_hazard(unsafe_hazard: i64);\n\
             \x20   fn talqor_rt_apply_env_overrides();\n\
             \x20   fn talqor_rt_finalize();\n\
             \x20   fn talqor_runtime_counters_reset();\n\
             \x20   fn talqor_runtime_counters_enable(enabled: i64);\n\
             \x20   fn talqor_runtime_counters_print_json();\n\
             {site_profile_decl}\
             \x20   fn __talqor_main();\n\
             }}\n\
             fn main() {{\n\
             \x20   unsafe {{\n\
             \x20       talqor_rt_configure({cc}, {alloc}, {compact});\n\
             \x20       talqor_rt_configure_sscc({sscc_compress}, {sscc_diag});\n\
             \x20       talqor_rt_configure_sscc_ext({sscc_fvs}, {gc_adj});\n\
             \x20       talqor_rt_configure_sscc_schedule({sscc_major_budget}, {sscc_major_fixed}, {sscc_minor_backoff});\n\
             \x20       talqor_rt_configure_gc_budget({gc_budget_objects}, {gc_budget_bytes}, {sscc_cascade});\n\
             \x20       talqor_rt_configure_sscc_total_alloc_backstop({sscc_total_alloc_backstop});\n\
             \x20       talqor_rt_configure_sscc_hazard({sscc_unsafe_hazard});\n\
             \x20       talqor_rt_apply_env_overrides();\n\
             \x20       talqor_runtime_counters_reset();\n\
             \x20       talqor_runtime_counters_enable(1);\n\
             \x20       __talqor_main();\n\
             {site_profile_call}\
             \x20       talqor_rt_finalize();\n\
             \x20       talqor_runtime_counters_enable(0);\n\
             \x20       talqor_runtime_counters_print_json();\n\
             \x20   }}\n\
             }}\n"
        )
    } else {
        format!(
            "extern \"C\" {{\n\
             \x20   fn talqor_rt_configure(cycle_collector: i64, allocator: i64, compact_list: i64);\n\
             \x20   fn talqor_rt_configure_sscc(compress_scc: i64, diag_cycles: i64);\n\
             \x20   fn talqor_rt_configure_sscc_ext(compress_fvs: i64, adj_mode: i64);\n\
             \x20   fn talqor_rt_configure_sscc_schedule(major_budget_mode: i64, fixed_alloc_interval: i64, minor_backoff: i64);\n\
             \x20   fn talqor_rt_configure_gc_budget(budget_objects: i64, budget_bytes: i64, sscc_cascade_mode: i64);\n\
             \x20   fn talqor_rt_configure_sscc_total_alloc_backstop(backstop_bytes: i64);\n\
             \x20   fn talqor_rt_configure_sscc_hazard(unsafe_hazard: i64);\n\
             \x20   fn talqor_rt_apply_env_overrides();\n\
             \x20   fn talqor_rt_finalize();\n\
             {site_profile_decl}\
             \x20   fn __talqor_main();\n\
             }}\n\
             fn main() {{\n\
             \x20   unsafe {{\n\
             \x20       talqor_rt_configure({cc}, {alloc}, {compact});\n\
             \x20       talqor_rt_configure_sscc({sscc_compress}, {sscc_diag});\n\
             \x20       talqor_rt_configure_sscc_ext({sscc_fvs}, {gc_adj});\n\
             \x20       talqor_rt_configure_sscc_schedule({sscc_major_budget}, {sscc_major_fixed}, {sscc_minor_backoff});\n\
             \x20       talqor_rt_configure_gc_budget({gc_budget_objects}, {gc_budget_bytes}, {sscc_cascade});\n\
             \x20       talqor_rt_configure_sscc_total_alloc_backstop({sscc_total_alloc_backstop});\n\
             \x20       talqor_rt_configure_sscc_hazard({sscc_unsafe_hazard});\n\
             \x20       talqor_rt_apply_env_overrides();\n\
             \x20       __talqor_main();\n\
             {site_profile_call}\
             \x20       talqor_rt_finalize();\n\
             \x20   }}\n\
             }}\n"
        )
    }
}

/// Link an object file into a native executable using the system linker.
fn link_executable(
    obj_path: &Path,
    exe_path: &Path,
    backend: Backend,
    options: &talqor::CompilationOptions,
    record_evidence: bool,
) -> Result<LinkEvidence, String> {
    let rt_lib = if backend == Backend::Llvm && options.llvm.lto == talqor::LlvmLtoMode::Thin {
        find_thinlto_runtime_lib()?
    } else {
        find_runtime_lib(record_evidence)?
    };
    #[cfg(feature = "python")]
    let python_lib = Some(find_python_import_lib()?);
    #[cfg(not(feature = "python"))]
    let python_lib: Option<PathBuf> = None;

    // Write a minimal Rust wrapper that configures the runtime and calls into
    // the Talqor object file (`__talqor_main`).
    let wrapper_path = obj_path.with_extension("rs");
    std::fs::write(&wrapper_path, aot_wrapper_source(options))
        .map_err(|e| format!("write wrapper: {}", e))?;

    // Use rustc as the linker driver — it knows how to find MSVC/gcc
    let mut cmd = process::Command::new("rustc");
    cmd.arg("--edition=2021")
        .arg("--crate-type=bin")
        .arg("-C")
        .arg("opt-level=2")
        .arg(&wrapper_path)
        .arg("-o")
        .arg(exe_path)
        .arg("-C")
        .arg(format!("link-arg={}", obj_path.display()))
        .arg("-C")
        .arg(format!("link-arg={}", rt_lib.path.display()));

    if backend == Backend::Llvm {
        match options.llvm.lto {
            talqor::LlvmLtoMode::Off => {}
            talqor::LlvmLtoMode::Fat => {
                if cfg!(windows) {
                    cmd.arg("-C").arg("linker=lld-link");
                } else {
                    cmd.arg("-C").arg("linker=clang");
                    cmd.arg("-C").arg("link-arg=-fuse-ld=lld");
                }
            }
            talqor::LlvmLtoMode::Thin => {
                if cfg!(windows) {
                    cmd.arg("-C")
                        .arg(format!("linker={}", find_rust_lld_linker()?.display()))
                        .arg("-C")
                        .arg("link-arg=/opt:lldlto=2");
                } else {
                    let clang = env::var("TALQOR_CLANG_DRIVER").unwrap_or_else(|_| {
                        ["clang-18", "clang", "cc"]
                            .into_iter()
                            .find(|c| process::Command::new(c).arg("--version").output().is_ok())
                            .unwrap_or("clang-18")
                            .to_string()
                    });
                    cmd.arg("-C")
                        .arg(format!("linker={clang}"))
                        .arg("-C")
                        .arg(format!(
                            "link-arg=--ld-path={}",
                            find_rust_lld_linker()?.display()
                        ))
                        .arg("-C")
                        .arg("link-arg=-Wl,--lto-O2");
                }
            }
        }
    }

    if let Some(py_lib) = python_lib {
        cmd.arg("-C").arg(format!("link-arg={}", py_lib.display()));
    }
    if backend == Backend::Llvm && options.llvm.pgo_generate.is_some() {
        let profile_runtime = find_llvm_profile_runtime()?;
        cmd.arg("-C")
            .arg(format!("link-arg={}", profile_runtime.display()));
    }

    let driver = cmd.get_program().to_string_lossy().into_owned();
    let args = cmd
        .get_args()
        .map(|arg| arg.to_string_lossy().into_owned())
        .collect::<Vec<_>>();
    let result = cmd.output();

    let _ = std::fs::remove_file(&wrapper_path);

    match result {
        Ok(output) if output.status.success() => Ok(LinkEvidence {
            driver,
            args,
            runtime_artifact: rt_lib.path,
            runtime_artifact_sha256: rt_lib.sha256,
            runtime_manifest: rt_lib.manifest_path,
        }),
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

#[cfg(test)]
mod runtime_lto_tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    fn temp_dir(label: &str) -> PathBuf {
        let nonce = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("clock")
            .as_nanos();
        let dir = env::temp_dir().join(format!("talqor-{label}-{}-{nonce}", process::id()));
        fs::create_dir_all(&dir).expect("create temp dir");
        dir
    }

    fn write_manifest(archive: &Path, hash: &str) {
        let path = thinlto_manifest_path(archive).expect("manifest path");
        let (target, rustc, llvm) = active_rustc_identity().expect("rustc identity");
        let lock_hash = format!(
            "{:x}",
            Sha256::digest(include_bytes!("../../../Cargo.lock"))
        );
        let manifest = serde_json::json!({
            "format_version": 1,
            "artifact_kind": "rust-linker-plugin-thinlto",
            "artifact_sha256": hash,
            "target": target,
            "rustc_version": rustc,
            "rustc_llvm_version": llvm,
            "rustflags": ["-Clinker-plugin-lto", "-Cembed-bitcode=yes"],
            "cargo_lock_sha256": lock_hash
        });
        fs::write(path, serde_json::to_vec(&manifest).expect("json")).expect("write manifest");
    }

    #[test]
    fn thinlto_runtime_requires_manifest() {
        let dir = temp_dir("thinlto-no-manifest");
        let archive = dir.join("talqor_rt_thinlto.lib");
        fs::write(&archive, b"bitcode-probe").expect("write archive");
        let error = validate_thinlto_runtime(archive).expect_err("manifest must be required");
        assert!(error.contains("manifest is required"), "{error}");
        let _ = fs::remove_dir_all(dir);
    }

    #[test]
    fn thinlto_runtime_rejects_hash_mismatch() {
        let dir = temp_dir("thinlto-bad-hash");
        let archive = dir.join("talqor_rt_thinlto.lib");
        fs::write(&archive, b"bitcode-probe").expect("write archive");
        write_manifest(&archive, &"0".repeat(64));
        let error = validate_thinlto_runtime(archive).expect_err("hash must be checked");
        assert!(error.contains("hash mismatch"), "{error}");
        let _ = fs::remove_dir_all(dir);
    }

    #[test]
    fn thinlto_runtime_accepts_matching_manifest() {
        let dir = temp_dir("thinlto-valid");
        let archive = dir.join("talqor_rt_thinlto.lib");
        fs::write(&archive, b"bitcode-probe").expect("write archive");
        let hash = sha256_file(&archive).expect("hash");
        write_manifest(&archive, &hash);
        let artifact = validate_thinlto_runtime(archive.clone()).expect("valid artifact");
        assert_eq!(artifact.path, archive);
        assert_eq!(artifact.sha256, hash);
        assert!(artifact.manifest_path.is_some());
        let _ = fs::remove_dir_all(dir);
    }

    #[test]
    fn thinlto_runtime_rejects_toolchain_mismatch() {
        let dir = temp_dir("thinlto-wrong-toolchain");
        let archive = dir.join("talqor_rt_thinlto.lib");
        fs::write(&archive, b"bitcode-probe").expect("write archive");
        let hash = sha256_file(&archive).expect("hash");
        write_manifest(&archive, &hash);
        let manifest_path = thinlto_manifest_path(&archive).expect("manifest path");
        let mut manifest: serde_json::Value =
            serde_json::from_slice(&fs::read(&manifest_path).expect("read manifest"))
                .expect("parse manifest");
        manifest["rustc_llvm_version"] = serde_json::Value::String("0.0-test".to_string());
        fs::write(
            &manifest_path,
            serde_json::to_vec(&manifest).expect("serialize manifest"),
        )
        .expect("rewrite manifest");
        let error = validate_thinlto_runtime(archive).expect_err("toolchain must match");
        assert!(error.contains("toolchain mismatch"), "{error}");
        let _ = fs::remove_dir_all(dir);
    }

    #[test]
    fn active_rust_toolchain_provides_lld_for_thinlto() {
        let linker = find_rust_lld_linker().expect("rust LLD must be discoverable");
        assert!(linker.is_file());
        assert!(linker.to_string_lossy().contains("rustlib"));
    }

    #[test]
    fn runtime_config_flags_and_aot_wrapper_generation() {
        let mut opts = talqor::CompilationOptions::build_defaults();
        assert_eq!(
            opts.runtime.cycle_collector,
            talqor::CycleCollectorMode::BrFixed
        );
        assert_eq!(opts.runtime.allocator, talqor::AllocatorMode::Slab);
        assert!(opts.runtime.compact_list);
        assert!(opts.runtime.inline_list_release);

        let default_wrapper = aot_wrapper_source(&opts);
        assert!(default_wrapper.contains("talqor_rt_configure(0, 1, 1);"));
        assert!(default_wrapper.contains("talqor_rt_configure_sscc(0, 0);"));
        assert!(default_wrapper.contains("talqor_rt_apply_env_overrides();"));
        assert!(!default_wrapper.contains("talqor_runtime_counters_print_json"));

        assert!(apply_compile_flag("--cycle-collector=br-adaptive", &mut opts));
        assert!(apply_compile_flag("--allocator=system", &mut opts));
        assert!(apply_compile_flag("--no-compact-list", &mut opts));
        assert!(apply_compile_flag("--no-inline-list-release", &mut opts));
        assert!(apply_compile_flag("--runtime-counters-json", &mut opts));

        assert_eq!(
            opts.runtime.cycle_collector,
            talqor::CycleCollectorMode::BrAdaptive
        );
        assert_eq!(opts.runtime.allocator, talqor::AllocatorMode::System);
        assert!(!opts.runtime.compact_list);
        assert!(!opts.runtime.inline_list_release);
        let cg_cfg = opts.codegen_runtime_config();
        assert!(!cg_cfg.inline_arc_fast_paths);
        assert!(!cg_cfg.inline_list_release);

        let counter_wrapper = aot_wrapper_source(&opts);
        assert!(counter_wrapper.contains("talqor_rt_configure(1, 0, 0);"));
        assert!(counter_wrapper.contains("talqor_runtime_counters_reset();"));
        assert!(counter_wrapper.contains("talqor_runtime_counters_enable(1);"));
        assert!(counter_wrapper.contains("talqor_runtime_counters_enable(0);"));
        assert!(counter_wrapper.contains("talqor_runtime_counters_print_json();"));

        let mut layer1_off = talqor::CompilationOptions::run_defaults();
        assert!(apply_compile_flag("--cycle-collector=sscc", &mut layer1_off));
        assert!(apply_compile_flag("--no-layer1", &mut layer1_off));
        assert_eq!(
            layer1_off.runtime.cycle_collector,
            talqor::CycleCollectorMode::Sscc
        );
        assert_eq!(layer1_off.runtime.allocator, talqor::AllocatorMode::System);
        assert!(!layer1_off.runtime.compact_list);
        assert!(!layer1_off.runtime.inline_list_release);
        let layer1_cg = layer1_off.codegen_runtime_config();
        assert!(layer1_cg.inline_arc_fast_paths);
        assert!(!layer1_cg.inline_list_release);
    }

    #[test]
    fn layer2_and_sscc_ablation_flags() {
        let mut opts = talqor::CompilationOptions::build_defaults();
        assert!(opts.optimize.enable_mid_opt);
        assert!(opts.optimize.enable_ownership_opt);
        assert!(opts.optimize.enable_sscc_elision);

        assert!(apply_compile_flag("--no-mid-opt", &mut opts));
        assert!(!opts.optimize.enable_mid_opt);
        assert!(opts.optimize.enable_ownership_opt);
        assert!(opts.optimize.enable_sscc_elision);

        let mut own_off = talqor::CompilationOptions::build_defaults();
        assert!(apply_compile_flag("--no-ownership-opt", &mut own_off));
        assert!(own_off.optimize.enable_mid_opt);
        assert!(!own_off.optimize.enable_ownership_opt);
        assert!(own_off.optimize.enable_sscc_elision);

        let mut layer2_off = talqor::CompilationOptions::run_defaults();
        assert!(apply_compile_flag("--no-layer2", &mut layer2_off));
        assert!(!layer2_off.optimize.enable_mid_opt);
        assert!(!layer2_off.optimize.enable_ownership_opt);
        assert!(layer2_off.optimize.enable_sscc_elision);

        assert!(apply_compile_flag("--no-sscc-elision", &mut layer2_off));
        assert!(!layer2_off.optimize.enable_sscc_elision);
        assert_eq!(
            layer2_off.optimize.effective_sscc_elision_mode(),
            talqor::SsccElisionMode::Off
        );

        assert!(apply_compile_flag("--sscc-elision=type-scc", &mut layer2_off));
        assert!(layer2_off.optimize.enable_sscc_elision);
        assert_eq!(
            layer2_off.optimize.effective_sscc_elision_mode(),
            talqor::SsccElisionMode::TypeSccOnly
        );
        assert_eq!(
            layer2_off.optimize.effective_sscc_elision_mode().as_cli_value(),
            "type-scc"
        );

        assert!(apply_compile_flag("--sscc-elision=type-scc-leaf", &mut layer2_off));
        assert!(layer2_off.optimize.enable_sscc_elision);
        assert_eq!(
            layer2_off.optimize.effective_sscc_elision_mode(),
            talqor::SsccElisionMode::TypeSccLeaf
        );
        assert_eq!(
            layer2_off.optimize.effective_sscc_elision_mode().as_cli_value(),
            "type-scc-leaf"
        );

        assert!(apply_compile_flag("--sscc-elision=type-scc-leaf-fresh", &mut layer2_off));
        assert!(layer2_off.optimize.enable_sscc_elision);
        assert_eq!(
            layer2_off.optimize.effective_sscc_elision_mode(),
            talqor::SsccElisionMode::TypeSccLeafFresh
        );
        assert_eq!(
            layer2_off.optimize.effective_sscc_elision_mode().as_cli_value(),
            "type-scc-leaf-fresh"
        );

        assert!(apply_compile_flag("--sscc-elision=full", &mut layer2_off));
        assert!(layer2_off.optimize.enable_sscc_elision);
        assert_eq!(
            layer2_off.optimize.effective_sscc_elision_mode(),
            talqor::SsccElisionMode::Full
        );

        assert!(apply_compile_flag("--sscc-elision=none", &mut layer2_off));
        assert!(!layer2_off.optimize.enable_sscc_elision);
        assert_eq!(
            layer2_off.optimize.effective_sscc_elision_mode(),
            talqor::SsccElisionMode::Off
        );

        assert!(!layer2_off.runtime.sscc_compress_scc);
        assert!(!layer2_off.runtime.sscc_diag_cycles);
        assert!(apply_compile_flag("--sscc-compress-scc", &mut layer2_off));
        assert!(apply_compile_flag("--sscc-diag-cycles", &mut layer2_off));
        assert!(layer2_off.runtime.sscc_compress_scc);
        assert!(layer2_off.runtime.sscc_diag_cycles);
        let sscc_cg = layer2_off.codegen_runtime_config();
        assert!(sscc_cg.sscc_compress_scc);
        assert!(sscc_cg.sscc_diag_cycles);
        let sscc_wrapper = aot_wrapper_source(&layer2_off);
        assert!(sscc_wrapper.contains("talqor_rt_configure_sscc(1, 1);"));
        assert!(sscc_wrapper.contains("talqor_rt_configure_sscc_ext(0, 1);"));

        assert!(!layer2_off.runtime.sscc_compress_fvs);
        assert_eq!(layer2_off.runtime.gc_adj_mode, talqor::GcAdjMode::Csr);
        assert!(apply_compile_flag("--sscc-compress-fvs", &mut layer2_off));
        assert!(apply_compile_flag("--sscc-adj=legacy", &mut layer2_off));
        assert!(layer2_off.runtime.sscc_compress_fvs);
        assert_eq!(layer2_off.runtime.gc_adj_mode, talqor::GcAdjMode::Legacy);
        let ext_wrapper = aot_wrapper_source(&layer2_off);
        assert!(ext_wrapper.contains("talqor_rt_configure_sscc_ext(1, 0);"));
        assert!(ext_wrapper.contains("talqor_rt_configure_sscc_schedule(0, 0, 0);"));

        assert_eq!(
            layer2_off.runtime.sscc_major_budget,
            talqor::SsccMajorBudgetMode::Coupled
        );
        assert_eq!(layer2_off.runtime.sscc_major_fixed_interval, 0);
        assert!(!layer2_off.runtime.sscc_minor_backoff);
        assert!(apply_compile_flag("--sscc-major-budget=decoupled", &mut layer2_off));
        assert_eq!(
            layer2_off.runtime.sscc_major_budget,
            talqor::SsccMajorBudgetMode::Decoupled
        );
        assert!(apply_compile_flag("--sscc-major-budget=fixed", &mut layer2_off));
        assert!(apply_compile_flag("--sscc-major-fixed-interval=4096", &mut layer2_off));
        assert!(apply_compile_flag("--sscc-minor-backoff", &mut layer2_off));
        assert_eq!(
            layer2_off.runtime.sscc_major_budget,
            talqor::SsccMajorBudgetMode::Fixed
        );
        assert_eq!(layer2_off.runtime.sscc_major_fixed_interval, 4096);
        assert!(layer2_off.runtime.sscc_minor_backoff);
        let sched_wrapper = aot_wrapper_source(&layer2_off);
        assert!(sched_wrapper.contains("talqor_rt_configure_sscc_schedule(2, 4096, 1);"));
        assert!(sched_wrapper.contains("talqor_rt_configure_gc_budget(0, 0, 0);"));

        assert!(apply_compile_flag("--sscc-major-budget=anti-inversion", &mut layer2_off));
        assert!(apply_compile_flag("--gc-budget-objects=50000", &mut layer2_off));
        assert!(apply_compile_flag("--gc-budget-bytes=2097152", &mut layer2_off));
        assert!(apply_compile_flag("--sscc-cascade=full-drain", &mut layer2_off));
        assert_eq!(
            layer2_off.runtime.sscc_major_budget,
            talqor::SsccMajorBudgetMode::AntiInversion
        );
        assert_eq!(layer2_off.runtime.gc_budget_objects, 50000);
        assert_eq!(layer2_off.runtime.gc_budget_bytes, 2097152);
        assert_eq!(layer2_off.runtime.sscc_cascade, talqor::SsccCascadeMode::FullDrain);
        let budget_wrapper = aot_wrapper_source(&layer2_off);
        assert!(budget_wrapper.contains("talqor_rt_configure_sscc_schedule(3, 4096, 1);"));
        assert!(budget_wrapper.contains("talqor_rt_configure_gc_budget(50000, 2097152, 1);"));

        assert!(apply_compile_flag("--sscc-cascade=wide-dirty-seed", &mut layer2_off));
        assert_eq!(
            layer2_off.runtime.sscc_cascade,
            talqor::SsccCascadeMode::WideDirtySeed
        );
        assert!(aot_wrapper_source(&layer2_off).contains("talqor_rt_configure_gc_budget(50000, 2097152, 2);"));

        assert!(apply_compile_flag("--sscc-cascade=narrow-casc", &mut layer2_off));
        assert_eq!(
            layer2_off.runtime.sscc_cascade,
            talqor::SsccCascadeMode::NarrowCasc
        );
        assert!(aot_wrapper_source(&layer2_off).contains("talqor_rt_configure_gc_budget(50000, 2097152, 3);"));

        let mut br_opts = talqor::CompilationOptions::build_defaults();
        assert!(!br_opts.runtime.br_live_root_filter);
        assert!(!br_opts.codegen_runtime_config().br_live_root_filter);
        assert!(apply_compile_flag("--br-live-root-filter", &mut br_opts));
        assert!(br_opts.runtime.br_live_root_filter);
        assert!(br_opts.codegen_runtime_config().br_live_root_filter);

        // Phase Fix-5A CLI flags: --cycle-collector=sscc-alloc-reg, --sscc-hazard-shadow,
        // and --sscc-unsafe-hazard=<rc1|no-self-check|none>.
        let mut f5_opts = talqor::CompilationOptions::build_defaults();
        assert!(!f5_opts.sscc_hazard_shadow);
        assert_eq!(f5_opts.runtime.sscc_unsafe_hazard, None);
        assert!(apply_compile_flag("--cycle-collector=sscc-alloc-reg", &mut f5_opts));
        assert_eq!(
            f5_opts.runtime.cycle_collector,
            talqor::CycleCollectorMode::SsccAllocReg
        );
        assert!(f5_opts.runtime.cycle_collector.is_sscc_family());
        assert!(f5_opts.runtime.cycle_collector.is_alloc_reg());
        assert!(!f5_opts.runtime.cycle_collector.emits_sscc_store_barriers());
        let f5_wrapper = aot_wrapper_source(&f5_opts);
        assert!(f5_wrapper.contains("talqor_rt_configure(3, 1, 1);"));
        assert!(f5_wrapper.contains("talqor_rt_configure_sscc_hazard(0);"));
        assert!(f5_wrapper.contains("talqor_rt_finalize();"));

        assert!(apply_compile_flag("--sscc-hazard-shadow", &mut f5_opts));
        assert!(f5_opts.sscc_hazard_shadow);
        assert!(f5_opts.codegen_runtime_config().sscc_hazard_shadow);

        assert!(apply_compile_flag("--sscc-unsafe-hazard=rc1", &mut f5_opts));
        assert_eq!(
            f5_opts.runtime.sscc_unsafe_hazard,
            Some(talqor::SsccUnsafeHazard::Rc1)
        );
        assert!(aot_wrapper_source(&f5_opts).contains("talqor_rt_configure_sscc_hazard(1);"));

        assert!(apply_compile_flag("--sscc-unsafe-hazard=no-self-check", &mut f5_opts));
        assert_eq!(
            f5_opts.runtime.sscc_unsafe_hazard,
            Some(talqor::SsccUnsafeHazard::NoSelfCheck)
        );
        assert!(aot_wrapper_source(&f5_opts).contains("talqor_rt_configure_sscc_hazard(2);"));

        assert!(apply_compile_flag("--sscc-unsafe-hazard=none", &mut f5_opts));
        assert_eq!(f5_opts.runtime.sscc_unsafe_hazard, None);
        assert!(aot_wrapper_source(&f5_opts).contains("talqor_rt_configure_sscc_hazard(0);"));

        // Stage Fix-7B CLI flags: --sscc-total-alloc-backstop=<bytes> & --no-low-verifier.
        let mut f7_opts = talqor::CompilationOptions::build_defaults();
        assert_eq!(f7_opts.runtime.sscc_total_alloc_backstop_bytes, 0);
        assert!(!f7_opts.optimize.skip_low_verifier);
        assert!(!f7_opts.codegen_runtime_config().skip_low_verifier);
        assert!(aot_wrapper_source(&f7_opts)
            .contains("talqor_rt_configure_sscc_total_alloc_backstop(0);"));

        assert!(apply_compile_flag("--sscc-total-alloc-backstop=4MiB", &mut f7_opts));
        assert_eq!(f7_opts.runtime.sscc_total_alloc_backstop_bytes, 4 * 1024 * 1024);
        assert!(aot_wrapper_source(&f7_opts)
            .contains("talqor_rt_configure_sscc_total_alloc_backstop(4194304);"));

        assert!(apply_compile_flag("--sscc-total-alloc-backstop=262144", &mut f7_opts));
        assert_eq!(f7_opts.runtime.sscc_total_alloc_backstop_bytes, 262144);
        f7_opts.runtime_counters = talqor::RuntimeCountersOutput::Json;
        let f7_cnt_wrapper = aot_wrapper_source(&f7_opts);
        assert!(f7_cnt_wrapper
            .contains("talqor_rt_configure_sscc_total_alloc_backstop(262144);"));
        assert!(
            f7_cnt_wrapper.rfind("talqor_rt_configure_sscc_total_alloc_backstop(262144);")
                < f7_cnt_wrapper.rfind("talqor_rt_apply_env_overrides();")
        );

        assert!(apply_compile_flag("--no-low-verifier", &mut f7_opts));
        assert!(f7_opts.optimize.skip_low_verifier);
        assert!(f7_opts.codegen_runtime_config().skip_low_verifier);
    }
}
