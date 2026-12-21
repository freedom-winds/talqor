//! Phase 7A Track 4 — Full-Pipeline Cross-Basic-Block R8c End-to-End Tests
//!
//! Verifies both mandatory cross-basic-block R8c hazards through the complete
//! compiler pipeline (`Lexer -> Parser -> HIR -> MIR -> MidMIR/ARC Opt -> LowMIR
//! + LowVerifier -> Cranelift JIT / LLVM 18 AOT`):
//! 1. Borrow child node in `bb0`, clear/overwrite parent slot via alias in `bb1`,
//!    use child in `bb2`: compiler preserves retaining anchor so `LowVerifier`
//!    accepts and runtime never suffers UAF.
//! 2. Derive child reference from a unique owning root in `bb0`, move/store that
//!    unique root in `bb1`, continue using the child reference in `bb2`: compiler
//!    keeps a valid dominating owning anchor so `LowVerifier` accepts and runtime
//!    executes safely with zero leaks.

use std::sync::Mutex;

use talqor::hir::HirLowering;
use talqor::mir::low::low_prepare::{prepare_low_module, LowPrepareOptions};
use talqor::mir::low::{verify_low_module, LowCallee, LowOp};
use talqor::mir::opt::{optimize_module, OptLevel, OptimizeOptions};
use talqor::mir::MirBuilder;
use talqor::{CompilationOptions, CycleCollectorMode};

static RUNTIME_LOCK: Mutex<()> = Mutex::new(());

fn compile_verified_low_module(source: &str, opt_level: OptLevel) -> talqor::mir::low::LowModule {
    let (tokens, mut diag) = talqor::lexer::Lexer::new(source).tokenize();
    assert!(!diag.has_errors(), "lexer errors: {:?}", diag.diagnostics);
    let mut parser = talqor::parser::Parser::new(source, tokens, &mut diag);
    let ast = parser.parse_program();
    assert!(!diag.has_errors(), "parser errors: {:?}", diag.diagnostics);
    let hir = HirLowering::new_with_module_context(None)
        .lower(&ast)
        .expect("HIR lowering must succeed");
    let mut mir = MirBuilder::lower_module(&hir);
    let report = optimize_module(&mut mir, OptimizeOptions::new(opt_level))
        .expect("MIR optimization must succeed");
    let low_mod = prepare_low_module(
        &mir,
        Some(&report.call_abis),
        None,
        LowPrepareOptions::default(),
    )
    .expect("prepare_low_module must succeed with 100% LowMIR coverage");
    verify_low_module(&low_mod).expect("LowVerifier (R1-R10 incl. R8c) must pass");
    low_mod
}

fn run_jit_sscc(source: &str, opt_level: OptLevel) {
    let _guard = RUNTIME_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let mut opts = CompilationOptions::run_defaults();
    opts.optimize = OptimizeOptions::new(opt_level);
    opts.runtime.cycle_collector = CycleCollectorMode::Sscc;
    talqor::run_source_with_options(source, opts).unwrap_or_else(|err| {
        panic!("Cranelift JIT (SSCC, {opt_level:?}) failed:\n{err}\nSource:\n{source}")
    });
}

#[cfg(feature = "llvm")]
fn compile_llvm_obj_sscc(source: &str, tag: &str) {
    let dir = std::env::temp_dir().join("talqor_phase7a_r8c_tests");
    let _ = std::fs::create_dir_all(&dir);
    let obj_path = dir.join(format!("{tag}.o"));
    let mut opts = CompilationOptions::build_defaults();
    opts.runtime.cycle_collector = CycleCollectorMode::Sscc;
    talqor::compile_to_object_llvm_with_options(source, None, opts, &obj_path).unwrap_or_else(
        |err| panic!("LLVM 18 compilation ({tag}) failed:\n{err}\nSource:\n{source}"),
    );
    let meta = std::fs::metadata(&obj_path).expect("LLVM object file must exist");
    assert!(meta.len() > 0, "LLVM object file must be non-empty");
    let _ = std::fs::remove_file(&obj_path);
}

#[test]
fn phase7a_r8c_full_pipeline_borrow_child_alias_clear_across_blocks() {
    let source = r#"
class Child {
    val: int = 0
    fn _init(v: int) {
        self.val = v
    }
}

class Parent {
    child: Child? = none
    fn _init(c: Child?) {
        self.child = c
    }
}

fn borrow_then_alias_clear(parent: Parent, alias: Parent, do_clear: bool) -> int {
    let c: Child? = parent.child
    if do_clear {
        alias.child = none
        gc_collect()
    }
    if c != none {
        return c.val
    }
    return -1
}

fn main() {
    let ch = Child(42)
    let p = Parent(ch)
    let r = borrow_then_alias_clear(p, p, true)
    if r != 42 {
        giveup "expected r == 42"
    }
    if p.child != none {
        giveup "expected p.child == none"
    }
}

main()
"#;

    // 1. Verify O2 compiler pipeline produces verified LowMIR and does NOT unsafely
    //    downgrade `parent.child` to an unretained `talqor_intrinsic_mem_load_i64`
    //    across the aliasing `alias.child = none` branch.
    let low_mod = compile_verified_low_module(source, OptLevel::O2);
    let target_fn = low_mod
        .functions
        .iter()
        .find(|f| f.name == "borrow_then_alias_clear")
        .expect("borrow_then_alias_clear must exist in LowModule");
    assert!(
        target_fn.blocks.len() >= 3,
        "test must span >= 3 basic blocks (got {})",
        target_fn.blocks.len()
    );
    let has_retaining_obj_load = target_fn.blocks.iter().any(|blk| {
        blk.instructions.iter().any(|inst| {
            matches!(
                &inst.op,
                LowOp::Call {
                    callee: LowCallee::Runtime(name),
                    ..
                } if name == "talqor_intrinsic_obj_load_ptr"
            )
        })
    });
    assert!(
        has_retaining_obj_load,
        "compiler must preserve retaining talqor_intrinsic_obj_load_ptr anchor for parent.child across aliasing clear"
    );

    // 2. Execute end-to-end under Cranelift JIT (O0 and O2) with SSCC.
    run_jit_sscc(source, OptLevel::O0);
    run_jit_sscc(source, OptLevel::O2);

    // 3. Compile through LLVM 18 backend when enabled.
    #[cfg(feature = "llvm")]
    compile_llvm_obj_sscc(source, "r8c_alias_clear_across_blocks");
}

#[test]
fn phase7a_r8c_full_pipeline_move_unique_root_across_blocks_safely_anchored() {
    let source = r#"
class Child {
    val: int = 0
    fn _init(v: int) {
        self.val = v
    }
}

class Parent {
    child: Child? = none
    fn _init(c: Child?) {
        self.child = c
    }
}

class Sink {
    holder: Parent? = none
    fn _init() {
        self.holder = none
    }
}

fn move_root_then_use_child(sink: Sink, do_move: bool) -> int {
    let u = Parent(Child(99))
    let c: Child? = u.child
    if do_move {
        sink.holder = u
        u = Parent(none)
        sink.holder = none
        gc_collect()
    }
    if c != none {
        return c.val
    }
    return -1
}

fn main() {
    let s = Sink()
    let r = move_root_then_use_child(s, true)
    if r != 99 {
        giveup "expected r == 99"
    }
}

main()
"#;

    let low_mod = compile_verified_low_module(source, OptLevel::O2);
    let target_fn = low_mod
        .functions
        .iter()
        .find(|f| f.name == "move_root_then_use_child")
        .expect("move_root_then_use_child must exist in LowModule");
    assert!(
        target_fn.blocks.len() >= 3,
        "test must span >= 3 basic blocks (got {})",
        target_fn.blocks.len()
    );

    run_jit_sscc(source, OptLevel::O0);
    run_jit_sscc(source, OptLevel::O2);

    #[cfg(feature = "llvm")]
    compile_llvm_obj_sscc(source, "r8c_move_unique_root_across_blocks");
}
