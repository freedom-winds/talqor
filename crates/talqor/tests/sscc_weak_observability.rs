//! Dual-Backend SSCC Verification Suite (Cranelift + LLVM 18):
//!
//! 1. **Two-Object Synchronized/Auto `MinorGC` Weak-Upgrade Regression**:
//!    - Verifies in `LowMIR` (`verify_low_module`) and in both Cranelift & LLVM 18
//!      machine disassembly (`llvm-objdump -d -r`) that `a.f = b` is statically elided
//!      under `SsccElisionMode::Full` (`FreshDisjoint`) and retained under `Off`,
//!      while `b.f = a`, `a.g = b`, and the `4095` padding stores retain write barriers
//!      under both modes and both backends.
//!    - Executes end-to-end across Cranelift (JIT + AOT) and LLVM 18 (AOT) under
//!      `TALQOR_SSCC_VERIFY_FULL_RESCAN=1`, confirming `weak_upgrade(w) != null`
//!      evaluates to `false` (checked, automatic `MinorGC` at `|S_new| = 4096`)
//!      versus `true` (forced, `|S_new| = 4095`, reclaimed only at exit cleanup).
//!
//! 2. **W1 (`DeferGate`) Mid-Store Deferral, `μ5` Fast-Path Short-Circuit, Flush
//!    Safe Points, and No-Next-Allocation Trajectories**:
//!    - Exercises shrinking-`L` (`11,000+ -> 6,500+`) `μ4` latch with zero mid-store GC,
//!      `PendingGcKind::Major` dominating `PendingGcKind::Minor`, and `μ5` inline
//!      fast-path short-circuit across Object (`+0x10 & 0x1`), TypedList (`+0x28 & 0x2`),
//!      statically elided `DiffScc` barrier, and null/out-of-bounds `StoreMove`.
//!    - Verifies subsequent flush across all 3 safe-point triggers (cycle-capable
//!      allocation, unwitnessed store slow-path, outermost `GcDeferGuard` exit on
//!      non-cycle-capable `list[int]` slice) AND verifies no-next-allocation trajectories
//!      stay deferred through scalar loops until exit cleanup (`EXIT_CLEANUP_RECLAIMED >= 1`).
//!
//! 3. **W8 (`InlineStruct`) `enter_inline_mut`/`exit_inline_mut` Pairing & Host-Object
//!    Pinning**:
//!    - Verifies `LowMIR` (`inline_struct_barriers` + `verify_low_module`), Cranelift &
//!      LLVM 18 disassembly (exact 1:1 `enter_inline_mut`/`exit_inline_mut` pairing +
//!      post-call `talqor_sscc_record_witness`), and dual-backend execution across
//!      nested embedded-struct mutating calls, early return/exit, and dropping the
//!      host object's last external root under `TALQOR_SSCC_VERIFY_FULL_RESCAN=1`.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;

use talqor::hir::HirLowering;
use talqor::mir::low::low_prepare::{
    prepare_low_module, LowModule, LowPrepareOptions, SsccElisionMode,
};
use talqor::mir::low::{verify_low_module, AcyclicWitnessReason, LowProofKind};
use talqor::mir::opt::{optimize_module, OptLevel, OptimizeOptions};
use talqor::mir::MirBuilder;
use talqor::runtime::{
    runtime_set_sscc_verify_full_rescan, talqor_arc_release, talqor_gc_collect,
    talqor_intrinsic_obj_store_ptr, talqor_intrinsic_typed_list_store_ptr, talqor_rt_configure,
    talqor_rt_configure_gc_budget, talqor_rt_configure_sscc, talqor_rt_configure_sscc_ext,
    talqor_rt_configure_sscc_schedule, talqor_typed_list_push_ptr,
    talqor_typed_list_with_capacity, ALLOCATOR_SLAB, COMPACT_LIST_ON, CYCLE_COLLECTOR_SSCC,
    TAG_LIST, TAG_OBJECT,
};
use talqor::{CompilationOptions, CycleCollectorMode, SsccMajorBudgetMode};

static RUNTIME_LOCK: Mutex<()> = Mutex::new(());

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn find_runtime_lib() -> PathBuf {
    let root = repo_root();
    let candidates = [
        root.join("target/release/talqor_rt.lib"),
        root.join("target/debug/talqor_rt.lib"),
        root.join("target/release/libtalqor_rt.a"),
        root.join("target/debug/libtalqor_rt.a"),
    ];
    for p in &candidates {
        if p.exists() {
            return p.clone();
        }
    }
    panic!(
        "could not locate prebuilt talqor_rt static library in {:?}",
        candidates
    );
}

fn find_llvm_objdump() -> PathBuf {
    if let Ok(prefix) = std::env::var("LLVM_SYS_180_PREFIX") {
        let exe = if cfg!(windows) {
            "llvm-objdump.exe"
        } else {
            "llvm-objdump"
        };
        let p = PathBuf::from(prefix).join("bin").join(exe);
        if p.exists() {
            return p;
        }
    }
    if let Some(prefix) = option_env!("TALQOR_LLVM_PREFIX") {
        let exe = if cfg!(windows) { "llvm-objdump.exe" } else { "llvm-objdump" };
        let p = PathBuf::from(prefix).join("bin").join(exe);
        if p.exists() {
            return p;
        }
    }
    PathBuf::from("llvm-objdump")
}

fn test_temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("talqor_sscc_weak_obs_{}_{}", std::process::id(), tag));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create test temp dir");
    dir
}

fn build_sscc_options(mode: SsccElisionMode, enable_inlining: bool) -> CompilationOptions {
    let mut opts = CompilationOptions::build_defaults();
    opts.optimize = OptimizeOptions::new(OptLevel::O2);
    opts.optimize.enable_inlining = enable_inlining;
    opts.optimize.enable_sscc_elision = mode.is_enabled();
    opts.optimize.sscc_elision_mode = mode;
    opts.runtime.cycle_collector = CycleCollectorMode::Sscc;
    opts.runtime.sscc_compress_scc = false;
    opts.runtime.sscc_diag_cycles = false;
    opts.runtime.sscc_compress_fvs = false;
    opts.runtime.sscc_major_budget = SsccMajorBudgetMode::Coupled;
    opts.runtime.sscc_minor_backoff = false;
    opts
}

fn lower_and_verify_low_module(
    source: &str,
    mode: SsccElisionMode,
    enable_inlining: bool,
) -> LowModule {
    let (tokens, mut diag) = talqor::lexer::Lexer::new(source).tokenize();
    assert!(!diag.has_errors(), "lexer errors: {:?}", diag.diagnostics);
    let mut parser = talqor::parser::Parser::new(source, tokens, &mut diag);
    let ast = parser.parse_program();
    assert!(!diag.has_errors(), "parser errors: {:?}", diag.diagnostics);
    let hir = HirLowering::new()
        .lower(&ast)
        .unwrap_or_else(|d| panic!("HIR errors: {:?}", d.diagnostics));
    let mut mir = MirBuilder::lower_module(&hir);
    let mut opt = OptimizeOptions::new(OptLevel::O2);
    opt.enable_inlining = enable_inlining;
    opt.enable_sscc_elision = mode.is_enabled();
    opt.sscc_elision_mode = mode;
    let report = optimize_module(&mut mir, opt).expect("MIR optimization must succeed");
    let low_mod = prepare_low_module(
        &mir,
        Some(&report.call_abis),
        None,
        LowPrepareOptions {
            sscc_elision_mode: mode,
            collect_all_witness_sites: false,
            attach_bce_proofs: true,
        },
    )
    .expect("prepare_low_module must succeed");
    verify_low_module(&low_mod).expect("verify_low_module must accept lowered module");
    low_mod
}

fn objdump_sections(obj_path: &Path) -> BTreeMap<String, String> {
    let objdump = find_llvm_objdump();
    let out = Command::new(&objdump)
        .args(["-d", "-r"])
        .arg(obj_path)
        .output()
        .unwrap_or_else(|e| panic!("failed to run {}: {e}", objdump.display()));
    assert!(
        out.status.success(),
        "llvm-objdump failed on {}: {}",
        obj_path.display(),
        String::from_utf8_lossy(&out.stderr)
    );
    let text = String::from_utf8_lossy(&out.stdout);
    let mut sections: BTreeMap<String, String> = BTreeMap::new();
    let mut current_sym: Option<String> = None;
    for line in text.lines() {
        if let Some(lt) = line.find('<') {
            if line.ends_with(">:") {
                let sym = line[lt + 1..line.len() - 2].to_string();
                sections.entry(sym.clone()).or_default();
                current_sym = Some(sym);
                continue;
            }
        }
        if let Some(ref sym) = current_sym {
            if let Some(buf) = sections.get_mut(sym) {
                buf.push_str(line);
                buf.push('\n');
            }
        }
    }
    sections
}

fn find_symbol_disasm<'a>(sections: &'a BTreeMap<String, String>, needle: &str) -> &'a str {
    if let Some(s) = sections.get(needle) {
        return s.as_str();
    }
    // COFF/LLVM may mangle or prefix user/method symbols (e.g., `InnerSlot::outer_mutate` ->
    // `InnerSlot__outer_mutate`, `InnerSlot_outer_mutate`, or prefixed with `_`).
    let alt_double = needle.replace("::", "__");
    let alt_single = needle.replace("::", "_");
    let alt_dot = needle.replace("::", ".");
    for (k, v) in sections {
        let stripped = k.strip_prefix('_').unwrap_or(k.as_str());
        if k == needle
            || stripped == needle
            || stripped == alt_double
            || stripped == alt_single
            || stripped == alt_dot
            || stripped.ends_with(&format!("::{needle}"))
            || stripped.ends_with(&format!("__{alt_double}"))
        {
            return v.as_str();
        }
    }
    let keys: Vec<&String> = sections.keys().collect();
    panic!("symbol '{needle}' not found in object disassembly; available symbols: {keys:?}");
}

fn whole_object_disasm(sections: &BTreeMap<String, String>) -> String {
    let mut all = String::new();
    for v in sections.values() {
        all.push_str(v);
    }
    all
}

fn count_symbol_refs(disasm: &str, sym: &str) -> usize {
    disasm.lines().filter(|l| l.contains(sym)).count()
}

fn compile_and_run_aot(
    dir: &Path,
    name: &str,
    obj_path: &Path,
    extra_env: &[(&str, &str)],
) -> (String, i64) {
    let rt_lib = find_runtime_lib();
    let wrapper_rs = dir.join(format!("{name}_wrapper.rs"));
    let exe_path = dir.join(if cfg!(windows) {
        format!("{name}.exe")
    } else {
        name.to_string()
    });
    let wrapper_src = r#"extern "C" {
    fn talqor_rt_configure(cycle_collector: i64, allocator: i64, compact_list: i64);
    fn talqor_rt_configure_sscc(compress_scc: i64, diag_cycles: i64);
    fn talqor_rt_configure_sscc_ext(compress_fvs: i64, adj_mode: i64);
    fn talqor_rt_configure_sscc_schedule(major_budget_mode: i64, fixed_alloc_interval: i64, minor_backoff: i64);
    fn talqor_rt_configure_gc_budget(budget_objects: i64, budget_bytes: i64, sscc_cascade_mode: i64);
    fn talqor_rt_apply_env_overrides();
    fn talqor_gc_collect_exit_cleanup() -> i64;
    fn __talqor_main();
}
fn main() {
    unsafe {
        talqor_rt_configure(2, 1, 1);
        talqor_rt_configure_sscc(0, 0);
        talqor_rt_configure_sscc_ext(0, 1);
        talqor_rt_configure_sscc_schedule(0, 0, 0);
        talqor_rt_configure_gc_budget(0, 0, 0);
        talqor_rt_apply_env_overrides();
        __talqor_main();
        let reclaimed = talqor_gc_collect_exit_cleanup();
        println!("EXIT_CLEANUP_RECLAIMED={}", reclaimed);
    }
}
"#;
    fs::write(&wrapper_rs, wrapper_src).expect("write AOT wrapper");

    let link_out = Command::new("rustc")
        .args(["--edition=2021", "--crate-type=bin", "-C", "opt-level=2"])
        .arg(&wrapper_rs)
        .arg("-o")
        .arg(&exe_path)
        .arg("-C")
        .arg(format!("link-arg={}", obj_path.display()))
        .arg("-C")
        .arg(format!("link-arg={}", rt_lib.display()))
        .output()
        .expect("invoke rustc linker");
    assert!(
        link_out.status.success(),
        "AOT link failed for {name}:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&link_out.stdout),
        String::from_utf8_lossy(&link_out.stderr)
    );

    let mut run_cmd = Command::new(&exe_path);
    run_cmd.env("TALQOR_SSCC_VERIFY_FULL_RESCAN", "1");
    for (k, v) in extra_env {
        run_cmd.env(k, v);
    }
    let run_out = run_cmd.output().expect("execute AOT binary");
    let stdout = String::from_utf8_lossy(&run_out.stdout).to_string();
    let stderr = String::from_utf8_lossy(&run_out.stderr).to_string();
    assert!(
        run_out.status.success(),
        "AOT execution failed for {name} (status={:?}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
        run_out.status
    );
    let reclaimed = stdout
        .lines()
        .find_map(|l| l.strip_prefix("EXIT_CLEANUP_RECLAIMED="))
        .and_then(|s| s.trim().parse::<i64>().ok())
        .unwrap_or_else(|| panic!("missing EXIT_CLEANUP_RECLAIMED line in stdout:\n{stdout}"));
    (stdout, reclaimed)
}

/// Compiles `(cranelift_o2, llvm_o2)` native object files.
/// Cranelift preserves each Talqor helper as a distinct symbol (checked per-function),
/// while LLVM 18 `-O2` marks non-entry helpers `Linkage::Internal` and may inline them
/// into `__talqor_main` (checked via whole-object disassembly & isolated elision module).
fn compile_dual_backend_objects(
    dir: &Path,
    tag: &str,
    source: &str,
    mode: SsccElisionMode,
    enable_inlining: bool,
) -> (PathBuf, PathBuf) {
    let opts = build_sscc_options(mode, enable_inlining);
    let clif_obj = dir.join(format!("{tag}_clif.o"));
    talqor::compile_to_object_with_options(source, None, opts.clone(), &clif_obj)
        .unwrap_or_else(|e| panic!("Cranelift AOT compile failed for {tag}: {e}"));
    #[cfg(feature = "llvm")]
    let llvm_obj = {
        let p = dir.join(format!("{tag}_llvm.o"));
        talqor::compile_to_object_llvm_with_options(source, None, opts, &p)
            .unwrap_or_else(|e| panic!("LLVM 18 AOT compile failed for {tag}: {e}"));
        p
    };
    #[cfg(not(feature = "llvm"))]
    panic!("sscc_weak_observability must be run with `--features llvm` to verify both Cranelift and LLVM 18");
    #[cfg(feature = "llvm")]
    (clif_obj, llvm_obj)
}

// ============================================================================
// TEST 1: Two-Object Synchronized/Auto MinorGC Weak-Upgrade Regression
// ============================================================================

const TWO_OBJ_AUTO_MINOR_SOURCE: &str = r#"
class TwoNode {
    f: TwoNode? = none
    g: TwoNode? = none
    tag: int = 0
}

class WeakBox {
    weak w: TwoNode? = none
}

fn make_a_with_elided_f(b: TwoNode) -> TwoNode {
    let a = TwoNode()
    a.f = b
    return a
}

fn link_back_edge(b: TwoNode, a: TwoNode) {
    b.f = a
}

fn link_parallel_g(a: TwoNode, b: TwoNode) {
    a.g = b
}

fn pad_witness_store(p: TwoNode, t: TwoNode) {
    p.f = t
}

fn create_pair_and_drop_roots(wb: WeakBox) {
    let b = TwoNode()
    let a = make_a_with_elided_f(b)
    link_back_edge(b, a)
    let _ = gc_collect()
    wb.w = a
    link_parallel_g(a, b)
}

fn main() {
    let target = TwoNode()
    let pads: list[TwoNode?] = [none; 4095]
    for i in 0..4095 {
        pads[i] = TwoNode()
    }
    let wb = WeakBox()
    create_pair_and_drop_roots(wb)
    for i in 0..4095 {
        let p = pads[i]
        if p != none {
            pad_witness_store(p, target)
        }
    }
    let upgraded = wb.w
    if upgraded != none {
        print("WEAK_UPGRADE_NONNULL=true")
    } else {
        print("WEAK_UPGRADE_NONNULL=false")
    }
}

main()
"#;

#[test]
fn sscc_two_obj_sync_minor_and_auto_padding_dual_backend() {
    // 1. LowMIR + LowVerifier checks under `Full` (checked) vs `Off` (forced).
    let low_full = lower_and_verify_low_module(TWO_OBJ_AUTO_MINOR_SOURCE, SsccElisionMode::Full, false);
    let low_off = lower_and_verify_low_module(TWO_OBJ_AUTO_MINOR_SOURCE, SsccElisionMode::Off, false);

    fn find_fn<'a>(m: &'a LowModule, name: &str) -> &'a talqor::mir::low::LowFunction {
        m.functions
            .iter()
            .find(|f| f.name == name)
            .unwrap_or_else(|| panic!("missing LowFunction '{name}'"))
    }

    // `make_a_with_elided_f`: elided (`FreshDisjoint` or `UniqueOwnedDisjoint`, falsifying
    // Theorem 2.1(2) with `in_deg_heap(a) = 0 ∧ a != b`) in Full, barrier retained in Off.
    let f_elided_full = find_fn(&low_full, "make_a_with_elided_f");
    let has_local_own_witness = f_elided_full.proofs.iter().any(|p| {
        matches!(
            p.kind,
            LowProofKind::AcyclicStoreWitness {
                reason: AcyclicWitnessReason::FreshDisjoint { .. }
                    | AcyclicWitnessReason::UniqueOwnedDisjoint { .. },
                ..
            }
        )
    });
    assert!(
        has_local_own_witness,
        "Full mode must attach FreshDisjoint/UniqueOwnedDisjoint witness to `a.f = b` in make_a_with_elided_f; proofs={:?}",
        f_elided_full.proofs
    );
    assert!(
        f_elided_full.site_id_by_inst.is_empty(),
        "Full mode must elide the witness barrier in make_a_with_elided_f, got {:?}",
        f_elided_full.site_id_by_inst
    );

    let f_elided_off = find_fn(&low_off, "make_a_with_elided_f");
    assert!(
        f_elided_off.witness_by_site.is_empty() && !f_elided_off.site_id_by_inst.is_empty(),
        "Off mode must retain write barrier(s) in make_a_with_elided_f (witnesses={}, sites={})",
        f_elided_off.witness_by_site.len(),
        f_elided_off.site_id_by_inst.len()
    );

    // `link_back_edge`, `link_parallel_g`, `pad_witness_store`: barrier retained in BOTH modes.
    for retained_fn in ["link_back_edge", "link_parallel_g", "pad_witness_store"] {
        for (label, low_mod) in [("Full", &low_full), ("Off", &low_off)] {
            let lf = find_fn(low_mod, retained_fn);
            assert!(
                lf.witness_by_site.is_empty() && lf.site_id_by_inst.len() == 1,
                "{label} mode must retain exactly 1 write barrier in {retained_fn} (witnesses={}, sites={})",
                lf.witness_by_site.len(),
                lf.site_id_by_inst.len()
            );
        }
    }

    // 2. Dual-backend AOT compile (`Full` & `Off` on Cranelift & LLVM 18) + disassembly checks.
    let dir = test_temp_dir("two_obj_minor");
    let (clif_full_o, llvm_full_o) = compile_dual_backend_objects(
        &dir,
        "two_obj_full",
        TWO_OBJ_AUTO_MINOR_SOURCE,
        SsccElisionMode::Full,
        false,
    );
    let (clif_off_o, llvm_off_o) = compile_dual_backend_objects(
        &dir,
        "two_obj_off",
        TWO_OBJ_AUTO_MINOR_SOURCE,
        SsccElisionMode::Off,
        false,
    );

    // Per-function disassembly check on Cranelift (-O2).
    {
        let sec_full = objdump_sections(&clif_full_o);
        let sec_off = objdump_sections(&clif_off_o);

        let elided_full_dis = find_symbol_disasm(&sec_full, "make_a_with_elided_f");
        let elided_off_dis = find_symbol_disasm(&sec_off, "make_a_with_elided_f");
        assert_eq!(
            count_symbol_refs(elided_full_dis, "talqor_sscc_record_witness"),
            0,
            "[cranelift] Full mode must emit 0 witness barriers in make_a_with_elided_f:\n{elided_full_dis}"
        );
        assert_eq!(
            count_symbol_refs(elided_off_dis, "talqor_sscc_record_witness"),
            1,
            "[cranelift] Off mode must emit 1 witness barrier in make_a_with_elided_f:\n{elided_off_dis}"
        );

        for retained_fn in ["link_back_edge", "link_parallel_g", "pad_witness_store"] {
            for (mode_lbl, secs) in [("Full", &sec_full), ("Off", &sec_off)] {
                let dis = find_symbol_disasm(secs, retained_fn);
                assert_eq!(
                    count_symbol_refs(dis, "talqor_sscc_record_witness"),
                    1,
                    "[cranelift/{mode_lbl}] must emit 1 witness barrier in {retained_fn}:\n{dis}"
                );
            }
        }
    }

    // Whole-object LLVM 18 -O2 disassembly check: Full retains barriers for `b.f = a`,
    // `a.g = b`, and `pad[i].f = target` (`>= 3`), while Off retains strictly more
    // (the unelided `a.f = b` barrier).
    {
        let o2_full_all = whole_object_disasm(&objdump_sections(&llvm_full_o));
        let o2_off_all = whole_object_disasm(&objdump_sections(&llvm_off_o));
        let c_full = count_symbol_refs(&o2_full_all, "talqor_sscc_record_witness");
        let c_off = count_symbol_refs(&o2_off_all, "talqor_sscc_record_witness");
        assert!(
            c_full >= 3 && c_off > c_full,
            "[llvm18-o2] expected >=3 retained barriers in Full ({c_full}) and strictly more in Off ({c_off})"
        );
    }

    // 3. Execute all 4 native AOT binaries (Cranelift -O2 & LLVM 18 -O2 × Full & Off) with
    //    `TALQOR_SSCC_VERIFY_FULL_RESCAN=1` and verify exact weak-upgrade divergence!
    for (backend, full_o, off_o) in [
        ("cranelift", &clif_full_o, &clif_off_o),
        ("llvm18", &llvm_full_o, &llvm_off_o),
    ] {
        let (out_full, exit_full) =
            compile_and_run_aot(&dir, &format!("{backend}_two_obj_full"), full_o, &[]);
        assert!(
            out_full.contains("WEAK_UPGRADE_NONNULL=false"),
            "[{backend}/Full] checked run must cross automatic MinorGC (|S_new|=4096) and observe weak_upgrade == null, got:\n{out_full}"
        );
        assert_eq!(
            exit_full, 0,
            "[{backend}/Full] {{a,b}} already reclaimed by automatic MinorGC; exit cleanup must reclaim 0, got {exit_full}"
        );

        let (out_off, exit_off) =
            compile_and_run_aot(&dir, &format!("{backend}_two_obj_off"), off_o, &[]);
        assert!(
            out_off.contains("WEAK_UPGRADE_NONNULL=true"),
            "[{backend}/Off] forced run must stay at |S_new|=4095 (<4096) and observe weak_upgrade != null, got:\n{out_off}"
        );
        assert_eq!(
            exit_off, 2,
            "[{backend}/Off] {{a,b}} must survive padding and be reclaimed (2 nodes) at exit cleanup, got {exit_off}"
        );
    }

    // 4. Also verify Cranelift JIT execution under both modes with full-rescan verification.
    {
        let _guard = RUNTIME_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        runtime_set_sscc_verify_full_rescan(true);
        for mode in [SsccElisionMode::Full, SsccElisionMode::Off] {
            let opts = build_sscc_options(mode, false);
            talqor::run_source_with_options(TWO_OBJ_AUTO_MINOR_SOURCE, opts)
                .unwrap_or_else(|e| panic!("Cranelift JIT two-obj run failed ({mode:?}): {e}"));
            let _ = talqor_gc_collect();
        }
        runtime_set_sscc_verify_full_rescan(false);
    }

    let _ = fs::remove_dir_all(&dir);
}

// ============================================================================
// TEST 2: W1 (`DeferGate`) μ4 Latch, μ5 Fast-Path Short-Circuit, Flush Safe
//         Points, and No-Next-Allocation Trajectories (Cranelift + LLVM 18)
// ============================================================================

#[derive(Clone, Copy)]
enum W1OverwriteKind {
    Object,
    TypedList,
    ElidedDiffScc,
    OobListMove,
}

#[derive(Clone, Copy)]
enum W1FlushKind {
    CycleAlloc,
    UnwitnessedStore,
    DeferGuardExit,
    NoNextAlloc,
}

fn w1_program_source(
    overwrite: W1OverwriteKind,
    flush: W1FlushKind,
    also_trigger_minor: bool,
) -> String {
    let alloc_old_chain = match overwrite {
        W1OverwriteKind::OobListMove => {
            "// OobListMove builds and moves the 4,500-node chain directly into `wit_list[999] = build_chain(4500)`."
        }
        _ => "let old_chain: W1Node? = build_chain(4500)\n    if pw.probe == none {\n        giveup \"probe reclaimed prematurely during old_chain allocation\"\n    }",
    };

    let store_old_chain = match overwrite {
        W1OverwriteKind::Object => "set_node_field(wit_obj, old_chain)\n    old_chain = none",
        W1OverwriteKind::TypedList => "set_list_slot(wit_list, old_chain)\n    old_chain = none",
        W1OverwriteKind::ElidedDiffScc => "set_box_child(box_h, old_chain)\n    old_chain = none",
        W1OverwriteKind::OobListMove => "",
    };

    let minor_padding = if also_trigger_minor {
        r#"
    // Witness 4,500 pad nodes into S_new while L ≈ 11,000 (T_minor = 5,500 > 4,502):
    // when μ4 drops old_chain (L -> 6,500), BOTH needs_minor and needs_major flip true;
    // Major must dominate Minor so S_old probe is reclaimed at flush!
    for i in 0..4500 {
        let p = pads[i]
        if p != none {
            set_node_field(p, target)
        }
    }
"#
    } else {
        ""
    };

    let trigger_overwrite = match overwrite {
        W1OverwriteKind::Object => "set_node_field(wit_obj, target)",
        W1OverwriteKind::TypedList => "set_list_slot(wit_list, target)",
        W1OverwriteKind::ElidedDiffScc => "set_box_child(box_h, target)",
        W1OverwriteKind::OobListMove => "wit_list[999] = build_chain(4500)",
    };

    let flush_step = match flush {
        W1FlushKind::CycleAlloc => "let _alloc_trigger = W1Node()",
        W1FlushKind::UnwitnessedStore => "set_node_field(unwit, target)",
        W1FlushKind::DeferGuardExit => "let _leaf_slice = leaf_xs[0:1]",
        W1FlushKind::NoNextAlloc => {
            "let acc = 0\n    for i in 0..1000 {\n        acc += i\n    }\n    if acc != 499500 { giveup \"scalar sum\" }"
        }
    };

    format!(
        r#"
class W1Node {{
    f: W1Node? = none
    kids: list[W1Node?]? = none
    tag: int = 0
}}

class AcyclicBox {{
    child: W1Node? = none
}}

class ProbeWeak {{
    weak probe: W1Node? = none
}}

fn set_node_field(dst: W1Node, val: W1Node?) {{
    dst.f = val
}}

fn set_list_slot(xs: list[W1Node?], val: W1Node?) {{
    xs[0] = val
}}

fn set_box_child(b: AcyclicBox, val: W1Node?) {{
    b.child = val
}}

fn oob_move_list_store(xs: list[W1Node?], val: W1Node?) {{
    xs[999] = val
}}

fn build_chain(n: int) -> W1Node? {{
    let head: W1Node? = none
    for i in 0..n {{
        let node = W1Node()
        node.f = head
        head = node
    }}
    return head
}}

fn main() {{
    let target = W1Node()
    let wit_obj = W1Node()
    let unwit = W1Node()
    let box_h = AcyclicBox()
    let wit_list: list[W1Node?] = [none; 1]
    let leaf_xs: list[int] = [10, 20, 30, 40]
    let pads: list[W1Node?] = [none; 6500]
    for i in 0..6500 {{
        pads[i] = W1Node()
    }}

    let pw = ProbeWeak()
    let probe_root: W1Node? = W1Node()
    if probe_root != none {{
        set_node_field(probe_root, probe_root)
        pw.probe = probe_root
    }}
    // Promote rooted cyclic `probe` into S_old (|S_old| = 1) and reset cycle_allocs_since_major = 0.
    let _ = gc_collect()
    // Drop external root AFTER promotion: `probe` is now an unrooted S_old self-cycle,
    // reclaimable ONLY by the next MajorGC (not MinorGC!).
    probe_root = none
    if pw.probe == none {{
        giveup "probe unexpectedly reclaimed before shrinking-L store"
    }}

    // Ensure `wit_obj` (+0x10 & 0x1) and `wit_list` (+0x28 & 0x2) are already witnessed in S_new.
    set_node_field(wit_obj, target)
    set_list_slot(wit_list, target)

    // Allocate 4,500-node acyclic chain: L grows ~6,505 -> ~11,005, so
    // cycle_allocs_since_major = 4,500 < T_major(1, 11005) = 5,502 (zero MajorGC!).
    {alloc_old_chain}

    {store_old_chain}
    {minor_padding}

    // Overwrite drops 4,500-node `old_chain` during μ4, shrinking L to ~6,505:
    // cycle_allocs_since_major (4,500) >= T_major(1, 6505) = 4,096 -> latches PendingGcKind::Major!
    {trigger_overwrite}

    if pw.probe != none {{
        print("AFTER_STORE_PROBE_ALIVE=true")
    }} else {{
        print("AFTER_STORE_PROBE_ALIVE=false")
    }}

    {flush_step}

    if pw.probe != none {{
        print("AFTER_TRAJ_PROBE_ALIVE=true")
    }} else {{
        print("AFTER_TRAJ_PROBE_ALIVE=false")
    }}
}}

main()
"#
    )
}

fn has_offset_flag_test(disasm: &str, hex_off: &str, dec_off: &str) -> bool {
    disasm
        .lines()
        .any(|l| l.contains(hex_off) || l.contains(dec_off))
}

#[test]
fn sscc_defer_gate_mu4_mu5_flush_and_no_next_alloc_dual_backend() {
    let dir = test_temp_dir("w1_defer_gate");

    // 1. Verify LowMIR + Dual-Backend Disassembly for Object (+0x10), TypedList (+0x28),
    //    and Elided DiffScc (`set_box_child`) fast paths.
    let base_src = w1_program_source(W1OverwriteKind::Object, W1FlushKind::CycleAlloc, false);
    let low_mod = lower_and_verify_low_module(&base_src, SsccElisionMode::Full, false);
    let f_box = low_mod
        .functions
        .iter()
        .find(|f| f.name == "set_box_child")
        .expect("missing set_box_child");
    assert!(
        f_box.proofs.iter().any(|p| matches!(
            p.kind,
            LowProofKind::AcyclicStoreWitness {
                reason: AcyclicWitnessReason::DiffScc { .. },
                ..
            }
        )),
        "set_box_child must carry a DiffScc AcyclicStoreWitness proof"
    );
    assert!(
        f_box.site_id_by_inst.is_empty(),
        "set_box_child must elide its SSCC write barrier"
    );

    let (base_clif_o, base_llvm_o) = compile_dual_backend_objects(
        &dir,
        "w1_disasm_base",
        &base_src,
        SsccElisionMode::Full,
        false,
    );
    // Per-function disassembly check on Cranelift (-O2).
    {
        let secs = objdump_sections(&base_clif_o);

        let dis_obj = find_symbol_disasm(&secs, "set_node_field");
        assert_eq!(
            count_symbol_refs(dis_obj, "talqor_sscc_record_witness"),
            1,
            "[cranelift] set_node_field must emit 1 guarded witness slow-path call:\n{dis_obj}"
        );
        assert!(
            has_offset_flag_test(dis_obj, "0x10(", "16(")
                || has_offset_flag_test(dis_obj, "+ 0x10]", "+ 16]"),
            "[cranelift] set_node_field must inline-test object header vtable_ptr at +0x10:\n{dis_obj}"
        );

        let dis_list = find_symbol_disasm(&secs, "set_list_slot");
        assert_eq!(
            count_symbol_refs(dis_list, "talqor_sscc_record_witness"),
            1,
            "[cranelift] set_list_slot must emit 1 guarded witness slow-path call:\n{dis_list}"
        );
        assert!(
            has_offset_flag_test(dis_list, "0x28(", "40(")
                || has_offset_flag_test(dis_list, "+ 0x28]", "+ 40]"),
            "[cranelift] set_list_slot must inline-test list flags at +0x28:\n{dis_list}"
        );

        let dis_box = find_symbol_disasm(&secs, "set_box_child");
        assert_eq!(
            count_symbol_refs(dis_box, "talqor_sscc_record_witness"),
            0,
            "[cranelift] DiffScc-elided set_box_child must emit 0 witness barrier calls:\n{dis_box}"
        );
    }
    // Whole-object LLVM 18 -O2 disassembly check for inline +0x10 (object) and +0x28 (list)
    // short-circuits, plus an isolated DiffScc-only module confirming 0 LLVM 18 witness calls.
    {
        let o2_all = whole_object_disasm(&objdump_sections(&base_llvm_o));
        assert!(
            has_offset_flag_test(&o2_all, "0x10(", "16(")
                && has_offset_flag_test(&o2_all, "0x28(", "40(")
                && count_symbol_refs(&o2_all, "talqor_sscc_record_witness") >= 2,
            "[llvm18-o2] must retain inline +0x10 (object) and +0x28 (list) fast-path checks"
        );
        let diffscc_only_src = r#"
class CycLeaf { f: CycLeaf? = none }
class AcycBox { child: CycLeaf? = none }
fn main() {
    let b = AcycBox()
    let c = CycLeaf()
    b.child = c
}
main()
"#;
        let (_c_iso, l_iso) = compile_dual_backend_objects(
            &dir,
            "w1_diffscc_isolated",
            diffscc_only_src,
            SsccElisionMode::Full,
            false,
        );
        let iso_all = whole_object_disasm(&objdump_sections(&l_iso));
        assert_eq!(
            count_symbol_refs(&iso_all, "talqor_sscc_record_witness"),
            0,
            "[llvm18-o2] isolated DiffScc store must emit 0 witness barrier calls:\n{iso_all}"
        );
    }

    // 2. End-to-end dual-backend AOT matrix covering:
    //    - μ5 short-circuit: Object, TypedList, Elided DiffScc, OOB TypedList StoreMove
    //    - Flush triggers: CycleAlloc, UnwitnessedStore, DeferGuardExit (`list[int]` slice)
    //    - Major dominates Minor (`also_trigger_minor = true`)
    //    - No-next-allocation trajectory (`NoNextAlloc` -> stays alive before exit, reclaimed at exit!)
    let cases: &[(&str, W1OverwriteKind, W1FlushKind, bool, bool, bool, bool)] = &[
        // (label, overwrite, flush, also_minor, expect_alive_after_store, expect_alive_after_traj, expect_exit_reclaim)
        (
            "obj_flush_alloc",
            W1OverwriteKind::Object,
            W1FlushKind::CycleAlloc,
            false,
            true,
            false,
            false,
        ),
        (
            "obj_flush_unwit_store",
            W1OverwriteKind::Object,
            W1FlushKind::UnwitnessedStore,
            false,
            true,
            false,
            false,
        ),
        (
            "obj_major_dominates_minor_flush_defer_exit",
            W1OverwriteKind::Object,
            W1FlushKind::DeferGuardExit,
            true,
            true,
            false,
            false,
        ),
        (
            "list_shortcircuit_flush_defer_exit",
            W1OverwriteKind::TypedList,
            W1FlushKind::DeferGuardExit,
            false,
            true,
            false,
            false,
        ),
        (
            "elided_diffscc_flush_unwit_store",
            W1OverwriteKind::ElidedDiffScc,
            W1FlushKind::UnwitnessedStore,
            false,
            true,
            false,
            false,
        ),
        (
            "obj_no_next_alloc_tail_exit",
            W1OverwriteKind::Object,
            W1FlushKind::NoNextAlloc,
            false,
            true,
            true,
            true,
        ),
        (
            "elided_no_next_alloc_tail_exit",
            W1OverwriteKind::ElidedDiffScc,
            W1FlushKind::NoNextAlloc,
            false,
            true,
            true,
            true,
        ),
        (
            "oob_list_store_move_shortcircuit_flush_defer_exit",
            W1OverwriteKind::OobListMove,
            W1FlushKind::DeferGuardExit,
            false,
            true,
            false,
            false,
        ),
        (
            "oob_list_store_move_no_next_alloc_tail_exit",
            W1OverwriteKind::OobListMove,
            W1FlushKind::NoNextAlloc,
            false,
            true,
            true,
            true,
        ),
    ];

    for &(label, ow, fl, also_minor, exp_after_store, exp_after_traj, exp_exit_reclaim) in cases {
        let src = w1_program_source(ow, fl, also_minor);
        let (clif_o, llvm_o) =
            compile_dual_backend_objects(&dir, label, &src, SsccElisionMode::Full, false);

        for (backend, obj) in [("cranelift", &clif_o), ("llvm18", &llvm_o)] {
            let (stdout, exit_reclaimed) =
                compile_and_run_aot(&dir, &format!("{backend}_{label}"), obj, &[]);
            let expected_store_line = format!("AFTER_STORE_PROBE_ALIVE={exp_after_store}");
            let expected_traj_line = format!("AFTER_TRAJ_PROBE_ALIVE={exp_after_traj}");
            assert!(
                stdout.contains(&expected_store_line),
                "[{backend}/{label}] expected '{expected_store_line}', got:\n{stdout}"
            );
            assert!(
                stdout.contains(&expected_traj_line),
                "[{backend}/{label}] expected '{expected_traj_line}', got:\n{stdout}"
            );
            if exp_exit_reclaim {
                assert!(
                    exit_reclaimed >= 1,
                    "[{backend}/{label}] no-next-alloc trajectory must leave probe deferred until exit cleanup (expected >= 1, got {exit_reclaimed})"
                );
            } else {
                assert_eq!(
                    exit_reclaimed, 0,
                    "[{backend}/{label}] probe already flushed before exit; exit cleanup must reclaim 0, got {exit_reclaimed}"
                );
            }
        }
    }

    // 3. Direct runtime FFI verification of null-receiver `StoreMove`
    //    (`talqor_intrinsic_obj_store_ptr(0, ...)`) and OOB TypedList `StoreMove`
    //    (`talqor_intrinsic_typed_list_store_ptr(xs, 999, ...)`) releasing a moved
    //    pointer cleanly under `GcStoreDeferGuard` + `verify_full_rescan`.
    {
        let _guard = RUNTIME_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        talqor_rt_configure(CYCLE_COLLECTOR_SSCC, ALLOCATOR_SLAB, COMPACT_LIST_ON);
        talqor_rt_configure_sscc(0, 0);
        talqor_rt_configure_sscc_ext(0, 1);
        talqor_rt_configure_sscc_schedule(0, 0, 0);
        talqor_rt_configure_gc_budget(0, 0, 0);
        runtime_set_sscc_verify_full_rescan(true);

        // Null-receiver object StoreMove (`base_ptr == 0`, `store_flags == 0`, `check_null == 0`):
        // must release moved `new_ptr` inside `GcStoreDeferGuard(flush_on_exit=true)` cleanly.
        let moved_for_null = talqor_typed_list_with_capacity(TAG_LIST, 1);
        talqor_intrinsic_obj_store_ptr(0, 24, TAG_LIST, moved_for_null, 0, 0);

        // OOB TypedList StoreMove (`idx == 999`, `store_flags == 0`):
        // must call `defer.allow_flush()`, release moved `new_ptr` safely, and flush on exit.
        let target_list = talqor_typed_list_with_capacity(TAG_LIST, 1);
        let moved_for_oob = talqor_typed_list_with_capacity(TAG_LIST, 1);
        talqor_typed_list_push_ptr(target_list, TAG_LIST, 0, 0);
        talqor_intrinsic_typed_list_store_ptr(target_list, 999, TAG_LIST, moved_for_oob, 0, 0);
        talqor_arc_release(TAG_LIST, target_list);

        // Null-receiver TypedList StoreMove (`list_ptr == 0`, `store_flags == 0`).
        let moved_for_null_list = talqor_typed_list_with_capacity(TAG_OBJECT, 1);
        talqor_intrinsic_typed_list_store_ptr(0, 0, TAG_LIST, moved_for_null_list, 0, 0);

        assert_eq!(talqor_gc_collect(), 0);
        runtime_set_sscc_verify_full_rescan(false);
    }

    let _ = fs::remove_dir_all(&dir);
}

// ============================================================================
// TEST 3: W8 (`InlineStruct`) Pairing & Host-Object Pinning across Nested Calls,
//         Early Return/Exit, and Dropping Host's Last External Root
// ============================================================================

const W8_INLINE_STRUCT_SOURCE: &str = r#"
struct InnerSlot {
    link: W8Host? = none
    count: int = 0

    fn inner_mutate(h: W8Host) {
        let _ = gc_collect()
        self.link = h
        self.count += 1
    }

    fn outer_mutate(h: W8Host) {
        // Nested GC while host is still acyclic: INLINE_MUT_PINNED_ROOTS must re-pin `h`.
        let _ = gc_collect()
        // Nested embedded-InlineStruct mutating call on a sibling embedded struct.
        h.b.inner_mutate(h)
        // Outer pin must remain active after inner exit_inline_mut().
        let _ = gc_collect()
        self.link = h
        self.count += 10
    }

    fn mutate_early(h: W8Host, mode: int) -> int {
        if mode == 0 {
            // Early return BEFORE any cycle-closing interior store.
            return 10
        }
        let _ = gc_collect()
        self.link = h
        self.count += 1
        if mode == 1 {
            // Early return AFTER cycle-closing interior store.
            return 20
        }
        return 30
    }

    fn close_after_holder_drop(h: W8Host, hh: HostHolder) {
        // Drop the holder's external root to `h` while enter_inline_mut(h) is active!
        hh.host = none
        // Nested GC while `hh.host == none` and `h` is still acyclic: host remains
        // ARC-live via caller root and DFVS-pinned in INLINE_MUT_PINNED_ROOTS.
        let _ = gc_collect()
        // Interior store closes self-cycle `h -> h`.
        self.link = h
        self.count += 100
    }
}

class W8Host {
    a: InnerSlot = InnerSlot()
    b: InnerSlot = InnerSlot()
    id: int = 0
}

class HostHolder {
    host: W8Host? = none
}

class HostWeak {
    weak w: W8Host? = none
}

fn run_nested_case(hw: HostWeak) -> int {
    let h = W8Host()
    hw.w = h
    h.a.outer_mutate(h)
    return h.a.count + h.b.count
}

fn run_early_return_case(hw: HostWeak, mode: int) -> int {
    let h = W8Host()
    hw.w = h
    return h.a.mutate_early(h, mode)
}

fn run_drop_last_root_case(hh: HostHolder) {
    let h = hh.host
    if h != none {
        // After `close_after_holder_drop` clears `hh.host = none`, `h` in this frame is
        // the LAST external root of the host; returning drops it leaving an unrooted cycle.
        h.a.close_after_holder_drop(h, hh)
    }
}

fn main() {
    // (1) Nested inline-struct mutating calls with nested GC between & inside calls.
    let hw_nested = HostWeak()
    let nested_sum = run_nested_case(hw_nested)
    if nested_sum != 11 {
        giveup "unexpected nested_sum"
    }
    if hw_nested.w == none {
        giveup "nested cyclic host should remain alive until gc_collect"
    }
    let c1 = gc_collect()
    if c1 < 1 or hw_nested.w != none {
        giveup "nested cyclic host not reclaimed by gc_collect"
    }

    // (2a) Early return BEFORE closing cycle -> freed immediately by ARC, zero leaked pin.
    let hw_e0 = HostWeak()
    let r0 = run_early_return_case(hw_e0, 0)
    if r0 != 10 {
        giveup "unexpected early return r0"
    }
    if hw_e0.w != none {
        giveup "acyclic early-return host must be freed by ARC immediately on return"
    }

    // (2b) Early return AFTER closing cycle -> properly witnessed & reclaimed by gc_collect.
    let hw_e1 = HostWeak()
    let r1 = run_early_return_case(hw_e1, 1)
    if r1 != 20 {
        giveup "unexpected early return r1"
    }
    if hw_e1.w == none {
        giveup "cyclic early-return host should remain alive until gc_collect"
    }
    let c2 = gc_collect()
    if c2 < 1 or hw_e1.w != none {
        giveup "cyclic early-return host not reclaimed by gc_collect"
    }

    // (2c) Normal return AFTER closing cycle -> properly witnessed & reclaimed.
    let hw_e2 = HostWeak()
    let r2 = run_early_return_case(hw_e2, 2)
    if r2 != 30 {
        giveup "unexpected normal return r2"
    }
    let c3 = gc_collect()
    if c3 < 1 or hw_e2.w != none {
        giveup "cyclic normal-return host not reclaimed by gc_collect"
    }

    // (3) Dropping the host object's last external root during/around inline mutation.
    let hh = HostHolder()
    let hw_drop = HostWeak()
    let tmp: W8Host? = W8Host()
    hw_drop.w = tmp
    hh.host = tmp
    tmp = none
    run_drop_last_root_case(hh)
    if hh.host != none {
        giveup "HostHolder.host must be none after close_after_holder_drop"
    }
    if hw_drop.w == none {
        giveup "dropped-root cyclic host should remain alive until gc_collect"
    }
    let c4 = gc_collect()
    if c4 < 1 or hw_drop.w != none {
        giveup "dropped-root cyclic host not reclaimed by gc_collect"
    }

    print("W8_ALL_OK=true")
}

main()
"#;

#[test]
fn sscc_inline_struct_pinning_nested_early_return_and_last_root_drop_dual_backend() {
    // 1. LowMIR + LowVerifier checks: `inline_struct_barriers` attached at every mutating site.
    let low_mod = lower_and_verify_low_module(W8_INLINE_STRUCT_SOURCE, SsccElisionMode::Full, false);
    let mut resolved_callers: Vec<String> = Vec::new();
    for suffix in [
        "outer_mutate",
        "run_nested_case",
        "run_early_return_case",
        "run_drop_last_root_case",
    ] {
        let lf = low_mod
            .functions
            .iter()
            .find(|f| {
                f.name == suffix
                    || f.name.ends_with(&format!("::{suffix}"))
                    || f.name.ends_with(&format!(".{suffix}"))
                    || f.name.ends_with(&format!("_{suffix}"))
            })
            .unwrap_or_else(|| {
                let names: Vec<&str> = low_mod.functions.iter().map(|f| f.name.as_str()).collect();
                panic!("missing LowFunction matching '{suffix}'; available: {names:?}")
            });
        assert!(
            !lf.inline_struct_barriers.is_empty(),
            "W8 LowMIR must attach inline_struct_barriers on '{}'",
            lf.name
        );
        resolved_callers.push(lf.name.clone());
    }

    // 2. Dual-backend AOT compile & disassembly checks: exact 1:1 pairing of
    //    `talqor_sscc_enter_inline_mut` / `talqor_sscc_exit_inline_mut` + post-call witness.
    let dir = test_temp_dir("w8_inline_struct");
    let (clif_o, llvm_o) = compile_dual_backend_objects(
        &dir,
        "w8_inline",
        W8_INLINE_STRUCT_SOURCE,
        SsccElisionMode::Full,
        false,
    );

    // Per-function 1:1 pairing check on Cranelift (-O2).
    {
        let secs = objdump_sections(&clif_o);
        for caller_fn in &resolved_callers {
            let dis = find_symbol_disasm(&secs, caller_fn);
            let enters = count_symbol_refs(dis, "talqor_sscc_enter_inline_mut");
            let exits = count_symbol_refs(dis, "talqor_sscc_exit_inline_mut");
            let witnesses = count_symbol_refs(dis, "talqor_sscc_record_witness");
            assert!(
                enters >= 1,
                "[cranelift] {caller_fn} must emit talqor_sscc_enter_inline_mut:\n{dis}"
            );
            assert_eq!(
                enters, exits,
                "[cranelift] {caller_fn} must pair enter_inline_mut ({enters}) == exit_inline_mut ({exits}):\n{dis}"
            );
            assert!(
                witnesses >= 1,
                "[cranelift] {caller_fn} must emit post-call talqor_sscc_record_witness:\n{dis}"
            );
        }
    }

    // Whole-object LLVM 18 -O2 pairing check.
    {
        let o2_all = whole_object_disasm(&objdump_sections(&llvm_o));
        let enters = count_symbol_refs(&o2_all, "talqor_sscc_enter_inline_mut");
        let exits = count_symbol_refs(&o2_all, "talqor_sscc_exit_inline_mut");
        let witnesses = count_symbol_refs(&o2_all, "talqor_sscc_record_witness");
        assert!(
            enters >= 4 && enters == exits && witnesses >= 4,
            "[llvm18-o2] W8 whole-object must pair enter ({enters}) == exit ({exits}) >= 4 and retain post-call witnesses ({witnesses})"
        );
    }

    // 3. Execute AOT binaries on BOTH Cranelift (-O2) AND LLVM 18 (-O2) under verify_full_rescan.
    for (backend, obj) in [("cranelift", &clif_o), ("llvm18", &llvm_o)] {
        let (stdout, exit_reclaimed) =
            compile_and_run_aot(&dir, &format!("{backend}_w8_inline"), obj, &[]);
        assert!(
            stdout.contains("W8_ALL_OK=true"),
            "[{backend}] W8 execution failed to reach W8_ALL_OK=true:\n{stdout}"
        );
        assert_eq!(
            exit_reclaimed, 0,
            "[{backend}] all W8 cyclic hosts must already be reclaimed before exit; got {exit_reclaimed}"
        );
    }

    // 4. Also verify Cranelift JIT execution with full-rescan verification enabled.
    {
        let _guard = RUNTIME_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        runtime_set_sscc_verify_full_rescan(true);
        let opts = build_sscc_options(SsccElisionMode::Full, false);
        talqor::run_source_with_options(W8_INLINE_STRUCT_SOURCE, opts)
            .expect("Cranelift JIT W8 inline-struct run must succeed");
        assert_eq!(talqor_gc_collect(), 0);
        runtime_set_sscc_verify_full_rescan(false);
    }

    let _ = fs::remove_dir_all(&dir);
}
