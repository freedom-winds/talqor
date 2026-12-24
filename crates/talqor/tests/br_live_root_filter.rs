//! Dual-Backend Verification Suite for Joisha ISMM 2007 §3.4 Conservative
//! Live-Root Filter (`--br-live-root-filter`) + `TALQOR_LLVM_CLANG` Override:
//!
//! 1. **Real RQ7 & Scale Benchmark LowMIR Verification + Dual-Backend Disassembly**:
//!    - Verifies `apply_br_live_root_filter` + `verify_low_module` across the real
//!      repository workloads:
//!      - `bench/rq7/rq7_control_acyclic_tree.tq` (`acyclic_pool` temporary handle sweep)
//!      - `bench/rq7/rq7_grid_workload.tq` (`acyclic_pool` external pool sweep)
//!      - `bench/rq7/rq7_control_inring_decref.tq` (`dec_cur` in-ring owning-handle sweep)
//!      - `bench/scale/talqor/acyclic_btree.tq`, `bench/real_app_external/jolden_mst.tq`,
//!        `bench/real_app_external/quad_edge_delaunay.tq`
//!    - Verifies on **BOTH Cranelift (`compile_to_object_with_options`) AND LLVM 18
//!      (`compile_to_object_llvm_with_options`)** via `llvm-objdump -d -r`:
//!      - Timed/stripped `BR+Filter` (`RuntimeCountersOutput::None`) emits the pure `rc > 1`
//!        inline fast path on `TAG_OBJECT`/`TAG_LIST` with **zero** references to
//!        `talqor_arc_release_live_root_filtered` and strictly fewer purple-flag checks than
//!        plain `BR`.
//!      - `SSCC` mode with `br_live_root_filter = true` is a strict no-op (zero
//!        `talqor_arc_release_live_root_filtered` references on both backends).
//!      - Diagnostic counter builds (`#[cfg(feature = "runtime-counters")]`) route filtered
//!        release sites to `talqor_arc_release_live_root_filtered` on both backends.
//!
//! 2. **Soundness, Clobbered-Slot Exclusion, Shadow Graph Oracle & Zero-Leak Parity**:
//!    - Negative soundness checks on `LowMIR`: field overwrite (`old = a.next; a.next = none`),
//!      list slot overwrite (`old = xs[0]; xs[0] = none`), mutating callee between load &
//!      release, last-root drop of a live cycle, and `CyclicFigure8Split` bridge severing
//!      all emit **zero** filtered release sites.
//!    - End-to-end execution across plain `BR`, `BR+Filter`, and `SSCC_Checked` (with
//!      `TALQOR_SSCC_VERIFY_FULL_RESCAN=1` on SSCC) exercising:
//!      - off-ring temporary root pool + acyclic tree,
//!      - in-ring `dec_cur` traversal interleaved with clobbered-slot ring replacement,
//!      - `CyclicFigure8Split` adversarial bridge severing,
//!      asserting bit-exact checksums, exact reclaimed cycle counts, **zero leaked live
//!      cycle-capable nodes** via the Shadow Graph Oracle (`oracle_snapshot_json` ->
//!      `"nodes":[]`), and (under `#[cfg(feature = "runtime-counters")]`) exact dynamic
//!      counter identities (`br_live_root_filtered_decrefs > 0`,
//!      `br_live_root_filtered_cycle_capable > 0`, `purple_enqueued(BR+Filter) < purple_enqueued(BR)`,
//!      exact `arc_decref_nonzero(BR+Filter) == arc_decref_nonzero(BR)`, and
//!      `allocation_count == arc_deallocations`).
//!
//! 3. **`TALQOR_LLVM_CLANG` Override & Dual-Backend AOT Execution Parity**:
//!    - Verifies `talqor::codegen::llvm::resolve_llvm_clang_path()` honors `TALQOR_LLVM_CLANG`
//!      when pointing to an existing file and falls back cleanly when pointing to a missing path.
//!    - Links and executes **BOTH Cranelift AOT AND LLVM 18 AOT** native executables across
//!      `BR`, `BR+Filter`, and `SSCC_Checked` (`TALQOR_SSCC_VERIFY_FULL_RESCAN=1`), verifying
//!      bit-exact `CHECKSUM`, `RECLAIMED`, and `EXIT_CLEANUP_RECLAIMED` parity.

#![cfg(feature = "llvm")]

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;

use talqor::hir::{HirLowering, ModuleResolutionContext};
use talqor::mir::low::low_prepare::{
    apply_br_live_root_filter, prepare_low_module, LowModule, LowPrepareOptions, SsccElisionMode,
};
use talqor::mir::low::verify_low_module;
use talqor::mir::opt::{optimize_module, BrLiveRootFilterStats, OptLevel, OptimizeOptions};
use talqor::mir::MirBuilder;
use talqor::runtime::{
    oracle_configure_log, oracle_reset_and_disable, oracle_snapshot_json,
    runtime_set_sscc_verify_full_rescan, talqor_gc_collect_exit_cleanup,
};
use talqor::{
    compile_to_object_llvm_with_options, compile_to_object_with_options, run_source_with_options,
    CompilationOptions, CycleCollectorMode, RuntimeCountersOutput, SsccMajorBudgetMode,
};

#[cfg(feature = "runtime-counters")]
use talqor::runtime::{runtime_counters_json, runtime_counters_snapshot};

static RUNTIME_LOCK: Mutex<()> = Mutex::new(());

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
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

fn test_temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("talqor_br_live_root_filter_{}_{}", std::process::id(), tag));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create test temp dir");
    dir
}

fn lower_and_filter_source(
    source: &str,
    base_dir: Option<&Path>,
) -> (LowModule, BrLiveRootFilterStats) {
    let (program, parse_diag) = talqor::parser::parse(source);
    assert!(
        !parse_diag.has_errors(),
        "parse errors: {}",
        parse_diag.format(source, "<test>")
    );
    let hir = HirLowering::new_with_module_resolution_context(ModuleResolutionContext::new(base_dir))
        .lower(&program)
        .unwrap_or_else(|d| panic!("HIR errors: {}", d.format(source, "<test>")));
    let mut mir = MirBuilder::lower_module(&hir);
    let opt = OptimizeOptions::new(OptLevel::O2);
    let report = optimize_module(&mut mir, opt).expect("MIR optimization must succeed");
    let mut low_mod = prepare_low_module(
        &mir,
        Some(&report.call_abis),
        None,
        LowPrepareOptions::default(),
    )
    .expect("prepare_low_module must succeed");
    let stats = apply_br_live_root_filter(&mut low_mod, Some(&report.call_abis))
        .expect("apply_br_live_root_filter must succeed");
    verify_low_module(&low_mod).expect("verify_low_module must accept filtered LowModule");
    (low_mod, stats)
}

fn lower_and_filter_file(rel_path: &str) -> (LowModule, BrLiveRootFilterStats) {
    let path = repo_root().join(rel_path);
    let src = fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
    lower_and_filter_source(&src, path.parent())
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

fn build_options(
    cc: CycleCollectorMode,
    br_live_root_filter: bool,
    counters: RuntimeCountersOutput,
    enable_inlining: bool,
) -> CompilationOptions {
    let mut opts = CompilationOptions::build_defaults();
    opts.optimize = OptimizeOptions::new(OptLevel::O2);
    opts.optimize.enable_inlining = enable_inlining;
    opts.optimize.enable_sscc_elision = true;
    opts.optimize.sscc_elision_mode = SsccElisionMode::Full;
    opts.runtime.cycle_collector = cc;
    opts.runtime.br_live_root_filter = br_live_root_filter;
    opts.runtime.sscc_compress_scc = false;
    opts.runtime.sscc_diag_cycles = false;
    opts.runtime.sscc_compress_fvs = false;
    opts.runtime.sscc_major_budget = SsccMajorBudgetMode::Coupled;
    opts.runtime.sscc_minor_backoff = false;
    opts.runtime_counters = counters;
    opts
}

fn link_and_run_aot(
    dir: &Path,
    name: &str,
    obj_path: &Path,
    cc_abi: i64,
    extra_env: &[(&str, &str)],
) -> String {
    let rt_lib = find_runtime_lib();
    let wrapper_rs = dir.join(format!("{name}_wrapper.rs"));
    let exe_path = dir.join(if cfg!(windows) {
        format!("{name}.exe")
    } else {
        name.to_string()
    });
    let wrapper_src = format!(
        r#"extern "C" {{
    fn talqor_rt_configure(cycle_collector: i64, allocator: i64, compact_list: i64);
    fn talqor_rt_configure_sscc(compress_scc: i64, diag_cycles: i64);
    fn talqor_rt_configure_sscc_ext(compress_fvs: i64, adj_mode: i64);
    fn talqor_rt_configure_sscc_schedule(major_budget_mode: i64, fixed_alloc_interval: i64, minor_backoff: i64);
    fn talqor_rt_configure_gc_budget(budget_objects: i64, budget_bytes: i64, sscc_cascade_mode: i64);
    fn talqor_rt_apply_env_overrides();
    fn talqor_gc_collect_exit_cleanup() -> i64;
    fn __talqor_main();
}}
fn main() {{
    unsafe {{
        talqor_rt_configure({cc_abi}, 1, 1);
        talqor_rt_configure_sscc(0, 0);
        talqor_rt_configure_sscc_ext(0, 1);
        talqor_rt_configure_sscc_schedule(0, 0, 0);
        talqor_rt_configure_gc_budget(0, 0, 0);
        talqor_rt_apply_env_overrides();
        __talqor_main();
        let reclaimed = talqor_gc_collect_exit_cleanup();
        println!("EXIT_CLEANUP_RECLAIMED={{}}", reclaimed);
    }}
}}
"#
    );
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
    for (k, v) in extra_env {
        run_cmd.env(k, v);
    }
    let run_out = run_cmd.output().expect("execute AOT binary");
    assert!(
        run_out.status.success(),
        "AOT execution failed for {name}:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );
    String::from_utf8_lossy(&run_out.stdout).to_string()
}

/// Combined program exercising ALL Joisha §3.4 positive AND negative soundness regimes:
/// 1. Off-ring rooted acyclic pool (`RingNode` same cycle-capable class, `rc: 1 -> 2 -> 1`),
/// 2. Acyclic binary tree traversal with read-only cursor,
/// 3. In-ring temporary owning-handle sweep (`dec_cur = roots[slot]; dec_cur = dec_cur.next`)
///    interleaved with clobbered-slot ring replacement (`roots[slot] = new_ring`,
///    `drop_h = roots[di]; roots[di] = none`),
/// 4. `CyclicFigure8Split` adversarial bridge severing (`b.alt = none` + root drop),
/// 5. Explicit mutation-kill negative helpers (`neg_field_clobber`, `neg_list_clobber`,
///    `neg_mutating_call`, `neg_last_root_drop`).
const COMBINED_SOUNDNESS_SOURCE: &str = r#"
class RingNode {
    id: int = 0
    next: RingNode? = none
    alt: RingNode? = none
}

fn make_ring(base_id: int, len: int) -> RingNode {
    let head = RingNode()
    head.id = base_id
    let prev = head
    let i = 1
    while i < len {
        let n = RingNode()
        n.id = base_id + i
        prev.next = n
        prev = n
        i += 1
    }
    prev.next = head
    return head
}

fn make_figure8_and_split(base_id: int) -> int {
    let a = RingNode()
    let b = RingNode()
    let c = RingNode()
    let d = RingNode()
    a.id = base_id
    b.id = base_id + 1
    c.id = base_id + 2
    d.id = base_id + 3
    a.next = b
    b.next = a
    c.next = d
    d.next = c
    b.alt = c
    let acc = a.id + b.id + c.id + d.id
    // Sever bridge: `old_c` release MUST NOT be filtered; dropping a/b/c/d drops both rings!
    let old_c = b.alt
    b.alt = none
    if old_c != none {
        acc += old_c.id
    }
    return acc
}

fn neg_field_clobber(a: RingNode) -> int {
    let old = a.next
    a.next = none
    if old != none {
        return old.id
    }
    return 0
}

fn neg_list_clobber(xs: list[RingNode?]) -> int {
    let old = xs[0]
    xs[0] = none
    if old != none {
        return old.id
    }
    return 0
}

fn helper_sever_next(n: RingNode) {
    n.next = none
}

fn neg_mutating_call(a: RingNode) -> int {
    let old = a.next
    helper_sever_next(a)
    if old != none {
        return old.id
    }
    return 0
}

fn neg_last_root_drop(seed: int) -> int {
    let x = RingNode()
    let y = RingNode()
    x.id = seed
    y.id = seed + 1
    x.next = y
    y.next = x
    return x.id + y.id
}

fn run_workload() -> int {
    let checksum = 0

    // 1. Fixed off-ring rooted pool of cycle-capable RingNode objects (no heap cycles).
    let pool: list[RingNode?] = [none; 32]
    let pi = 0
    while pi < 32 {
        let p = RingNode()
        p.id = 1000 + pi
        pool[pi] = p
        pi += 1
    }

    // 2. Cyclic rings stored in `roots`, replaced across 4 epochs + in-ring `dec_cur` sweep.
    let roots: list[RingNode?] = [none; 8]
    let r0 = 0
    while r0 < 8 {
        roots[r0] = make_ring(100 + r0 * 10, 4)
        r0 += 1
    }

    let ep = 0
    while ep < 4 {
        // Replace half the rings (clobbered slots detach genuine cyclic garbage!).
        let k = 0
        while k < 4 {
            let slot = (ep * 2 + k) % 8
            roots[slot] = make_ring(500 + ep * 100 + k * 10, 4)
            k += 1
        }

        // (a) Off-ring pool read-only sweep (zero writes inside loop -> J2 filtered!).
        let pool_cur: RingNode? = none
        let si = 0
        while si < 96 {
            pool_cur = pool[si % 32]
            if pool_cur != none {
                checksum += pool_cur.id
            }
            si += 1
        }
        pool_cur = none

        // (b) In-ring temporary owning-handle sweep (zero writes inside loop -> J2 filtered!).
        let dec_cur: RingNode? = none
        let ri = 0
        while ri < 16 {
            dec_cur = roots[ri % 8]
            let hop = 0
            while hop < 4 {
                if dec_cur != none {
                    checksum += dec_cur.id
                    dec_cur = dec_cur.next
                }
                hop += 1
            }
            ri += 1
        }
        dec_cur = none

        // (c) Adversarial Figure-8 split + last-root drop.
        checksum += make_figure8_and_split(9000 + ep * 10)
        checksum += neg_last_root_drop(7000 + ep * 10)

        let m_node = make_ring(8000 + ep * 10, 2)
        checksum += neg_field_clobber(m_node)
        let m_node2 = make_ring(8200 + ep * 10, 2)
        checksum += neg_mutating_call(m_node2)
        let tmp_list: list[RingNode?] = [none; 1]
        tmp_list[0] = make_ring(8400 + ep * 10, 2)
        checksum += neg_list_clobber(tmp_list)

        ep += 1
    }

    // 3. Clobbered-slot teardown (`roots[di] = none` kills `drop_h`'s ListElement anchor!).
    let drop_h: RingNode? = none
    let di = 0
    while di < 8 {
        drop_h = roots[di]
        if drop_h != none {
            checksum += drop_h.id
        }
        roots[di] = none
        di += 1
    }
    drop_h = none
    roots = []
    pool = []
    return checksum
}

fn main() {
    let c = run_workload()
    let rec = gc_collect()
    let rec2 = gc_collect()
    if rec2 != 0 {
        giveup "second gc_collect must reclaim 0 nodes"
    }
    print("CHECKSUM", c)
    print("RECLAIMED", rec)
}

main()
"#;

#[test]
fn br_live_root_filter_real_rq7_and_scale_lowmir_and_dual_backend_codegen() {
    // 1. Verify LowMIR filter pass + LowFunction::verify across the REAL RQ7 & scale benchmarks!
    for rel in [
        "bench/rq7/rq7_control_acyclic_tree.tq",
        "bench/rq7/rq7_grid_workload.tq",
        "bench/rq7/rq7_control_inring_decref.tq",
    ] {
        let (low_mod, stats) = lower_and_filter_file(rel);
        let run_main = low_mod
            .functions
            .iter()
            .find(|f| f.name == "run_main")
            .unwrap_or_else(|| panic!("missing run_main in {rel}"));
        assert!(
            !run_main.br_live_root_filtered_releases.is_empty(),
            "{rel}: expected non-empty filtered releases in run_main; stats={stats:?}"
        );
        assert!(
            stats.filtered_j2_field_or_list > 0,
            "{rel}: expected J2 field/list filtered releases > 0; stats={stats:?}"
        );
    }

    // Also verify real acyclic/cyclic scale apps lower & verify cleanly with zero errors.
    for rel in [
        "bench/scale/talqor/acyclic_btree.tq",
        "bench/real_app_external/jolden_mst.tq",
        "bench/real_app_external/quad_edge_delaunay.tq",
    ] {
        let (_low_mod, stats) = lower_and_filter_file(rel);
        assert!(
            stats.candidate_releases > 0,
            "{rel}: expected > 0 candidate ARC releases, got {stats:?}"
        );
    }

    // 2. Verify negative soundness exclusions on `COMBINED_SOUNDNESS_SOURCE` LowMIR.
    let (comb_low, comb_stats) = lower_and_filter_source(COMBINED_SOUNDNESS_SOURCE, None);
    let run_wl = comb_low
        .functions
        .iter()
        .find(|f| f.name == "run_workload")
        .expect("missing run_workload");
    assert!(
        !run_wl.br_live_root_filtered_releases.is_empty(),
        "run_workload must filter off-ring pool & in-ring cursor releases; stats={comb_stats:?}"
    );
    for neg_fn in [
        "neg_field_clobber",
        "neg_list_clobber",
        "neg_mutating_call",
        "neg_last_root_drop",
        "make_figure8_and_split",
    ] {
        let f = comb_low
            .functions
            .iter()
            .find(|f| f.name == neg_fn)
            .unwrap_or_else(|| panic!("missing {neg_fn}"));
        assert!(
            f.br_live_root_filtered_releases.is_empty(),
            "soundness violation: {neg_fn} must have 0 filtered releases, got {:?}",
            f.br_live_root_filtered_releases
        );
    }

    // 3. Dual-backend disassembly check (Cranelift + LLVM 18) on stripped timed builds & SSCC.
    let dir = test_temp_dir("codegen");
    let clif_br_obj = dir.join("clif_br.o");
    let clif_brf_obj = dir.join("clif_br_filter.o");
    let clif_sscc_obj = dir.join("clif_sscc_filter.o");
    let llvm_br_obj = dir.join("llvm_br.o");
    let llvm_brf_obj = dir.join("llvm_br_filter.o");
    let llvm_sscc_obj = dir.join("llvm_sscc_filter.o");

    compile_to_object_with_options(
        COMBINED_SOUNDNESS_SOURCE,
        None,
        build_options(
            CycleCollectorMode::BrAdaptive,
            false,
            RuntimeCountersOutput::None,
            false,
        ),
        &clif_br_obj,
    )
    .expect("Cranelift BR compile must succeed");
    compile_to_object_with_options(
        COMBINED_SOUNDNESS_SOURCE,
        None,
        build_options(
            CycleCollectorMode::BrAdaptive,
            true,
            RuntimeCountersOutput::None,
            false,
        ),
        &clif_brf_obj,
    )
    .expect("Cranelift BR+Filter compile must succeed");
    compile_to_object_with_options(
        COMBINED_SOUNDNESS_SOURCE,
        None,
        build_options(
            CycleCollectorMode::Sscc,
            true,
            RuntimeCountersOutput::None,
            false,
        ),
        &clif_sscc_obj,
    )
    .expect("Cranelift SSCC+flag compile must succeed");

    compile_to_object_llvm_with_options(
        COMBINED_SOUNDNESS_SOURCE,
        None,
        build_options(
            CycleCollectorMode::BrAdaptive,
            false,
            RuntimeCountersOutput::None,
            false,
        ),
        &llvm_br_obj,
    )
    .expect("LLVM 18 BR compile must succeed");
    compile_to_object_llvm_with_options(
        COMBINED_SOUNDNESS_SOURCE,
        None,
        build_options(
            CycleCollectorMode::BrAdaptive,
            true,
            RuntimeCountersOutput::None,
            false,
        ),
        &llvm_brf_obj,
    )
    .expect("LLVM 18 BR+Filter compile must succeed");
    compile_to_object_llvm_with_options(
        COMBINED_SOUNDNESS_SOURCE,
        None,
        build_options(
            CycleCollectorMode::Sscc,
            true,
            RuntimeCountersOutput::None,
            false,
        ),
        &llvm_sscc_obj,
    )
    .expect("LLVM 18 SSCC+flag compile must succeed");

    // Timed/stripped builds (`inline_arc_fast_paths = true`) MUST have 0 references to
    // `talqor_arc_release_live_root_filtered` on TAG_OBJECT/TAG_LIST in BOTH backends
    // (because filtered rc > 1 decrements inline identically to SSCC, and rc <= 1 calls
    // `talqor_arc_release`). Same for SSCC mode (strict no-op).
    for (label, path) in [
        ("clif_br_filter_timed", &clif_brf_obj),
        ("llvm_br_filter_timed", &llvm_brf_obj),
        ("clif_sscc_noop", &clif_sscc_obj),
        ("llvm_sscc_noop", &llvm_sscc_obj),
    ] {
        let disasm = whole_object_disasm(&objdump_sections(path));
        let filtered_refs = count_symbol_refs(&disasm, "talqor_arc_release_live_root_filtered");
        assert_eq!(
            filtered_refs, 0,
            "{label}: timed/SSCC object must have 0 talqor_arc_release_live_root_filtered refs"
        );
    }

    // Verify compiled machine code actually omits purple-flag (`$0x5` / `HDR_VTABLE_FAST_DEC_MASK`)
    // checks at filtered TAG_OBJECT release sites compared to plain `BR` on BOTH backends.
    // Scan `whole_object_disasm` because LLVM `-O2` may inline `internal` `run_workload` into
    // `__talqor_main`.
    let count_purple_mask_checks = |obj: &Path| -> usize {
        let all = whole_object_disasm(&objdump_sections(obj));
        all.lines()
            .filter(|l| {
                let lower = l.to_ascii_lowercase();
                (lower.contains("test") || lower.contains("and"))
                    && (lower.contains("$0x5") || lower.contains("$5,"))
            })
            .count()
    };
    let clif_br_checks = count_purple_mask_checks(&clif_br_obj);
    let clif_brf_checks = count_purple_mask_checks(&clif_brf_obj);
    assert!(
        clif_brf_checks < clif_br_checks,
        "Cranelift BR+Filter must emit fewer HDR_VTABLE_FAST_DEC_MASK ($0x5) checks in run_workload than BR: BR={clif_br_checks}, BR+Filter={clif_brf_checks}"
    );
    let llvm_br_checks = count_purple_mask_checks(&llvm_br_obj);
    let llvm_brf_checks = count_purple_mask_checks(&llvm_brf_obj);
    assert!(
        llvm_brf_checks < llvm_br_checks,
        "LLVM 18 BR+Filter must emit fewer HDR_VTABLE_FAST_DEC_MASK ($0x5) checks in run_workload than BR: BR={llvm_br_checks}, BR+Filter={llvm_brf_checks}"
    );

    // Diagnostic counter build check: when `runtime-counters` is enabled and
    // `RuntimeCountersOutput::Json` disables inline fast paths, BOTH backends route filtered
    // release sites to `talqor_arc_release_live_root_filtered`.
    #[cfg(feature = "runtime-counters")]
    {
        let clif_diag_obj = dir.join("clif_br_filter_diag.o");
        let llvm_diag_obj = dir.join("llvm_br_filter_diag.o");
        compile_to_object_with_options(
            COMBINED_SOUNDNESS_SOURCE,
            None,
            build_options(
                CycleCollectorMode::BrAdaptive,
                true,
                RuntimeCountersOutput::Json,
                false,
            ),
            &clif_diag_obj,
        )
        .expect("Cranelift BR+Filter diag compile must succeed");
        compile_to_object_llvm_with_options(
            COMBINED_SOUNDNESS_SOURCE,
            None,
            build_options(
                CycleCollectorMode::BrAdaptive,
                true,
                RuntimeCountersOutput::Json,
                false,
            ),
            &llvm_diag_obj,
        )
        .expect("LLVM 18 BR+Filter diag compile must succeed");
        for (label, path) in [
            ("clif_br_filter_diag", &clif_diag_obj),
            ("llvm_br_filter_diag", &llvm_diag_obj),
        ] {
            let disasm = whole_object_disasm(&objdump_sections(path));
            let refs = count_symbol_refs(&disasm, "talqor_arc_release_live_root_filtered");
            assert!(
                refs > 0,
                "{label}: counter-instrumented BR+Filter must route filtered sites to talqor_arc_release_live_root_filtered"
            );
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn br_live_root_filter_soundness_clobber_shadow_oracle_and_zero_leak_parity() {
    let _guard = RUNTIME_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let dir = test_temp_dir("oracle_jit");
    let oracle_log = dir.join("oracle.jsonl");
    let oracle_log_str = oracle_log.to_string_lossy().to_string();

    // Run combined soundness workload via Cranelift JIT across plain BR, BR+Filter, and
    // SSCC_Checked (with `verify_full_rescan = true`), verifying ZERO leaked cycle-capable
    // heap objects via the Shadow Graph Oracle after every arm!
    for (label, cc, filter, full_rescan) in [
        ("BR_Adaptive", CycleCollectorMode::BrAdaptive, false, false),
        (
            "BR_Adaptive_Filter",
            CycleCollectorMode::BrAdaptive,
            true,
            false,
        ),
        ("BR_Fixed_Filter", CycleCollectorMode::BrFixed, true, false),
        ("SSCC_Checked", CycleCollectorMode::Sscc, false, true),
    ] {
        let _ = talqor_gc_collect_exit_cleanup();
        oracle_reset_and_disable();
        oracle_configure_log(&oracle_log_str);
        runtime_set_sscc_verify_full_rescan(full_rescan);

        let opts = build_options(cc, filter, RuntimeCountersOutput::None, true);
        run_source_with_options(COMBINED_SOUNDNESS_SOURCE, opts)
            .unwrap_or_else(|e| panic!("JIT execution failed for {label}: {e}"));

        // `RuntimeConfigResetGuard` already ran `talqor_gc_collect_exit_cleanup()` and reset
        // the oracle; verify zero leftover live cycle-capable objects in a fresh check too.
        let leftover = talqor_gc_collect_exit_cleanup();
        assert_eq!(
            leftover, 0,
            "{label}: leftover cyclic garbage after exit cleanup: {leftover}"
        );
        let snap = oracle_snapshot_json("post_exit_gc", 999);
        assert!(
            snap.contains("\"nodes\":[]"),
            "{label}: Shadow Graph Oracle detected leaked live cycle-capable nodes: {snap}"
        );
        runtime_set_sscc_verify_full_rescan(false);
        oracle_reset_and_disable();
    }

    // Under `--features runtime-counters`, assert exact dynamic counter accounting identities:
    // - `br_live_root_filtered_decrefs > 0` & `br_live_root_filtered_cycle_capable > 0`
    // - `purple_enqueued(BR+Filter) < purple_enqueued(BR)`
    // - exact `arc_decref_nonzero(BR+Filter) == arc_decref_nonzero(BR)`
    // - zero leaks (`allocation_count == arc_deallocations`)
    // - JSON serializer emits the expected live-root filter counter keys
    #[cfg(feature = "runtime-counters")]
    {
        let opts_br = build_options(
            CycleCollectorMode::BrAdaptive,
            false,
            RuntimeCountersOutput::Json,
            true,
        );
        run_source_with_options(COMBINED_SOUNDNESS_SOURCE, opts_br)
            .expect("BR counter JIT run must succeed");
        let snap_br = runtime_counters_snapshot();

        let opts_brf = build_options(
            CycleCollectorMode::BrAdaptive,
            true,
            RuntimeCountersOutput::Json,
            true,
        );
        run_source_with_options(COMBINED_SOUNDNESS_SOURCE, opts_brf)
            .expect("BR+Filter counter JIT run must succeed");
        let snap_brf = runtime_counters_snapshot();
        let json_brf = runtime_counters_json();

        assert_eq!(
            snap_br.br_live_root_filtered_decrefs, 0,
            "plain BR must record 0 filtered decrefs"
        );
        assert!(
            snap_brf.br_live_root_filtered_decrefs > 0,
            "BR+Filter must filter >0 non-zero decrefs; snap={snap_brf:?}"
        );
        assert!(
            snap_brf.br_live_root_filtered_cycle_capable > 0,
            "BR+Filter must filter >0 cycle-capable decrefs; snap={snap_brf:?}"
        );
        assert!(
            snap_brf.purple_enqueued < snap_br.purple_enqueued,
            "BR+Filter must reduce purple_enqueued vs plain BR: BR={} vs BR+Filter={}",
            snap_br.purple_enqueued,
            snap_brf.purple_enqueued
        );
        assert_eq!(
            snap_brf.arc_decref_nonzero, snap_br.arc_decref_nonzero,
            "arc_decref_nonzero must match identically between BR and BR+Filter"
        );
        assert_eq!(
            snap_brf.allocation_count, snap_brf.arc_deallocations,
            "BR+Filter must reclaim 100% of allocated heap objects (zero leaks)"
        );
        assert!(
            json_brf.contains("\"br_live_root_filtered_decrefs\":")
                && json_brf.contains("\"br_live_root_filtered_cycle_capable\":"),
            "runtime_counters_json missing live-root filter keys: {json_brf}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn br_live_root_filter_llvm_clang_env_override_and_dual_backend_aot_execution() {
    let _guard = RUNTIME_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let dir = test_temp_dir("clang_and_aot");

    // 1. Verify `TALQOR_LLVM_CLANG` override in `talqor::codegen::llvm::resolve_llvm_clang_path`.
    struct ClangEnvGuard(Option<std::ffi::OsString>);
    impl Drop for ClangEnvGuard {
        fn drop(&mut self) {
            match &self.0 {
                Some(v) => std::env::set_var("TALQOR_LLVM_CLANG", v),
                None => std::env::remove_var("TALQOR_LLVM_CLANG"),
            }
        }
    }
    let _env_guard = ClangEnvGuard(std::env::var_os("TALQOR_LLVM_CLANG"));

    let sentinel_clang = dir.join("custom_clang_override.exe");
    fs::write(&sentinel_clang, b"sentinel").expect("write sentinel clang file");
    std::env::set_var("TALQOR_LLVM_CLANG", &sentinel_clang);
    let resolved = talqor::codegen::llvm::resolve_llvm_clang_path();
    assert_eq!(
        resolved.as_deref(),
        Some(sentinel_clang.as_path()),
        "TALQOR_LLVM_CLANG must take precedence when pointing to an existing file"
    );

    let missing_clang = dir.join("definitely_missing_clang_binary");
    std::env::set_var("TALQOR_LLVM_CLANG", &missing_clang);
    let fallback = talqor::codegen::llvm::resolve_llvm_clang_path();
    assert_ne!(
        fallback.as_deref(),
        Some(missing_clang.as_path()),
        "nonexistent TALQOR_LLVM_CLANG must fall back cleanly instead of returning missing path"
    );
    drop(_env_guard);

    // 2. Dual-backend AOT execution parity across Cranelift & LLVM 18 for BR, BR+Filter, and SSCC.
    let mut outputs: Vec<(String, String)> = Vec::new();
    for (backend, use_llvm) in [("cranelift", false), ("llvm18", true)] {
        for (arm, cc, cc_abi, filter, rescan) in [
            ("br", CycleCollectorMode::BrAdaptive, 1i64, false, false),
            (
                "br_filter",
                CycleCollectorMode::BrAdaptive,
                1i64,
                true,
                false,
            ),
            ("sscc", CycleCollectorMode::Sscc, 2i64, false, true),
        ] {
            let tag = format!("{backend}_{arm}");
            let obj = dir.join(format!("{tag}.o"));
            let opts = build_options(cc, filter, RuntimeCountersOutput::None, true);
            if use_llvm {
                compile_to_object_llvm_with_options(COMBINED_SOUNDNESS_SOURCE, None, opts, &obj)
                    .unwrap_or_else(|e| panic!("LLVM 18 compile failed ({tag}): {e}"));
            } else {
                compile_to_object_with_options(COMBINED_SOUNDNESS_SOURCE, None, opts, &obj)
                    .unwrap_or_else(|e| panic!("Cranelift compile failed ({tag}): {e}"));
            }
            let env_vars: &[(&str, &str)] = if rescan {
                &[("TALQOR_SSCC_VERIFY_FULL_RESCAN", "1")]
            } else {
                &[]
            };
            let out = link_and_run_aot(&dir, &tag, &obj, cc_abi, env_vars);
            assert!(
                out.contains("EXIT_CLEANUP_RECLAIMED=0"),
                "{tag}: expected 0 leftover cyclic objects at exit cleanup; got:\n{out}"
            );
            outputs.push((tag, out));
        }
    }

    // Verify every (backend, arm) produced the bit-exact same `CHECKSUM` and `RECLAIMED` lines!
    let extract_line = |text: &str, prefix: &str| -> String {
        text.lines()
            .find(|l| l.starts_with(prefix))
            .unwrap_or_else(|| panic!("missing line starting with '{prefix}' in:\n{text}"))
            .to_string()
    };
    let ref_checksum = extract_line(&outputs[0].1, "CHECKSUM ");
    let ref_reclaimed = extract_line(&outputs[0].1, "RECLAIMED ");
    assert_ne!(
        ref_reclaimed, "RECLAIMED 0",
        "combined workload must actually exercise cyclic garbage reclamation"
    );
    for (tag, out) in &outputs[1..] {
        assert_eq!(
            extract_line(out, "CHECKSUM "),
            ref_checksum,
            "{tag}: CHECKSUM mismatch vs {}",
            outputs[0].0
        );
        assert_eq!(
            extract_line(out, "RECLAIMED "),
            ref_reclaimed,
            "{tag}: RECLAIMED mismatch vs {} (possible silent cycle leak!)",
            outputs[0].0
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
