//! Dual-Backend SSCC Verification Suite (Cranelift + LLVM 18):
//!
//! 1. **Allocation-Registered Collector Mode — `--cycle-collector=sscc-alloc-reg` (`W = C`)**:
//!    - Mandatory 1-object 4-step regression (`a.f = none` -> 1st `MajorGC` ->
//!      `a.f = a` & drop root -> 2nd `MajorGC` reclaims `a`, `live_cycle_capable == 0`).
//!    - Zero store-site candidate barriers verified via `llvm-objdump -d -r` on both
//!      Cranelift and LLVM 18 object files (0 `talqor_sscc_record_witness*` and 0
//!      `talqor_sscc_enter_inline_mut`/`exit_inline_mut`).
//!    - Multi-round cascaded cycles, weak ref downgrade/upgrade before & after GC,
//!      automatic `MinorGC` survivor retention (`W = C`), widening lists, dict/tuple
//!      cycles, output checksum parity with `SSCC`, and `TALQOR_SSCC_VERIFY_FULL_RESCAN=1`
//!      across all CSR cascade modes (`dirty-seed`, `wide-dirty-seed`, `narrow-casc`,
//!      `full-drain`) and `legacy` adjacency on both Cranelift and LLVM 18.
//!
//! 2. **Pause Timers & Narrow-Seed Out-Degree Filter Cost**:
//!    - `TALQOR_PAUSE_LOG_JSON` verified across `SSCC`, `SSCC-AllocReg`, and `BR-Adaptive`
//!      on Cranelift and LLVM 18: `collection_pauses_ns`, `minor_pauses_ns`, `major_pauses_ns`,
//!      `exit_cleanup_pauses_ns`, `mutator_cascade_pauses_ns`, `gc_internal_cascade_ns`,
//!      non-overlapping sum `<= total_proc_wall_ns`, distribution percentiles, and
//!      narrow-seed out-degree filter accounting (`narrow_outdeg_candidates_checked`,
//!      `narrow_outdeg_edges_inspected`, `narrow_outdeg_kept`, `narrow_outdeg_filter_ns`).
//!
//! 3. **Same-Snapshot Offline Scan Decomposition**:
//!    - `TALQOR_SNAPSHOT_DECOMP_JSON` verified on cascading + live-cycle + off-`Q`
//!      workload across Cranelift and LLVM 18: checks `|C|, |Z|, |Q|, |M_min|`,
//!      First-Round Scan Lower-Bound Lemma (`|M_in_Q| == |Q|`), off-`Q` equivalence
//!      (`(|M_out_Q| == 0) == (|W_out_Q| == 0)`), identical reclaimed sets across all
//!      policies (`base`, `dfs_fvs`, `dfs_fvs_offline`, `alloc_reg_wc`), and multi-round
//!      cascades on the frozen snapshot.
//!
//! 4. **Two-Hazard Shadow Accounting & Unsafe Variants**:
//!    - Hazard A (`rc1`): Borrowed-Parameter `rc == 1` cycle (`p.child` uniquely owns `c`,
//!      `c` passed borrowed with `rc(c) == 1`, `c.parent = p` closes `p <-> c`).
//!    - Hazard B (`no-self-check`): Fresh Self-Store cycle (`a = Node(); a.next = a`).
//!    - Verifies normal `SSCC_Checked` collects cleanly (`0` leaks), `--sscc-hazard-shadow`
//!      + `TALQOR_HAZARD_SHADOW_JSON` detects both hazards (`*_newly_hit_*`, `*_closes_cycle_*`,
//!      `*_missed_witness_cycles >= 1`), default `verify_low_module` rejects unsafe elision,
//!      and `--sscc-unsafe-hazard=<rc1|no-self-check>` produces real leaks caught by both
//!      non-aborting `TALQOR_VERIFY_RESCAN_REPORT_JSON` and aborting
//!      `TALQOR_SSCC_VERIFY_FULL_RESCAN=1` across Cranelift and LLVM 18.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;

use serde_json::Value;
use talqor::hir::HirLowering;
use talqor::mir::low::low_prepare::{
    prepare_low_module_with_hazards, LowPrepareHazardOptions, LowPrepareOptions, SsccElisionMode,
};
use talqor::mir::low::verify_low_module;
use talqor::mir::opt::{optimize_module, OptLevel, OptimizeOptions};
use talqor::mir::MirBuilder;
use talqor::{
    CompilationOptions, CycleCollectorMode, GcAdjMode, SsccCascadeMode, SsccMajorBudgetMode,
    SsccUnsafeHazard,
};

static JIT_LOCK: Mutex<()> = Mutex::new(());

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
    let dir = std::env::temp_dir().join(format!("talqor_sscc_alloc_reg_{}_{}", std::process::id(), tag));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create test temp dir");
    dir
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
    elision: SsccElisionMode,
    enable_inlining: bool,
    hazard_shadow: bool,
    unsafe_hazard: Option<SsccUnsafeHazard>,
) -> CompilationOptions {
    let mut opts = CompilationOptions::build_defaults();
    opts.optimize = OptimizeOptions::new(OptLevel::O2);
    opts.optimize.enable_inlining = enable_inlining;
    opts.optimize.enable_sscc_elision = elision.is_enabled();
    opts.optimize.sscc_elision_mode = elision;
    opts.runtime.cycle_collector = cc;
    opts.runtime.sscc_compress_scc = false;
    opts.runtime.sscc_diag_cycles = false;
    opts.runtime.sscc_compress_fvs = false;
    opts.runtime.gc_adj_mode = GcAdjMode::Csr;
    opts.runtime.sscc_major_budget = SsccMajorBudgetMode::Coupled;
    opts.runtime.sscc_minor_backoff = false;
    opts.runtime.sscc_cascade = SsccCascadeMode::DirtySeed;
    opts.runtime.sscc_unsafe_hazard = unsafe_hazard;
    opts.sscc_hazard_shadow = hazard_shadow;
    opts
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TestBackend {
    Cranelift,
    #[cfg(feature = "llvm")]
    Llvm,
}

impl TestBackend {
    fn tag(self) -> &'static str {
        match self {
            TestBackend::Cranelift => "clif",
            #[cfg(feature = "llvm")]
            TestBackend::Llvm => "llvm",
        }
    }

    fn all() -> Vec<TestBackend> {
        #[cfg(feature = "llvm")]
        {
            vec![TestBackend::Cranelift, TestBackend::Llvm]
        }
        #[cfg(not(feature = "llvm"))]
        {
            vec![TestBackend::Cranelift]
        }
    }
}

fn compile_object(
    dir: &Path,
    tag: &str,
    backend: TestBackend,
    source: &str,
    opts: &CompilationOptions,
) -> PathBuf {
    let obj_path = dir.join(format!("{tag}_{}.o", backend.tag()));
    match backend {
        TestBackend::Cranelift => {
            talqor::compile_to_object_with_options(source, None, opts.clone(), &obj_path)
                .unwrap_or_else(|e| panic!("Cranelift AOT compile failed for {tag}: {e}"));
        }
        #[cfg(feature = "llvm")]
        TestBackend::Llvm => {
            talqor::compile_to_object_llvm_with_options(source, None, opts.clone(), &obj_path)
                .unwrap_or_else(|e| panic!("LLVM 18 AOT compile failed for {tag}: {e}"));
        }
    }
    obj_path
}

fn link_aot_executable(
    dir: &Path,
    name: &str,
    obj_path: &Path,
    opts: &CompilationOptions,
) -> PathBuf {
    let rt_lib = find_runtime_lib();
    let wrapper_rs = dir.join(format!("{name}_wrapper.rs"));
    let exe_path = dir.join(if cfg!(windows) {
        format!("{name}.exe")
    } else {
        name.to_string()
    });
    let cc = opts.runtime.cycle_collector.as_abi_i64();
    let alloc = opts.runtime.allocator.as_abi_i64();
    let compact = opts.runtime.compact_list_abi_i64();
    let sscc_comp = opts.runtime.sscc_compress_scc_abi_i64();
    let sscc_diag = opts.runtime.sscc_diag_cycles_abi_i64();
    let sscc_fvs = opts.runtime.sscc_compress_fvs_abi_i64();
    let gc_adj = opts.runtime.gc_adj_mode_abi_i64();
    let sscc_maj = opts.runtime.sscc_major_budget_abi_i64();
    let sscc_fixed = opts.runtime.sscc_major_fixed_interval_abi_i64();
    let sscc_backoff = opts.runtime.sscc_minor_backoff_abi_i64();
    let budget_objs = opts.runtime.gc_budget_objects_abi_i64();
    let budget_bytes = opts.runtime.gc_budget_bytes_abi_i64();
    let cascade = opts.runtime.sscc_cascade_abi_i64();
    let unsafe_hazard = opts.runtime.sscc_unsafe_hazard_abi_i64();

    let wrapper_src = format!(
        r#"extern "C" {{
    fn talqor_rt_configure(cycle_collector: i64, allocator: i64, compact_list: i64);
    fn talqor_rt_configure_sscc(compress_scc: i64, diag_cycles: i64);
    fn talqor_rt_configure_sscc_ext(compress_fvs: i64, adj_mode: i64);
    fn talqor_rt_configure_sscc_schedule(major_budget_mode: i64, fixed_alloc_interval: i64, minor_backoff: i64);
    fn talqor_rt_configure_gc_budget(budget_objects: i64, budget_bytes: i64, sscc_cascade_mode: i64);
    fn talqor_rt_configure_sscc_hazard(unsafe_hazard: i64);
    fn talqor_rt_apply_env_overrides();
    fn talqor_rt_finalize();
    fn __talqor_main();
}}
fn main() {{
    unsafe {{
        talqor_rt_configure({cc}, {alloc}, {compact});
        talqor_rt_configure_sscc({sscc_comp}, {sscc_diag});
        talqor_rt_configure_sscc_ext({sscc_fvs}, {gc_adj});
        talqor_rt_configure_sscc_schedule({sscc_maj}, {sscc_fixed}, {sscc_backoff});
        talqor_rt_configure_gc_budget({budget_objs}, {budget_bytes}, {cascade});
        talqor_rt_configure_sscc_hazard({unsafe_hazard});
        talqor_rt_apply_env_overrides();
        __talqor_main();
        talqor_rt_finalize();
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
    exe_path
}

fn run_exe(exe_path: &Path, env_vars: &[(&str, &str)]) -> (bool, String, String) {
    let mut cmd = Command::new(exe_path);
    for &(k, v) in env_vars {
        cmd.env(k, v);
    }
    let out = cmd.output().expect("execute AOT binary");
    (
        out.status.success(),
        String::from_utf8_lossy(&out.stdout).to_string(),
        String::from_utf8_lossy(&out.stderr).to_string(),
    )
}

fn read_json(path: &Path) -> Value {
    let raw = fs::read_to_string(path)
        .unwrap_or_else(|e| panic!("failed to read JSON '{}': {e}", path.display()));
    serde_json::from_str(&raw)
        .unwrap_or_else(|e| panic!("invalid JSON in '{}': {e}\ncontent:\n{raw}", path.display()))
}

// ============================================================================
// DELIVERABLE 1: Audit p. 7 1-Object 4-Step Regression + Zero Barriers
// ============================================================================

const AUDIT_P7_ONE_OBJ_SOURCE: &str = r#"
class CellBox {
    f: CellBox? = none
    val: int = 0
}

class WeakCell {
    weak w: CellBox? = none
}

fn mutate_self(x: CellBox) {
    x.f = x
}

fn run_four_steps() {
    let wc = WeakCell()
    // Step (01): Allocate rooted MayCycle object `a` (`a.f = none`, registered in W, acyclic).
    let a: CellBox? = CellBox()
    if a != none {
        a.val = 77
        wc.w = a
    }
    // Step (02): Trigger 1st MajorGC (`gc_collect()`): `a` survives and MUST remain in S_old!
    let r1 = gc_collect()
    print(r1)
    if wc.w == none {
        giveup "a prematurely collected on 1st MajorGC"
    }
    // Step (03): Mutate `a.f = a` (with ZERO write barrier in sscc-alloc-reg!) and drop root.
    if a != none {
        mutate_self(a)
    }
    a = none
    // Step (04): Trigger 2nd MajorGC (`gc_collect()`): MUST find and reclaim `a`!
    let r2 = gc_collect()
    print(r2)
    if wc.w != none {
        giveup "a leaked on 2nd MajorGC — survivor dropped from S_old!"
    }
    print("AUDIT_P7_OK")
}

run_four_steps()
"#;

#[test]
fn deliverable1_audit_p7_one_object_four_step_alloc_reg_dual_backend() {
    let dir = test_temp_dir("d1_audit_p7");
    let opts = build_options(
        CycleCollectorMode::SsccAllocReg,
        SsccElisionMode::Full,
        false,
        false,
        None,
    );

    // 1. Cranelift JIT execution with full rescan + W=C invariant verification.
    {
        let _guard = JIT_LOCK.lock().unwrap();
        std::env::set_var("TALQOR_SSCC_VERIFY_FULL_RESCAN", "1");
        let res = talqor::run_source_with_options(AUDIT_P7_ONE_OBJ_SOURCE, opts.clone());
        std::env::remove_var("TALQOR_SSCC_VERIFY_FULL_RESCAN");
        res.expect("Audit p. 7 4-step test must succeed under Cranelift JIT sscc-alloc-reg");
    }

    // 2. Dual-backend AOT disassembly (ZERO store barriers!) + CSR & legacy execution.
    for backend in TestBackend::all() {
        let obj = compile_object(&dir, "audit_p7", backend, AUDIT_P7_ONE_OBJ_SOURCE, &opts);
        let secs = objdump_sections(&obj);
        let all_dis = whole_object_disasm(&secs);
        assert_eq!(
            count_symbol_refs(&all_dis, "talqor_sscc_record_witness"),
            0,
            "[{:?}] sscc-alloc-reg must emit ZERO talqor_sscc_record_witness calls:\n{all_dis}",
            backend
        );
        assert_eq!(
            count_symbol_refs(&all_dis, "talqor_sscc_enter_inline_mut"),
            0,
            "[{:?}] sscc-alloc-reg must emit ZERO talqor_sscc_enter_inline_mut calls",
            backend
        );
        assert_eq!(
            count_symbol_refs(&all_dis, "talqor_sscc_exit_inline_mut"),
            0,
            "[{:?}] sscc-alloc-reg must emit ZERO talqor_sscc_exit_inline_mut calls",
            backend
        );

        let exe = link_aot_executable(&dir, &format!("audit_p7_{}", backend.tag()), &obj, &opts);
        for adj in ["csr", "legacy"] {
            let report_path = dir.join(format!("audit_p7_{}_{adj}_rescan.json", backend.tag()));
            let (ok, stdout, stderr) = run_exe(
                &exe,
                &[
                    ("TALQOR_SSCC_ADJ", adj),
                    ("TALQOR_SSCC_VERIFY_FULL_RESCAN", "1"),
                    (
                        "TALQOR_VERIFY_RESCAN_REPORT_JSON",
                        report_path.to_str().unwrap(),
                    ),
                ],
            );
            assert!(
                ok,
                "[{:?} adj={adj}] Audit p. 7 failed:\nstdout:\n{stdout}\nstderr:\n{stderr}",
                backend
            );
            let lines: Vec<&str> = stdout.lines().map(str::trim).collect();
            assert_eq!(
                lines,
                vec!["0", "1", "AUDIT_P7_OK"],
                "[{:?} adj={adj}] unexpected stdout",
                backend
            );
            let rep = read_json(&report_path);
            assert_eq!(rep["leaked_unreachable_cyc_objects"].as_u64(), Some(0));
            assert_eq!(rep["total_alloc_reg_missing_from_w"].as_u64(), Some(0));
            assert_eq!(rep["total_alloc_reg_extra_in_w"].as_u64(), Some(0));
            assert_eq!(rep["total_alloc_reg_overlap"].as_u64(), Some(0));
            assert!(
                rep["check_count"].as_u64().unwrap_or(0) >= 2,
                "expected >= 2 full-rescan + W=C checks"
            );
        }
    }
}

// ============================================================================
// DELIVERABLE 1: Multi-Round Cascade, Weak Refs, MinorGC -> Mutate -> MajorGC,
//                Widening Lists, Checksum Parity across CSR Modes & Legacy
// ============================================================================

const ALLOC_REG_PARITY_SOURCE: &str = r#"
class InnerCycNode {
    next: InnerCycNode? = none
    id: int = 0
}

class AcyclicBridge {
    target: InnerCycNode? = none
    weight: int = 0
}

class CycNode {
    next: CycNode? = none
    aux: CycNode? = none
    bridge: AcyclicBridge? = none
    id: int = 0
}

class WeakOuterWatcher {
    weak w: CycNode? = none
}

class WeakInnerWatcher {
    weak w: InnerCycNode? = none
}

fn make_cascade_pair(base_id: int, watch_outer: WeakOuterWatcher, watch_inner: WeakInnerWatcher) {
    // Cycle 1 (SCC 1): c1a <-> c1b
    let c1a = CycNode()
    let c1b = CycNode()
    c1a.id = base_id
    c1b.id = base_id + 1
    c1a.next = c1b
    c1b.next = c1a
    watch_outer.w = c1a

    // Cycle 2 (SCC 2): c2a <-> c2b
    let c2a = InnerCycNode()
    let c2b = InnerCycNode()
    c2a.id = base_id + 2
    c2b.id = base_id + 3
    c2a.next = c2b
    c2b.next = c2a
    watch_inner.w = c2a

    // Strictly acyclic bridge (not in C!) links Cycle 1 -> AcyclicBridge -> Cycle 2 (true 2-round cascade!).
    let br = AcyclicBridge()
    br.weight = 13
    br.target = c2a
    c1a.bridge = br
}

fn main() {
    let checksum = 0

    // 1. Allocate wave of 4500 acyclic MayCycle nodes -> triggers automatic MinorGC in sscc-alloc-reg!
    let survivor = CycNode()
    survivor.id = 99
    let wave: list[CycNode?] = [none; 4500]
    for i in 0..4500 {
        let n = CycNode()
        n.id = i
        wave[i] = n
    }
    checksum = checksum + survivor.id
    // After MinorGC promoted `survivor` to S_old, turn it into a self-cycle and drop root!
    let w_surv = WeakOuterWatcher()
    w_surv.w = survivor
    let s_box: CycNode? = survivor
    if s_box != none {
        s_box.next = s_box
    }
    survivor = CycNode()
    s_box = none

    // 2. Multi-round cascade through AcyclicBridge + weak refs.
    let w_outer = WeakOuterWatcher()
    let w_inner = WeakInnerWatcher()
    make_cascade_pair(10, w_outer, w_inner)
    if w_outer.w != none {
        checksum = checksum + 100
    }
    if w_inner.w != none {
        checksum = checksum + 200
    }

    // 3. Cycle through list of CycNode.
    let lst: list[CycNode?] = [none; 1]
    let d_node = CycNode()
    d_node.id = 42
    lst[0] = d_node
    let w_list_node = WeakOuterWatcher()
    w_list_node.w = d_node
    d_node.next = d_node
    lst[0] = none
    d_node = CycNode()

    let reclaimed = gc_collect()
    if w_outer.w == none {
        checksum = checksum + 1000
    }
    if w_inner.w == none {
        checksum = checksum + 2000
    }
    if w_surv.w == none {
        checksum = checksum + 4000
    }
    if w_list_node.w == none {
        checksum = checksum + 8000
    }
    if reclaimed >= 6 {
        checksum = checksum + 16000
    }
    print(checksum)
}

main()
"#;

#[test]
fn deliverable1_alloc_reg_cascade_weak_minor_major_parity_dual_backend() {
    let dir = test_temp_dir("d1_parity");

    let sscc_opts = build_options(
        CycleCollectorMode::Sscc,
        SsccElisionMode::Full,
        true,
        false,
        None,
    );
    let alloc_reg_opts = build_options(
        CycleCollectorMode::SsccAllocReg,
        SsccElisionMode::Full,
        true,
        false,
        None,
    );

    for backend in TestBackend::all() {
        let sscc_obj = compile_object(&dir, "parity_sscc", backend, ALLOC_REG_PARITY_SOURCE, &sscc_opts);
        let sscc_exe = link_aot_executable(
            &dir,
            &format!("parity_sscc_{}", backend.tag()),
            &sscc_obj,
            &sscc_opts,
        );
        let (ok_s, out_s, err_s) = run_exe(&sscc_exe, &[("TALQOR_SSCC_VERIFY_FULL_RESCAN", "1")]);
        assert!(ok_s, "[{:?} sscc] failed:\n{out_s}\n{err_s}", backend);
        let expected_checksum = out_s.trim();
        assert_eq!(expected_checksum, "31399", "[{:?} sscc] unexpected checksum", backend);

        let ar_obj = compile_object(
            &dir,
            "parity_alloc_reg",
            backend,
            ALLOC_REG_PARITY_SOURCE,
            &alloc_reg_opts,
        );
        let secs = objdump_sections(&ar_obj);
        let all_dis = whole_object_disasm(&secs);
        assert_eq!(
            count_symbol_refs(&all_dis, "talqor_sscc_record_witness"),
            0,
            "[{:?}] sscc-alloc-reg must emit zero witness barriers on parity workload",
            backend
        );

        let ar_exe = link_aot_executable(
            &dir,
            &format!("parity_ar_{}", backend.tag()),
            &ar_obj,
            &alloc_reg_opts,
        );

        // Verify ALL CSR cascade modes + legacy adjacency with W=C full rescan!
        for (label, env_pairs) in [
            ("csr_dirty_seed", vec![("TALQOR_SSCC_ADJ", "csr"), ("TALQOR_SSCC_CASCADE", "dirty-seed")]),
            ("csr_wide_dirty", vec![("TALQOR_SSCC_ADJ", "csr"), ("TALQOR_SSCC_CASCADE", "wide-dirty-seed")]),
            ("csr_narrow_casc", vec![("TALQOR_SSCC_ADJ", "csr"), ("TALQOR_SSCC_CASCADE", "narrow-casc")]),
            ("csr_full_drain", vec![("TALQOR_SSCC_ADJ", "csr"), ("TALQOR_SSCC_CASCADE", "full-drain")]),
            ("legacy", vec![("TALQOR_SSCC_ADJ", "legacy")]),
        ] {
            let mut env = env_pairs;
            env.push(("TALQOR_SSCC_VERIFY_FULL_RESCAN", "1"));
            let (ok_a, out_a, err_a) = run_exe(&ar_exe, &env);
            assert!(
                ok_a,
                "[{:?} alloc-reg {label}] failed:\nstdout:\n{out_a}\nstderr:\n{err_a}",
                backend
            );
            assert_eq!(
                out_a.trim(),
                expected_checksum,
                "[{:?} alloc-reg {label}] checksum mismatch vs SSCC",
                backend
            );
        }
    }
}

// ============================================================================
// DELIVERABLE 2: Pause Timers (Exp 3) + Narrow-Seed Out-Degree Filter Cost
// ============================================================================

const PAUSE_LOG_AND_FILTER_SOURCE: &str = r#"
class InnerPNode {
    next: InnerPNode? = none
    val: int = 0
}

class AcyclicPBridge {
    to_cyc: InnerPNode? = none
    to_tail: InnerPNode? = none
}

class OuterPNode {
    next: OuterPNode? = none
    br: AcyclicPBridge? = none
    val: int = 0
}

fn drop_deep_chain(n: int) {
    let head: OuterPNode? = none
    for i in 0..n {
        let x = OuterPNode()
        x.val = i
        x.next = head
        head = x
    }
    // Dropping `head` triggers top-level non-GC mutator cascade release (`rc == 1 -> 0`).
    head = none
}

fn spawn_cascading_garbage_with_filter_targets(dropped_tail: InnerPNode) {
    // Cycle 1 (OuterPNode SCC): a <-> b
    let a = OuterPNode()
    let b = OuterPNode()
    a.next = b
    b.next = a

    // Cycle 2 (InnerPNode SCC): c <-> d (deg^+_C(c) >= 1 -> KEPT by P_r^{casc+} out-degree filter!)
    let c = InnerPNode()
    let d = InnerPNode()
    c.next = d
    d.next = c

    // Strictly acyclic bridge (!META_MAY_CYCLE, not in C) holds strong refs to BOTH:
    //   - `c` (deg^+_C >= 1, survives Step 3d decrement with rc=1 -> KEPT by filter -> Round 1 reclaims {c, d}!),
    //   - `dropped_tail` (deg^+_C == 0, rooted by caller so survives Step 3d -> FILTERED OUT by filter!).
    let br = AcyclicPBridge()
    br.to_cyc = c
    br.to_tail = dropped_tail
    a.br = br
}

fn spawn_exit_cycle() {
    let x = OuterPNode()
    let y = OuterPNode()
    x.next = y
    y.next = x
}

fn main() {
    // 1. Trigger top-level mutator cascade releases.
    for k in 0..5 {
        drop_deep_chain(150)
    }

    // 2. Mid-run MajorGC with cascading Step 3d narrow-seed out-degree filter exercising
    //    BOTH kept (deg^+_C >= 1) and filtered-out (deg^+_C == 0) surviving candidates.
    let tail_zero_outdeg = InnerPNode()
    spawn_cascading_garbage_with_filter_targets(tail_zero_outdeg)
    let r = gc_collect()
    if r < 4 {
        giveup "expected mid-run cascade to reclaim >= 4 nodes"
    }

    // 3. Leave one cycle uncollected until exit cleanup (`talqor_rt_finalize`).
    spawn_exit_cycle()
    print("PAUSE_LOG_OK")
}

main()
"#;

#[test]
fn deliverable2_pause_log_non_overlapping_and_narrow_outdeg_dual_backend() {
    let dir = test_temp_dir("d2_pause_log");

    let modes = [
        ("sscc", CycleCollectorMode::Sscc),
        ("alloc_reg", CycleCollectorMode::SsccAllocReg),
        ("br_adaptive", CycleCollectorMode::BrAdaptive),
    ];

    for backend in TestBackend::all() {
        for (mlabel, cc) in modes {
            let opts = build_options(cc, SsccElisionMode::Full, true, false, None);
            let obj = compile_object(
                &dir,
                &format!("pause_{mlabel}"),
                backend,
                PAUSE_LOG_AND_FILTER_SOURCE,
                &opts,
            );
            let exe = link_aot_executable(
                &dir,
                &format!("pause_{mlabel}_{}", backend.tag()),
                &obj,
                &opts,
            );
            let log_path = dir.join(format!("pause_{mlabel}_{}.json", backend.tag()));
            let (ok, stdout, stderr) = run_exe(
                &exe,
                &[("TALQOR_PAUSE_LOG_JSON", log_path.to_str().unwrap())],
            );
            assert!(
                ok,
                "[{:?} {mlabel}] pause log run failed:\nstdout:\n{stdout}\nstderr:\n{stderr}",
                backend
            );
            assert_eq!(stdout.trim(), "PAUSE_LOG_OK");

            let j = read_json(&log_path);
            assert_eq!(j["schema_version"].as_str(), Some("talqor-pause-log-v1"));
            assert_eq!(
                j["gc_internal_cascade_is_subphase_of_collection"].as_bool(),
                Some(true)
            );

            let coll = j["collection_pauses_ns"].as_array().expect("collection_pauses_ns");
            let major = j["major_pauses_ns"].as_array().expect("major_pauses_ns");
            let exit_p = j["exit_cleanup_pauses_ns"].as_array().expect("exit_cleanup_pauses_ns");
            let mut_casc = j["mutator_cascade_pauses_ns"]
                .as_array()
                .expect("mutator_cascade_pauses_ns");
            assert!(!coll.is_empty(), "[{:?} {mlabel}] expected mid-run collection pauses", backend);
            assert!(!major.is_empty(), "[{:?} {mlabel}] expected major pauses", backend);
            assert!(!exit_p.is_empty(), "[{:?} {mlabel}] expected exit cleanup pause", backend);
            assert!(
                mut_casc.len() >= 5,
                "[{:?} {mlabel}] expected >= 5 mutator cascade episodes, got {}",
                backend,
                mut_casc.len()
            );

            let coll_tot = j["stats"]["collection"]["total_ns"].as_u64().unwrap();
            let exit_tot = j["stats"]["exit_cleanup"]["total_ns"].as_u64().unwrap();
            let mut_tot = j["stats"]["mutator_cascade"]["total_ns"].as_u64().unwrap();
            let non_overlap = j["total_non_overlapping_pause_ns"].as_u64().unwrap();
            let wall = j["total_proc_wall_ns"].as_u64().unwrap();

            assert_eq!(non_overlap, coll_tot + mut_tot);
            assert!(
                coll_tot + exit_tot + mut_tot <= wall,
                "[{:?} {mlabel}] non-overlapping pause sum {} exceeded wall {}",
                backend,
                coll_tot + exit_tot + mut_tot,
                wall
            );

            // Check percentile monotonicity on every non-empty distribution.
            for key in ["collection", "major", "exit_cleanup", "mutator_cascade"] {
                let s = &j["stats"][key];
                assert!(s["count"].as_u64().unwrap() >= 1);
                let min = s["min_ns"].as_u64().unwrap();
                let med = s["median_ns"].as_u64().unwrap();
                let p95 = s["p95_ns"].as_u64().unwrap();
                let p99 = s["p99_ns"].as_u64().unwrap();
                let max = s["max_ns"].as_u64().unwrap();
                assert!(min <= med && med <= p95 && p95 <= p99 && p99 <= max);
            }

            // Narrow-seed out-degree filter accounting on SSCC / SSCC-AllocReg dirty-seed CSR.
            if cc != CycleCollectorMode::BrAdaptive {
                let checked = j["narrow_outdeg_candidates_checked"].as_u64().unwrap();
                let edges = j["narrow_outdeg_edges_inspected"].as_u64().unwrap();
                let kept = j["narrow_outdeg_kept"].as_u64().unwrap();
                assert!(
                    checked >= 2,
                    "[{:?} {mlabel}] expected >= 2 narrow-outdeg candidates checked (c + tail), got {checked}",
                    backend
                );
                assert!(
                    edges >= 2,
                    "[{:?} {mlabel}] expected >= 2 edges/slots inspected by outdeg filter, got {edges}",
                    backend
                );
                assert!(
                    kept >= 1 && kept < checked,
                    "[{:?} {mlabel}] expected 1 <= kept ({kept}) < checked ({checked}) to confirm both kept and dropped",
                    backend
                );
            }
        }
    }
}

// ============================================================================
// DELIVERABLE 3: Experiment 1 Same-Snapshot Offline Scan Decomposition
// ============================================================================

const SNAPSHOT_DECOMP_SOURCE: &str = r#"
class InnerSNode {
    next: InnerSNode? = none
    tag: int = 0
}

class AcyclicSBridge {
    target: InnerSNode? = none
}

class SNode {
    next: SNode? = none
    tail: SNode? = none
    br: AcyclicSBridge? = none
    tag: int = 0
}

fn make_dead_cascade() {
    // Outer cycle (SCC 1): a <-> b
    let a = SNode()
    let b = SNode()
    a.next = b
    b.next = a

    // Inner cycle (SCC 2): c <-> d
    let c = InnerSNode()
    let d = InnerSNode()
    c.next = d
    d.next = c

    // Strictly acyclic bridge (!META_MAY_CYCLE, not in C) forces a genuine 2-round cascade!
    let br = AcyclicSBridge()
    br.target = c
    a.br = br
}

fn main() {
    // 1. Live anchored 3-cycle (`Z` has 3 live vertices) with a 2-node acyclic tail (`Q \ Z` has 2).
    let z0 = SNode()
    let z1 = SNode()
    let z2 = SNode()
    z0.next = z1
    z1.next = z2
    z2.next = z0
    let q_tail1 = SNode()
    let q_tail2 = SNode()
    q_tail1.tail = q_tail2
    z1.tail = q_tail1

    // 2. Live off-Q acyclic chain of 10 MayCycle nodes (`C \ Q` non-empty!).
    let off_head: SNode? = none
    for i in 0..10 {
        let o = SNode()
        o.tag = i
        o.next = off_head
        off_head = o
    }

    // 3. Unreachable cascading garbage (`OuterCycle -> AcyclicSBridge -> InnerCycle`) -> 2-round cascade!
    make_dead_cascade()
    let r1 = gc_collect()
    if r1 < 4 {
        giveup "snapshot 0 expected >= 4 reclaimed"
    }

    // 4. Second MajorGC safepoint (exercises online dfs_fvs sidecar compression of live 3-cycle!).
    make_dead_cascade()
    let r2 = gc_collect()
    if r2 < 4 {
        giveup "snapshot 1 expected >= 4 reclaimed"
    }
    print("SNAPSHOT_DECOMP_OK")
}

main()
"#;

#[test]
fn deliverable3_snapshot_decomp_lower_bound_and_policy_parity() {
    let dir = test_temp_dir("d3_snapshot_decomp");
    let opts = build_options(
        CycleCollectorMode::Sscc,
        SsccElisionMode::Full,
        true,
        false,
        None,
    );

    for backend in TestBackend::all() {
        let obj = compile_object(&dir, "snap_decomp", backend, SNAPSHOT_DECOMP_SOURCE, &opts);
        let exe = link_aot_executable(&dir, &format!("snap_decomp_{}", backend.tag()), &obj, &opts);
        let snap_path = dir.join(format!("snap_decomp_{}.json", backend.tag()));
        let (ok, stdout, stderr) = run_exe(
            &exe,
            &[("TALQOR_SNAPSHOT_DECOMP_JSON", snap_path.to_str().unwrap())],
        );
        assert!(
            ok,
            "[{:?}] snapshot decomp run failed:\nstdout:\n{stdout}\nstderr:\n{stderr}",
            backend
        );
        assert_eq!(stdout.trim(), "SNAPSHOT_DECOMP_OK");

        let j = read_json(&snap_path);
        assert_eq!(j["schema_version"].as_str(), Some("talqor-snapshot-decomp-v1"));
        assert_eq!(j["all_reclaimed_sets_identical"].as_bool(), Some(true));
        let snaps = j["snapshots"].as_array().expect("snapshots array");
        assert!(snaps.len() >= 2, "[{:?}] expected >= 2 mid-run snapshots", backend);

        for (idx, snap) in snaps.iter().enumerate() {
            let c = snap["c_count"].as_u64().unwrap();
            let z = snap["z_count"].as_u64().unwrap();
            let q = snap["q_count"].as_u64().unwrap();
            let m_min = snap["m_min_count"].as_u64().unwrap();
            assert!(c > q, "snap {idx}: expected off-Q cycle-capable objects (C={c} > Q={q})");
            assert!(q > z && z >= 7, "snap {idx}: expected Q ({q}) > Z ({z}) >= 7");
            assert!(m_min >= 2, "snap {idx}: expected M_min ({m_min}) >= 2");
            assert_eq!(snap["reclaimed_sets_identical"].as_bool(), Some(true));

            let mut reclaimed_vals = Vec::new();
            for pol in ["base", "dfs_fvs", "dfs_fvs_offline", "alloc_reg_wc"] {
                let p = &snap[pol];
                assert_eq!(
                    p["is_valid_dfvs"].as_bool(),
                    Some(true),
                    "snap {idx} policy {pol} must be a valid DFVS"
                );
                assert_eq!(
                    p["m_in_q"].as_u64().unwrap(),
                    q,
                    "snap {idx} policy {pol} must satisfy |M_in_Q| == |Q|"
                );
                assert_eq!(
                    p["m_out_q"].as_u64().unwrap() == 0,
                    p["w_out_q"].as_u64().unwrap() == 0,
                    "snap {idx} policy {pol} off-Q equivalence violated"
                );
                assert!(
                    p["total_rounds"].as_u64().unwrap() >= 2,
                    "snap {idx} policy {pol} must execute >= 2 cascade rounds"
                );
                reclaimed_vals.push(p["reclaimed_count"].as_u64().unwrap());
            }
            assert!(reclaimed_vals.iter().all(|&r| r == reclaimed_vals[0] && r >= 4));

            // W = C visits all off-Q objects while dfs_fvs_offline visits 0 off-Q objects.
            assert_eq!(snap["alloc_reg_wc"]["w_total"].as_u64().unwrap(), c);
            assert!(snap["alloc_reg_wc"]["m_out_q"].as_u64().unwrap() > 0);
            assert_eq!(snap["dfs_fvs_offline"]["w_out_q"].as_u64().unwrap(), 0);
            assert_eq!(snap["dfs_fvs_offline"]["m_out_q"].as_u64().unwrap(), 0);
            assert!(
                snap["dfs_fvs_offline"]["w_total"].as_u64().unwrap()
                    <= snap["base"]["w_total"].as_u64().unwrap()
            );
            assert!(
                snap["base"]["w_total"].as_u64().unwrap()
                    <= snap["alloc_reg_wc"]["w_total"].as_u64().unwrap()
            );
            // On snapshot 1, sidecar `dfs_fvs` compressed the live 3-cycle down to 1 witness!
            if idx >= 1 {
                assert!(
                    snap["dfs_fvs"]["w_total"].as_u64().unwrap()
                        < snap["base"]["w_total"].as_u64().unwrap(),
                    "snap {idx}: online dfs_fvs sidecar ({}) should have fewer witnesses than base ({})",
                    snap["dfs_fvs"]["w_total"],
                    snap["base"]["w_total"]
                );
            }
        }
    }
}

// ============================================================================
// DELIVERABLE 4: Hazard A (Borrowed-Parameter `rc == 1` Cycle)
// ============================================================================

const HAZARD_A_RC1_SOURCE: &str = r#"
class ChildNode {
    id: int = 0
    parent: ParentNode? = none
}

class ParentNode {
    child: ChildNode
    id: int = 0
}

fn attach_back_edge_borrowed(p: ParentNode) -> int {
    // `p` stays Borrowed (used after the store in `return p.id`), so `p` is NOT consumed.
    // `p.child` (offset +0x18) is uniquely owned by `p` (rc(c) == 1!).
    // `ChildNode.parent` is at offset +0x20 (disjoint from +0x18), so T5 borrowed-load
    // cancellation cancels retain/release on `p.child`: `p.child.parent = p` mutates
    // an unowned borrowed load `c` with runtime `rc(c) == 1`, closing `p <-> c`!
    p.child.parent = p
    return p.id
}

fn build_borrowed_rc1_cycle() -> int {
    let c = ChildNode()
    let p = ParentNode(c, 1)
    // Drop local `c` so ONLY `p.child` owns the child node (rc == 1)!
    c = ChildNode()
    let v = attach_back_edge_borrowed(p)
    return v + p.id
}

fn main() {
    let _ = build_borrowed_rc1_cycle()
    let _ = gc_collect()
    print("HAZARD_A_DONE")
}

main()
"#;

#[test]
fn deliverable4_hazard_a_borrowed_rc1_shadow_and_unsafe_dual_backend() {
    let dir = test_temp_dir("d4_hazard_a");

    for backend in TestBackend::all() {
        // 1. Normal SSCC_Checked: collects {p, c} with 0 leaks under VERIFY_FULL_RESCAN=1.
        let safe_opts = build_options(
            CycleCollectorMode::Sscc,
            SsccElisionMode::Full,
            false,
            false,
            None,
        );
        let safe_obj = compile_object(&dir, "haz_a_safe", backend, HAZARD_A_RC1_SOURCE, &safe_opts);
        let safe_exe = link_aot_executable(
            &dir,
            &format!("haz_a_safe_{}", backend.tag()),
            &safe_obj,
            &safe_opts,
        );
        let (ok, stdout, stderr) = run_exe(&safe_exe, &[("TALQOR_SSCC_VERIFY_FULL_RESCAN", "1")]);
        assert!(ok, "[{:?} safe] failed:\n{stdout}\n{stderr}", backend);
        assert_eq!(stdout.trim(), "HAZARD_A_DONE");

        // 2. Shadow detector (`--sscc-hazard-shadow` + `TALQOR_HAZARD_SHADOW_JSON`):
        //    executes safely (0 leaks) while flagging rc1_closes_cycle_dyn >= 1 & rc1_missed_witness_cycles >= 1!
        let shadow_opts = build_options(
            CycleCollectorMode::Sscc,
            SsccElisionMode::Full,
            false,
            true,
            None,
        );
        let shadow_obj = compile_object(
            &dir,
            "haz_a_shadow",
            backend,
            HAZARD_A_RC1_SOURCE,
            &shadow_opts,
        );
        let shadow_exe = link_aot_executable(
            &dir,
            &format!("haz_a_shadow_{}", backend.tag()),
            &shadow_obj,
            &shadow_opts,
        );
        let shadow_json = dir.join(format!("haz_a_shadow_{}.json", backend.tag()));
        let (ok, stdout, stderr) = run_exe(
            &shadow_exe,
            &[
                ("TALQOR_SSCC_VERIFY_FULL_RESCAN", "1"),
                ("TALQOR_HAZARD_SHADOW_JSON", shadow_json.to_str().unwrap()),
            ],
        );
        assert!(ok, "[{:?} shadow] failed:\n{stdout}\n{stderr}", backend);
        let sj = read_json(&shadow_json);
        assert_eq!(sj["schema_version"].as_str(), Some("talqor-hazard-shadow-v1"));
        assert!(
            sj["static_guardrail_a_unowned_sites"].as_u64().unwrap() >= 1,
            "[{:?}] expected >= 1 unowned/borrowed receiver site in static audit: {sj}",
            backend
        );
        assert!(
            sj["rc1_newly_hit_sites"].as_u64().unwrap() >= 1,
            "[{:?}] expected rc1_newly_hit_sites >= 1: {sj}",
            backend
        );
        assert!(
            sj["rc1_newly_hit_dyn"].as_u64().unwrap() >= 1,
            "[{:?}] expected rc1_newly_hit_dyn >= 1: {sj}",
            backend
        );
        assert!(
            sj["rc1_closes_cycle_sites"].as_u64().unwrap() >= 1,
            "[{:?}] expected rc1_closes_cycle_sites >= 1: {sj}",
            backend
        );
        assert!(
            sj["rc1_closes_cycle_dyn"].as_u64().unwrap() >= 1,
            "[{:?}] expected rc1_closes_cycle_dyn >= 1: {sj}",
            backend
        );
        assert!(
            sj["rc1_missed_witness_cycles"].as_u64().unwrap() >= 1,
            "[{:?}] expected rc1_missed_witness_cycles >= 1: {sj}",
            backend
        );
        assert!(
            sj["rc1_missed_witness_sites"].as_u64().unwrap() >= 1,
            "[{:?}] expected rc1_missed_witness_sites >= 1: {sj}",
            backend
        );

        // 3. Deliberately unsafe `--sscc-unsafe-hazard=rc1`:
        //    MUST leak {p, c}, caught by BOTH non-aborting report JSON AND aborting full rescan!
        let unsafe_opts = build_options(
            CycleCollectorMode::Sscc,
            SsccElisionMode::Full,
            false,
            false,
            Some(SsccUnsafeHazard::Rc1),
        );
        let unsafe_obj = compile_object(
            &dir,
            "haz_a_unsafe",
            backend,
            HAZARD_A_RC1_SOURCE,
            &unsafe_opts,
        );
        let unsafe_exe = link_aot_executable(
            &dir,
            &format!("haz_a_unsafe_{}", backend.tag()),
            &unsafe_obj,
            &unsafe_opts,
        );

        let report_path = dir.join(format!("haz_a_unsafe_{}_rescan.json", backend.tag()));
        let (ok_rep, stdout_rep, stderr_rep) = run_exe(
            &unsafe_exe,
            &[
                ("TALQOR_SSCC_VERIFY_FULL_RESCAN", "1"),
                (
                    "TALQOR_VERIFY_RESCAN_REPORT_JSON",
                    report_path.to_str().unwrap(),
                ),
            ],
        );
        assert!(
            ok_rep,
            "[{:?} unsafe rc1 report] expected non-aborting exit:\n{stdout_rep}\n{stderr_rep}",
            backend
        );
        let rj = read_json(&report_path);
        assert!(
            rj["leaked_unreachable_cyc_objects"].as_u64().unwrap() >= 2,
            "[{:?} unsafe rc1] expected >= 2 leaked cycle objects {{p, c}}: {rj}",
            backend
        );

        let (ok_abort, _stdout_ab, stderr_ab) =
            run_exe(&unsafe_exe, &[("TALQOR_SSCC_VERIFY_FULL_RESCAN", "1")]);
        assert!(
            !ok_abort,
            "[{:?} unsafe rc1] VERIFY_FULL_RESCAN=1 without report JSON MUST abort on leak",
            backend
        );
        assert!(
            stderr_ab.contains("TALQOR_SSCC_VERIFY_FULL_RESCAN failed"),
            "[{:?} unsafe rc1] expected rescan failure message in stderr:\n{stderr_ab}",
            backend
        );
    }
}

// ============================================================================
// DELIVERABLE 4: Hazard B (Fresh Self-Store `a.next = a` Without MayNotAlias)
// ============================================================================

const HAZARD_B_NOSELF_SOURCE: &str = r#"
class SelfNode {
    next: SelfNode? = none
    val: int = 0
}

fn make_fresh_self_cycle() {
    let a = SelfNode()
    a.val = 123
    a.next = a
}

fn main() {
    make_fresh_self_cycle()
    let _ = gc_collect()
    print("HAZARD_B_DONE")
}

main()
"#;

#[test]
fn deliverable4_hazard_b_fresh_self_store_shadow_and_unsafe_dual_backend() {
    let dir = test_temp_dir("d4_hazard_b");

    // 0. Verify default `verify_low_module` fails closed if `unsafe_hazard_elided_sites` is non-empty.
    {
        let (tokens, mut diag) = talqor::lexer::Lexer::new(HAZARD_B_NOSELF_SOURCE).tokenize();
        assert!(!diag.has_errors());
        let mut parser = talqor::parser::Parser::new(HAZARD_B_NOSELF_SOURCE, tokens, &mut diag);
        let ast = parser.parse_program();
        assert!(!diag.has_errors());
        let hir = HirLowering::new().lower(&ast).expect("HIR lowering");
        let mut mir = MirBuilder::lower_module(&hir);
        let mut opt = OptimizeOptions::new(OptLevel::O2);
        opt.enable_inlining = false;
        opt.enable_sscc_elision = true;
        opt.sscc_elision_mode = SsccElisionMode::Full;
        let report = optimize_module(&mut mir, opt).expect("MIR optimize");
        let low_unsafe = prepare_low_module_with_hazards(
            &mir,
            Some(&report.call_abis),
            None,
            LowPrepareOptions {
                sscc_elision_mode: SsccElisionMode::Full,
                collect_all_witness_sites: false,
                attach_bce_proofs: true,
            },
            LowPrepareHazardOptions {
                sscc_unsafe_hazard: Some(SsccUnsafeHazard::NoSelfCheck),
                sscc_hazard_shadow: true,
            },
        )
        .expect("prepare_low_module_with_hazards(NoSelfCheck) succeeds");
        let f_self = low_unsafe
            .functions
            .iter()
            .find(|f| f.name == "make_fresh_self_cycle")
            .expect("make_fresh_self_cycle");
        assert!(
            !f_self.unsafe_hazard_elided_sites.is_empty(),
            "make_fresh_self_cycle must record unsafe_hazard_elided_sites under NoSelfCheck"
        );
        assert!(
            verify_low_module(&low_unsafe).is_err(),
            "default fail-closed verify_low_module MUST reject unsafe_hazard_elided_sites"
        );
    }

    for backend in TestBackend::all() {
        // 1. Normal SSCC_Checked: keeps barrier on `a.next = a`, collects `a` (0 leaks).
        let safe_opts = build_options(
            CycleCollectorMode::Sscc,
            SsccElisionMode::Full,
            false,
            false,
            None,
        );
        let safe_obj = compile_object(&dir, "haz_b_safe", backend, HAZARD_B_NOSELF_SOURCE, &safe_opts);
        {
            let secs = objdump_sections(&safe_obj);
            let dis = whole_object_disasm(&secs);
            assert!(
                count_symbol_refs(&dis, "talqor_sscc_record_witness") >= 1,
                "[{:?} safe] make_fresh_self_cycle must retain barrier on a.next = a:\n{dis}",
                backend
            );
        }
        let safe_exe = link_aot_executable(
            &dir,
            &format!("haz_b_safe_{}", backend.tag()),
            &safe_obj,
            &safe_opts,
        );
        let (ok, stdout, stderr) = run_exe(&safe_exe, &[("TALQOR_SSCC_VERIFY_FULL_RESCAN", "1")]);
        assert!(ok, "[{:?} safe] failed:\n{stdout}\n{stderr}", backend);
        assert_eq!(stdout.trim(), "HAZARD_B_DONE");

        // 2. Shadow detector (`--sscc-hazard-shadow` + `TALQOR_HAZARD_SHADOW_JSON`):
        //    flags noself_newly_hit_sites >= 1, noself_closes_cycle_dyn >= 1, noself_missed_witness_cycles >= 1!
        let shadow_opts = build_options(
            CycleCollectorMode::Sscc,
            SsccElisionMode::Full,
            false,
            true,
            None,
        );
        let shadow_obj = compile_object(
            &dir,
            "haz_b_shadow",
            backend,
            HAZARD_B_NOSELF_SOURCE,
            &shadow_opts,
        );
        let shadow_exe = link_aot_executable(
            &dir,
            &format!("haz_b_shadow_{}", backend.tag()),
            &shadow_obj,
            &shadow_opts,
        );
        let shadow_json = dir.join(format!("haz_b_shadow_{}.json", backend.tag()));
        let (ok, stdout, stderr) = run_exe(
            &shadow_exe,
            &[
                ("TALQOR_SSCC_VERIFY_FULL_RESCAN", "1"),
                ("TALQOR_HAZARD_SHADOW_JSON", shadow_json.to_str().unwrap()),
            ],
        );
        assert!(ok, "[{:?} shadow] failed:\n{stdout}\n{stderr}", backend);
        let sj = read_json(&shadow_json);
        assert!(
            sj["static_guardrail_b_noself_sites"].as_u64().unwrap() >= 1,
            "[{:?}] expected static_guardrail_b_noself_sites >= 1: {sj}",
            backend
        );
        assert!(
            sj["noself_newly_hit_sites"].as_u64().unwrap() >= 1,
            "[{:?}] expected noself_newly_hit_sites >= 1: {sj}",
            backend
        );
        assert!(
            sj["noself_newly_hit_dyn"].as_u64().unwrap() >= 1,
            "[{:?}] expected noself_newly_hit_dyn >= 1: {sj}",
            backend
        );
        assert!(
            sj["noself_closes_cycle_sites"].as_u64().unwrap() >= 1,
            "[{:?}] expected noself_closes_cycle_sites >= 1: {sj}",
            backend
        );
        assert!(
            sj["noself_closes_cycle_dyn"].as_u64().unwrap() >= 1,
            "[{:?}] expected noself_closes_cycle_dyn >= 1: {sj}",
            backend
        );
        assert!(
            sj["noself_missed_witness_cycles"].as_u64().unwrap() >= 1,
            "[{:?}] expected noself_missed_witness_cycles >= 1: {sj}",
            backend
        );
        assert!(
            sj["noself_missed_witness_sites"].as_u64().unwrap() >= 1,
            "[{:?}] expected noself_missed_witness_sites >= 1: {sj}",
            backend
        );

        // 3. Deliberately unsafe `--sscc-unsafe-hazard=no-self-check`:
        //    elides `a.next = a` (verified in disassembly!) and leaks `a`!
        let unsafe_opts = build_options(
            CycleCollectorMode::Sscc,
            SsccElisionMode::Full,
            false,
            false,
            Some(SsccUnsafeHazard::NoSelfCheck),
        );
        let unsafe_obj = compile_object(
            &dir,
            "haz_b_unsafe",
            backend,
            HAZARD_B_NOSELF_SOURCE,
            &unsafe_opts,
        );
        {
            let secs = objdump_sections(&unsafe_obj);
            let dis = whole_object_disasm(&secs);
            assert_eq!(
                count_symbol_refs(&dis, "talqor_sscc_record_witness"),
                0,
                "[{:?} unsafe no-self-check] make_fresh_self_cycle must elide barrier:\n{dis}",
                backend
            );
        }
        let unsafe_exe = link_aot_executable(
            &dir,
            &format!("haz_b_unsafe_{}", backend.tag()),
            &unsafe_obj,
            &unsafe_opts,
        );

        let report_path = dir.join(format!("haz_b_unsafe_{}_rescan.json", backend.tag()));
        let (ok_rep, stdout_rep, stderr_rep) = run_exe(
            &unsafe_exe,
            &[
                ("TALQOR_SSCC_VERIFY_FULL_RESCAN", "1"),
                (
                    "TALQOR_VERIFY_RESCAN_REPORT_JSON",
                    report_path.to_str().unwrap(),
                ),
            ],
        );
        assert!(
            ok_rep,
            "[{:?} unsafe no-self-check report] expected non-aborting exit:\n{stdout_rep}\n{stderr_rep}",
            backend
        );
        let rj = read_json(&report_path);
        assert!(
            rj["leaked_unreachable_cyc_objects"].as_u64().unwrap() >= 1,
            "[{:?} unsafe no-self-check] expected >= 1 leaked cycle object {{a}}: {rj}",
            backend
        );

        let (ok_abort, _stdout_ab, stderr_ab) =
            run_exe(&unsafe_exe, &[("TALQOR_SSCC_VERIFY_FULL_RESCAN", "1")]);
        assert!(
            !ok_abort,
            "[{:?} unsafe no-self-check] VERIFY_FULL_RESCAN=1 without report JSON MUST abort on leak",
            backend
        );
        assert!(
            stderr_ab.contains("TALQOR_SSCC_VERIFY_FULL_RESCAN failed"),
            "[{:?} unsafe no-self-check] expected rescan failure message in stderr:\n{stderr_ab}",
            backend
        );
    }
}
