//! Total-Allocation Byte Backstop & Compile-Stage Timing Suite (Cranelift JIT/AOT + LLVM 18 AOT):
//!
//! 1. **Total-Allocated-Bytes Backstop (`--sscc-total-alloc-backstop=<bytes>` /
//!    `TALQOR_SSCC_TOTAL_ALLOC_BACKSTOP_BYTES` / `TALQOR_SSCC_TOTAL_ALLOC_BACKSTOP`)**:
//!    - Unit verification of `parse_byte_size_spec` (plain bytes & KiB/MiB/GiB suffixes).
//!    - Backstop `= 0` never latches `PENDING_GC_KIND`; `W == ∅` resets accumulator to `0`.
//!    - Cycle creation -> root drop (`W != ∅`, `U(σ) != ∅`) -> purely acyclic allocation
//!      stream (`String` + `list[int]` + `Vector` + acyclic `class`, `0` cycle-capable allocs):
//!      * With backstop `= 0`: `0` mid-run `MajorGC`s fire; 100% of cyclic garbage stays
//!        retained until final exit `gc_collect()`.
//!      * With backstop `= 256KiB` (both CLI/ABI config & env var override): mid-run
//!        `MajorGC` automatically fires within bounded acyclic bytes, reclaims 100% of
//!        unreachable cyclic objects mid-run (`EXIT_RECLAIMED == 0`), and passes
//!        `TALQOR_SSCC_VERIFY_FULL_RESCAN=1` with `0` missed garbage across BOTH
//!        Cranelift JIT/AOT and LLVM 18 AOT!
//!
//! 2. **Deferred Allocation Latching & `gc_collect_if_pending()` Request-Boundary Flush**:
//!    - Inside `GcStoreDeferGuard::enter(false)` (simulating `mu_4..mu_5`), acyclic
//!      allocations exceeding the backstop latch `PendingGcKind::Major` without running GC;
//!      `talqor_gc_collect_if_pending()` returns `0` while deferred, then returns `1` at
//!      `GC_DEFER_DEPTH == 0` (reclaiming 100% of cyclic garbage) and `0` on subsequent call.
//!    - End-to-end `.tq` `gc_collect_if_pending()` builtin executes identically on
//!      Cranelift JIT/AOT and LLVM 18 AOT.
//!
//! 3. **`--no-low-verifier` Ablation & `LowPrepareTimings`**:
//!    - Verifies Tier 1 (`--sscc-elision=none --no-low-verifier`), Tier 2
//!      (`--sscc-elision=full --no-low-verifier`), and Tier 3 (`--sscc-elision=full`,
//!      default production `LowVerifier` enabled) record exact `LowPrepareTimings`
//!      across both `verify_persistent_ir` (Call 1) and `codegen` (Call 2).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;

use serde_json::Value;
use talqor::mir::opt::{OptLevel, OptimizeOptions};
use talqor::runtime;
#[cfg(feature = "runtime-counters")]
use talqor::RuntimeCountersOutput;
use talqor::{
    CompilationOptions, CycleCollectorMode, GcAdjMode, SsccCascadeMode, SsccElisionMode,
    SsccMajorBudgetMode,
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
    static RT_LIB: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
    RT_LIB
        .get_or_init(|| {
            let root = repo_root();
            let cargo_bin = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
            let status = Command::new(&cargo_bin)
                .args(["build", "-p", "talqor-rt"])
                .current_dir(&root)
                .status()
                .unwrap_or_else(|e| panic!("failed to invoke {cargo_bin} build -p talqor-rt: {e}"));
            assert!(status.success(), "cargo build -p talqor-rt failed");

            let mut candidates = Vec::new();
            if let Ok(target_dir) = std::env::var("CARGO_TARGET_DIR") {
                let td = PathBuf::from(target_dir);
                candidates.push(td.join("debug/talqor_rt.lib"));
                candidates.push(td.join("debug/libtalqor_rt.a"));
                candidates.push(td.join("release/talqor_rt.lib"));
                candidates.push(td.join("release/libtalqor_rt.a"));
            }
            candidates.extend([
                root.join("target/debug/talqor_rt.lib"),
                root.join("target/debug/libtalqor_rt.a"),
                root.join("target/release/talqor_rt.lib"),
                root.join("target/release/libtalqor_rt.a"),
            ]);
            for p in &candidates {
                if p.exists() {
                    return p.clone();
                }
            }
            panic!(
                "could not locate prebuilt talqor_rt static library in {:?}",
                candidates
            );
        })
        .clone()
}

fn test_temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("talqor_fix7b_{}_{}", std::process::id(), tag));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create test temp dir");
    dir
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

fn build_sscc_options(backstop_bytes: u64) -> CompilationOptions {
    let mut opts = CompilationOptions::build_defaults();
    opts.optimize = OptimizeOptions::new(OptLevel::O2);
    opts.optimize.enable_sscc_elision = true;
    opts.optimize.sscc_elision_mode = SsccElisionMode::Full;
    opts.runtime.cycle_collector = CycleCollectorMode::Sscc;
    opts.runtime.gc_adj_mode = GcAdjMode::Csr;
    opts.runtime.sscc_major_budget = SsccMajorBudgetMode::Coupled;
    opts.runtime.sscc_cascade = SsccCascadeMode::DirtySeed;
    // Keep cycle-capable budget high so only the total-alloc backstop can fire mid-run.
    opts.runtime.gc_budget_bytes = 4 * 1024 * 1024;
    opts.runtime.sscc_total_alloc_backstop_bytes = backstop_bytes;
    opts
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
    let total_backstop = opts.runtime.sscc_total_alloc_backstop_bytes_abi_i64();
    let unsafe_hazard = opts.runtime.sscc_unsafe_hazard_abi_i64();

    let wrapper_src = format!(
        r#"extern "C" {{
    fn talqor_rt_configure(cycle_collector: i64, allocator: i64, compact_list: i64);
    fn talqor_rt_configure_sscc(compress_scc: i64, diag_cycles: i64);
    fn talqor_rt_configure_sscc_ext(compress_fvs: i64, adj_mode: i64);
    fn talqor_rt_configure_sscc_schedule(major_budget_mode: i64, fixed_alloc_interval: i64, minor_backoff: i64);
    fn talqor_rt_configure_gc_budget(budget_objects: i64, budget_bytes: i64, sscc_cascade_mode: i64);
    fn talqor_rt_configure_sscc_total_alloc_backstop(backstop_bytes: i64);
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
        talqor_rt_configure_sscc_total_alloc_backstop({total_backstop});
        talqor_rt_configure_sscc_hazard({unsafe_hazard});
        talqor_rt_apply_env_overrides();
        __talqor_main();
        talqor_rt_finalize();
    }}
}}
"#
    );
    fs::write(&wrapper_rs, wrapper_src).expect("write AOT wrapper");

    let mut link_cmd = Command::new("rustc");
    link_cmd
        .args(["--edition=2021", "--crate-type=bin", "-C", "opt-level=2"])
        .arg(&wrapper_rs)
        .arg("-o")
        .arg(&exe_path)
        .arg("-C")
        .arg(format!("link-arg={}", obj_path.display()))
        .arg("-C")
        .arg(format!("link-arg={}", rt_lib.display()));
    #[cfg(target_os = "linux")]
    link_cmd.args(["-C", "relocation-model=static"]);
    let link_out = link_cmd.output().expect("invoke rustc linker");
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

fn parse_tagged_i64(stdout: &str, key: &str) -> i64 {
    for line in stdout.lines() {
        let mut parts = line.split_whitespace();
        if parts.next() == Some(key) {
            if let Some(val) = parts.next() {
                return val
                    .parse::<i64>()
                    .unwrap_or_else(|e| panic!("bad {key} int '{val}': {e}\nstdout:\n{stdout}"));
            }
        }
    }
    panic!("missing '{key}' line in stdout:\n{stdout}");
}

fn read_json(path: &Path) -> Value {
    let raw = fs::read_to_string(path)
        .unwrap_or_else(|e| panic!("failed to read JSON '{}': {e}", path.display()));
    serde_json::from_str(&raw)
        .unwrap_or_else(|e| panic!("invalid JSON in '{}': {e}\ncontent:\n{raw}", path.display()))
}

// ============================================================================
// Purely-Acyclic Stream After Cyclic Ring Detachment (0 cycle-capable allocs)
// ============================================================================

const ACYCLIC_STREAM_AFTER_CYCLE_SOURCE: &str = r#"
class RingNode {
    id: int
    next: RingNode? = none
    prev: RingNode? = none

    fn _init(id: int) {
        self.id = id
        self.next = none
        self.prev = none
    }
}

class AcyclicDto {
    req_id: int
    score: int
    label: str
    payload: list[int]

    fn _init(req_id: int, score: int, label: str, payload: list[int]) {
        self.req_id = req_id
        self.score = score
        self.label = label
        self.payload = payload
    }
}

fn build_ring(count: int) -> RingNode {
    let head = RingNode(1)
    let cur = head
    let i = 1
    while i < count {
        let n = RingNode(i + 1)
        cur.next = n
        n.prev = cur
        cur = n
        i += 1
    }
    cur.next = head
    head.prev = cur
    return head
}

fn serve_acyclic_request(req_id: int) -> int {
    let buf: list[int] = [0; 128]
    let acc = req_id
    let j = 0
    while j < 128 {
        let v = (req_id + j * 7) & 511
        buf[j] = v
        acc += v
        j += 4
    }
    let fbuf: list[float] = [1.0; 32]
    let vec_scaled = vector_scale(vector_from_list(fbuf), 1.5)
    let label = "acyc-req-" + str(req_id)
    let dto = AcyclicDto(req_id, acc, label, buf)
    return dto.score + str_byte_len(dto.label) + len(dto.payload) + int(vector_sum(vec_scaled))
}

fn main_workload() {
    // 1. Create a 512-node doubly-linked cycle (512 * 48 B = 24,576 B << 4 MiB cycle budget).
    let ring: RingNode? = build_ring(512)
    // 2. Drop the sole root so W != ∅ and all 512 RingNodes become unreachable cyclic garbage.
    ring = none

    // 3. Allocate ~1.5 MiB of strictly acyclic objects (list[int], list[float], Vector, str, AcyclicDto).
    //    ZERO cycle-capable allocations occur in this loop!
    let checksum = 0
    let r = 0
    while r < 600 {
        checksum = (checksum + serve_acyclic_request(r)) & 1073741823
        r += 1
    }
    let pending_ran = gc_collect_if_pending()
    let exit_reclaimed = gc_collect()
    print("CHECKSUM", checksum)
    print("PENDING_RAN", pending_ran)
    print("EXIT_RECLAIMED", exit_reclaimed)
}

main_workload()
"#;

fn jit_assert_source(expected_exit_reclaimed: i64) -> String {
    format!(
        r#"
class RingNode {{
    id: int
    next: RingNode? = none
    prev: RingNode? = none

    fn _init(id: int) {{
        self.id = id
        self.next = none
        self.prev = none
    }}
}}

class AcyclicDto {{
    req_id: int
    score: int
    label: str
    payload: list[int]

    fn _init(req_id: int, score: int, label: str, payload: list[int]) {{
        self.req_id = req_id
        self.score = score
        self.label = label
        self.payload = payload
    }}
}}

fn build_ring(count: int) -> RingNode {{
    let head = RingNode(1)
    let cur = head
    let i = 1
    while i < count {{
        let n = RingNode(i + 1)
        cur.next = n
        n.prev = cur
        cur = n
        i += 1
    }}
    cur.next = head
    head.prev = cur
    return head
}}

fn serve_acyclic_request(req_id: int) -> int {{
    let buf: list[int] = [0; 128]
    let acc = req_id
    let j = 0
    while j < 128 {{
        let v = (req_id + j * 7) & 511
        buf[j] = v
        acc += v
        j += 4
    }}
    let fbuf: list[float] = [1.0; 32]
    let vec_scaled = vector_scale(vector_from_list(fbuf), 1.5)
    let label = "acyc-req-" + str(req_id)
    let dto = AcyclicDto(req_id, acc, label, buf)
    return dto.score + str_byte_len(dto.label) + len(dto.payload) + int(vector_sum(vec_scaled))
}}

fn main_workload() {{
    let ring: RingNode? = build_ring(512)
    ring = none
    let checksum = 0
    let r = 0
    while r < 600 {{
        checksum = (checksum + serve_acyclic_request(r)) & 1073741823
        r += 1
    }}
    let _p = gc_collect_if_pending()
    let exit_reclaimed = gc_collect()
    if exit_reclaimed != {expected_exit_reclaimed} {{
        giveup "unexpected exit_reclaimed count"
    }}
    if checksum == 0 {{
        giveup "unexpected zero checksum"
    }}
}}

main_workload()
"#
    )
}

// ============================================================================
// TEST 1: Byte-Size Parser Unit Test
// ============================================================================

#[test]
fn parse_byte_size_spec_supports_plain_and_unit_suffixes() {
    assert_eq!(runtime::parse_byte_size_spec("0"), Some(0));
    assert_eq!(runtime::parse_byte_size_spec("4096"), Some(4096));
    assert_eq!(runtime::parse_byte_size_spec("4096B"), Some(4096));
    assert_eq!(runtime::parse_byte_size_spec("256KiB"), Some(256 * 1024));
    assert_eq!(runtime::parse_byte_size_spec("256k"), Some(256 * 1024));
    assert_eq!(runtime::parse_byte_size_spec("4MiB"), Some(4 * 1024 * 1024));
    assert_eq!(runtime::parse_byte_size_spec("16m"), Some(16 * 1024 * 1024));
    assert_eq!(
        runtime::parse_byte_size_spec("1GiB"),
        Some(1024 * 1024 * 1024)
    );
    assert_eq!(runtime::parse_byte_size_spec("10KB"), Some(10_000));
    assert_eq!(runtime::parse_byte_size_spec("2MB"), Some(2_000_000));
    assert_eq!(runtime::parse_byte_size_spec(""), None);
    assert_eq!(runtime::parse_byte_size_spec("-1"), None);
    assert_eq!(runtime::parse_byte_size_spec("4TiB"), None);
    assert_eq!(runtime::parse_byte_size_spec("abc"), None);
}

// ============================================================================
// TEST 2: Deferred Allocation Latching + gc_collect_if_pending() Runtime Unit
// ============================================================================

#[test]
fn deferred_allocation_latching_and_gc_collect_if_pending_flush() {
    let _jit = JIT_LOCK.lock().unwrap();

    // Configure SSCC with a large cycle-capable budget and small 16 KiB total-alloc backstop.
    runtime::talqor_rt_configure(
        runtime::CYCLE_COLLECTOR_SSCC,
        runtime::ALLOCATOR_SLAB,
        runtime::COMPACT_LIST_ON,
    );
    runtime::talqor_rt_configure_gc_budget(0, 16 * 1024 * 1024, runtime::SSCC_CASCADE_DIRTY_SEED);
    runtime::talqor_rt_configure_sscc_total_alloc_backstop(0);
    runtime::runtime_counters_reset();
    #[cfg(feature = "runtime-counters")]
    runtime::runtime_counters_set_enabled(true);

    // 1. With backstop = 0, acyclic allocations never latch PENDING_GC_KIND.
    for _ in 0..32 {
        let s = runtime::talqor_str_from_int(123456789);
        runtime::talqor_arc_release(runtime::TAG_STRING, s);
    }
    assert!(!runtime::runtime_has_pending_gc());
    assert_eq!(runtime::talqor_gc_collect_if_pending(), 0);

    // 2. With backstop = 16 KiB and W == ∅, accumulator stays 0 and never latches.
    runtime::talqor_rt_configure_sscc_total_alloc_backstop(16 * 1024);
    for _ in 0..64 {
        let xs = runtime::talqor_typed_list_with_capacity(runtime::TAG_INT, 128);
        runtime::talqor_arc_release(runtime::TAG_LIST, xs);
    }
    assert_eq!(runtime::runtime_sscc_total_alloc_bytes_since_gc(), 0);
    assert!(!runtime::runtime_has_pending_gc());
    assert_eq!(runtime::talqor_gc_collect_if_pending(), 0);

    // 3. Build a 2-node detached cycle (W != ∅, U(σ) == {a, b}) using dynamic objects.
    let a = runtime::talqor_obj_new(9901, 1);
    let b = runtime::talqor_obj_new(9901, 1);
    runtime::talqor_obj_set(a, 0, b);
    runtime::talqor_obj_set_tag(a, 0, runtime::TAG_OBJECT);
    runtime::talqor_sscc_record_witness(runtime::TAG_OBJECT, a);
    runtime::talqor_obj_set(b, 0, a);
    runtime::talqor_obj_set_tag(b, 0, runtime::TAG_OBJECT);
    runtime::talqor_sscc_record_witness(runtime::TAG_OBJECT, b);
    // Drop both external stack roots; cycle remains alive via mutual refs (rc == 1 each).
    runtime::talqor_arc_release(runtime::TAG_OBJECT, a);
    runtime::talqor_arc_release(runtime::TAG_OBJECT, b);

    #[cfg(feature = "runtime-counters")]
    let before_defer = runtime::runtime_counters_snapshot();

    // 4. Inside a no-flush store-defer window (simulating mu_4..mu_5):
    //    allocate > 32 KiB of purely acyclic String + list[int] + Vector.
    //    Backstop MUST latch PendingGcKind::Major without running GC mid-defer!
    runtime::with_gc_store_defer_no_flush(|| {
        for i in 0..40 {
            let xs = runtime::talqor_typed_list_with_capacity(runtime::TAG_INT, 128);
            runtime::talqor_typed_list_push_i64(xs, i);
            let s = runtime::talqor_str_from_int(i);
            let v = runtime::talqor_vec_with_capacity(32);
            runtime::talqor_vec_push(v, i as f64);
            runtime::talqor_arc_release(runtime::TAG_LIST, xs);
            runtime::talqor_arc_release(runtime::TAG_STRING, s);
            runtime::talqor_arc_release(runtime::TAG_VECTOR, v);
        }
        assert!(
            runtime::runtime_has_pending_gc(),
            "expected backstop to latch PendingGcKind::Major while deferred"
        );
        // Must NOT flush while GC_DEFER_DEPTH > 0!
        assert_eq!(runtime::talqor_gc_collect_if_pending(), 0);
        assert!(runtime::runtime_has_pending_gc());
    });

    // Still latched immediately after exiting the no-flush defer window!
    #[cfg(feature = "runtime-counters")]
    {
        let after_defer = runtime::runtime_counters_snapshot();
        assert_eq!(
            after_defer.gc_midrun_major_collects - before_defer.gc_midrun_major_collects,
            0,
            "no MajorGC may execute inside GcStoreDeferGuard(false)"
        );
    }
    assert!(
        runtime::runtime_has_pending_gc(),
        "PendingGcKind::Major must remain latched until safe-point flush"
    );

    // 5. Explicit request-boundary flush via `talqor_gc_collect_if_pending()`.
    assert_eq!(
        runtime::talqor_gc_collect_if_pending(),
        1,
        "gc_collect_if_pending() must return 1 when a pending collection ran"
    );
    assert!(!runtime::runtime_has_pending_gc());
    assert_eq!(runtime::runtime_sscc_total_alloc_bytes_since_gc(), 0);

    // Both cyclic objects were already reclaimed mid-run -> explicit gc_collect() finds 0.
    assert_eq!(
        runtime::talqor_gc_collect(),
        0,
        "expected 0 cyclic objects left after gc_collect_if_pending() flushed MajorGC"
    );

    #[cfg(feature = "runtime-counters")]
    {
        let after_flush = runtime::runtime_counters_snapshot();
        assert_eq!(
            after_flush.gc_midrun_major_collects - before_defer.gc_midrun_major_collects,
            1,
            "expected exactly 1 mid-run MajorGC fired by gc_collect_if_pending()"
        );
        assert_eq!(
            after_flush.gc_midrun_cycles_reclaimed - before_defer.gc_midrun_cycles_reclaimed,
            2,
            "expected both cyclic objects to be reclaimed mid-run"
        );
    }

    // Second call with nothing pending returns 0 immediately.
    assert_eq!(runtime::talqor_gc_collect_if_pending(), 0);

    // Cleanup runtime globals back to defaults.
    #[cfg(feature = "runtime-counters")]
    runtime::runtime_counters_set_enabled(false);
    runtime::talqor_rt_configure_sscc_total_alloc_backstop(0);
    runtime::talqor_rt_configure_gc_budget(0, 0, runtime::SSCC_CASCADE_DIRTY_SEED);
    runtime::talqor_rt_configure(
        runtime::CYCLE_COLLECTOR_BR_FIXED,
        runtime::ALLOCATOR_SLAB,
        runtime::COMPACT_LIST_ON,
    );
}

// ============================================================================
// TEST 3: Cranelift JIT End-to-End Backstop Off vs On (Purely Acyclic Stream)
// ============================================================================

#[test]
fn cranelift_jit_total_alloc_backstop_off_vs_on() {
    let _jit = JIT_LOCK.lock().unwrap();

    // 1. Backstop OFF (= 0): 0 mid-run MajorGCs; all 512 cyclic nodes survive until exit gc_collect().
    #[allow(unused_mut)]
    let mut opts_off = build_sscc_options(0);
    #[cfg(feature = "runtime-counters")]
    {
        opts_off.runtime_counters = RuntimeCountersOutput::Json;
    }
    talqor::run_source_with_options(&jit_assert_source(512), opts_off)
        .expect("Cranelift JIT backstop=0 run failed");
    #[cfg(feature = "runtime-counters")]
    {
        let snap_off = runtime::runtime_counters_snapshot();
        assert_eq!(
            snap_off.gc_midrun_major_collects, 0,
            "backstop=0 must not fire mid-run MajorGC during purely acyclic stream"
        );
        assert_eq!(
            snap_off.gc_midrun_cycles_reclaimed, 0,
            "backstop=0 must leave cyclic garbage retained until exit"
        );
        assert!(
            snap_off.gc_cycles_reclaimed >= 512,
            "expected exit gc_collect() to reclaim all 512 RingNodes, got {}",
            snap_off.gc_cycles_reclaimed
        );
    }

    // 2. Backstop ON (= 256 KiB): mid-run MajorGC automatically fires during acyclic stream,
    //    reclaims all 512 unreachable RingNodes mid-run (exit_reclaimed == 0), and passes VERIFY_FULL_RESCAN!
    #[allow(unused_mut)]
    let mut opts_on = build_sscc_options(256 * 1024);
    #[cfg(feature = "runtime-counters")]
    {
        opts_on.runtime_counters = RuntimeCountersOutput::Json;
    }
    runtime::runtime_set_sscc_verify_full_rescan(true);
    let res = talqor::run_source_with_options(&jit_assert_source(0), opts_on);
    runtime::runtime_set_sscc_verify_full_rescan(false);
    res.expect("Cranelift JIT backstop=256KiB run failed");

    #[cfg(feature = "runtime-counters")]
    {
        let snap_on = runtime::runtime_counters_snapshot();
        assert!(
            snap_on.gc_midrun_major_collects >= 1,
            "backstop=256KiB must automatically trigger >= 1 mid-run MajorGC, got {}",
            snap_on.gc_midrun_major_collects
        );
        assert_eq!(
            snap_on.gc_midrun_cycles_reclaimed, 512,
            "backstop=256KiB must reclaim 100% of unreachable cyclic RingNodes mid-run, got {}",
            snap_on.gc_midrun_cycles_reclaimed
        );
    }
}

// ============================================================================
// TEST 4: Dual-Backend AOT (Cranelift + LLVM 18) Backstop + Env Override + Rescan
// ============================================================================

#[test]
fn dual_backend_aot_total_alloc_backstop_and_rescan_soundness() {
    let dir = test_temp_dir("dual_aot_backstop");
    let mut ref_checksum: Option<i64> = None;

    for backend in TestBackend::all() {
        // Binary A: compiled with backstop = 0 (toggled via env var at runtime).
        let opts_zero = build_sscc_options(0);
        let obj_zero = compile_object(
            &dir,
            "acyc_env",
            backend,
            ACYCLIC_STREAM_AFTER_CYCLE_SOURCE,
            &opts_zero,
        );
        let exe_zero = link_aot_executable(
            &dir,
            &format!("acyc_env_{}", backend.tag()),
            &obj_zero,
            &opts_zero,
        );

        // Run A1: backstop = 0 -> cyclic garbage stays retained until exit gc_collect().
        let rescan_off = dir.join(format!("rescan_off_{}.json", backend.tag()));
        let (ok, stdout, stderr) = run_exe(
            &exe_zero,
            &[
                ("TALQOR_SSCC_TOTAL_ALLOC_BACKSTOP_BYTES", "0"),
                ("TALQOR_SSCC_VERIFY_FULL_RESCAN", "1"),
                (
                    "TALQOR_VERIFY_RESCAN_REPORT_JSON",
                    rescan_off.to_str().unwrap(),
                ),
            ],
        );
        assert!(
            ok,
            "[{}] backstop=0 AOT run failed:\nstdout:\n{stdout}\nstderr:\n{stderr}",
            backend.tag()
        );
        let chk_off = parse_tagged_i64(&stdout, "CHECKSUM");
        let exit_off = parse_tagged_i64(&stdout, "EXIT_RECLAIMED");
        let pending_off = parse_tagged_i64(&stdout, "PENDING_RAN");
        assert_eq!(pending_off, 0);
        assert_eq!(
            exit_off, 512,
            "[{}] backstop=0 should retain all 512 cyclic nodes until exit gc_collect()",
            backend.tag()
        );
        match ref_checksum {
            None => ref_checksum = Some(chk_off),
            Some(expected) => assert_eq!(chk_off, expected, "checksum mismatch across backends"),
        }

        // Run A2: backstop = 256KiB via TALQOR_SSCC_TOTAL_ALLOC_BACKSTOP alias ->
        //         mid-run MajorGC fires automatically during acyclic stream, 0 retained at exit!
        let rescan_on = dir.join(format!("rescan_on_{}.json", backend.tag()));
        let (ok, stdout, stderr) = run_exe(
            &exe_zero,
            &[
                ("TALQOR_SSCC_TOTAL_ALLOC_BACKSTOP", "256KiB"),
                ("TALQOR_SSCC_VERIFY_FULL_RESCAN", "1"),
                (
                    "TALQOR_VERIFY_RESCAN_REPORT_JSON",
                    rescan_on.to_str().unwrap(),
                ),
            ],
        );
        assert!(
            ok,
            "[{}] backstop=256KiB (env) AOT run failed:\nstdout:\n{stdout}\nstderr:\n{stderr}",
            backend.tag()
        );
        assert_eq!(parse_tagged_i64(&stdout, "CHECKSUM"), ref_checksum.unwrap());
        assert_eq!(
            parse_tagged_i64(&stdout, "EXIT_RECLAIMED"),
            0,
            "[{}] backstop=256KiB must reclaim 100% of cyclic garbage mid-run (0 left for exit)",
            backend.tag()
        );
        let report = read_json(&rescan_on);
        assert_eq!(report["leaked_unreachable_cyc_objects"].as_u64(), Some(0));
        assert_eq!(report["total_dangling_witnesses"].as_u64(), Some(0));
        assert_eq!(report["total_underflow_nodes"].as_u64(), Some(0));

        // Binary B: backstop baked at compile time via talqor_rt_configure_sscc_total_alloc_backstop(262144).
        let opts_baked = build_sscc_options(256 * 1024);
        let obj_baked = compile_object(
            &dir,
            "acyc_baked",
            backend,
            ACYCLIC_STREAM_AFTER_CYCLE_SOURCE,
            &opts_baked,
        );
        let exe_baked = link_aot_executable(
            &dir,
            &format!("acyc_baked_{}", backend.tag()),
            &obj_baked,
            &opts_baked,
        );
        let (ok, stdout, stderr) = run_exe(
            &exe_baked,
            &[("TALQOR_SSCC_VERIFY_FULL_RESCAN", "1")],
        );
        assert!(
            ok,
            "[{}] backstop=256KiB (baked) AOT run failed:\nstdout:\n{stdout}\nstderr:\n{stderr}",
            backend.tag()
        );
        assert_eq!(parse_tagged_i64(&stdout, "CHECKSUM"), ref_checksum.unwrap());
        assert_eq!(
            parse_tagged_i64(&stdout, "EXIT_RECLAIMED"),
            0,
            "[{}] baked backstop=256KiB must reclaim 100% of cyclic garbage mid-run",
            backend.tag()
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

// ============================================================================
// TEST 5: Experiment B `--no-low-verifier` & `LowPrepareTimings` 3-Tier Smoke
// ============================================================================

#[test]
fn compile_timings_and_no_low_verifier_three_tier_smoke() {
    let dir = test_temp_dir("compile_timings_3tier");

    // Tier 1: SSCC witness elision disabled + LowVerifier disabled.
    let mut tier1 = build_sscc_options(0);
    tier1.optimize = OptimizeOptions::new(OptLevel::O2)
        .with_sscc_elision_mode(SsccElisionMode::Off)
        .with_skip_low_verifier(true);
    let _ = compile_object(
        &dir,
        "tier1",
        TestBackend::Cranelift,
        ACYCLIC_STREAM_AFTER_CYCLE_SOURCE,
        &tier1,
    );
    let t1 = talqor::snapshot_last_compile_timings();
    assert_eq!(t1.verify_persistent_ir.low_verify_us, 0);
    assert_eq!(t1.codegen.low_verify_us, 0);

    // Tier 2: SSCC witness analysis enabled + LowVerifier disabled.
    let mut tier2 = build_sscc_options(0);
    tier2.optimize = OptimizeOptions::new(OptLevel::O2)
        .with_sscc_elision_mode(SsccElisionMode::Full)
        .with_skip_low_verifier(true);
    let _ = compile_object(
        &dir,
        "tier2",
        TestBackend::Cranelift,
        ACYCLIC_STREAM_AFTER_CYCLE_SOURCE,
        &tier2,
    );
    let t2 = talqor::snapshot_last_compile_timings();
    assert_eq!(t2.verify_persistent_ir.low_verify_us, 0);
    assert_eq!(t2.codegen.low_verify_us, 0);

    // Tier 3 (default production): full SSCC analysis + LowVerifier enabled.
    let tier3 = build_sscc_options(0);
    assert!(!tier3.optimize.skip_low_verifier);
    assert!(!tier3.codegen_runtime_config().skip_low_verifier);
    let _ = compile_object(
        &dir,
        "tier3",
        TestBackend::Cranelift,
        ACYCLIC_STREAM_AFTER_CYCLE_SOURCE,
        &tier3,
    );
    let t3 = talqor::snapshot_last_compile_timings();
    assert!(
        t3.total_low_prepare_us() > 0,
        "expected non-zero LowPrepareTimings in Tier 3, got {:?}",
        t3
    );

    let _ = fs::remove_dir_all(&dir);
}
