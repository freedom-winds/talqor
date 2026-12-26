//! Runtime — C ABI functions called by compiled Talqor code.
//!
//! Per tech route S6, the runtime is lightweight and provides only
//! language-essential capabilities. These functions are registered as
//! symbols in the Cranelift JIT module.
//!
//! Phase 2: objects, collections, closures, iterators, exceptions.

use std::alloc::{alloc, alloc_zeroed, dealloc, handle_alloc_error, Layout};
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet, VecDeque};
use std::fmt::Write as _;
use std::hash::{BuildHasherDefault, Hasher};
use std::mem::{align_of, size_of};
use std::path::{Path, PathBuf};
use std::ptr::NonNull;
#[cfg(not(test))]
use std::sync::atomic::AtomicI64;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{OnceLock, RwLock};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use sha1::Sha1;
use sha2::{Digest, Sha256};

#[path = "runtime_tensor.rs"]
mod runtime_tensor;
pub use runtime_tensor::*;

#[path = "runtime_sscc.rs"]
pub mod runtime_sscc;
pub use runtime_sscc::*;

// ---------------------------------------------------------------------------
// Fast pointer / pair hashers (zero external crates)
// ---------------------------------------------------------------------------

#[derive(Default)]
struct PtrHasher(u64);

impl Hasher for PtrHasher {
    #[inline(always)]
    fn write(&mut self, bytes: &[u8]) {
        let mut h = self.0;
        for &b in bytes {
            h = h.wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(b as u64);
        }
        self.0 = h;
    }

    #[inline(always)]
    fn write_usize(&mut self, i: usize) {
        self.0 = (self.0 ^ ((i as u64) >> 3)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }

    #[inline(always)]
    fn write_i64(&mut self, i: i64) {
        self.0 = self
            .0
            .wrapping_mul(0x9e37_79b9_7f4a_7c15)
            .wrapping_add(i as u64);
    }

    #[inline(always)]
    fn finish(&self) -> u64 {
        self.0 ^ (self.0 >> 32)
    }
}

type FastPtrSet = HashSet<usize, BuildHasherDefault<PtrHasher>>;
type FastPtrMap<V> = HashMap<usize, V, BuildHasherDefault<PtrHasher>>;
type FastKeyMap<V> = HashMap<(i64, usize), V, BuildHasherDefault<PtrHasher>>;

// ---------------------------------------------------------------------------
// Runtime configuration — cycle collector, allocator, compact list (v1.8 3A)
// ---------------------------------------------------------------------------

pub const CYCLE_COLLECTOR_BR_FIXED: i64 = 0;
pub const CYCLE_COLLECTOR_BR_ADAPTIVE: i64 = 1;
pub const CYCLE_COLLECTOR_SSCC: i64 = 2;
pub const CYCLE_COLLECTOR_SSCC_ALLOC_REG: i64 = 3;

#[inline(always)]
pub const fn is_sscc_family_mode(mode: i64) -> bool {
    mode == CYCLE_COLLECTOR_SSCC || mode == CYCLE_COLLECTOR_SSCC_ALLOC_REG
}

#[inline(always)]
pub const fn is_sscc_alloc_reg_mode(mode: i64) -> bool {
    mode == CYCLE_COLLECTOR_SSCC_ALLOC_REG
}

pub const ALLOCATOR_SYSTEM: i64 = 0;
pub const ALLOCATOR_SLAB: i64 = 1;

pub const COMPACT_LIST_OFF: i64 = 0;
pub const COMPACT_LIST_ON: i64 = 1;

pub const GC_ADJ_LEGACY: i64 = 0;
pub const GC_ADJ_CSR: i64 = 1;

pub const SSCC_CASCADE_DIRTY_SEED: i64 = 0;
pub const SSCC_CASCADE_FULL_DRAIN: i64 = 1;
pub const SSCC_CASCADE_WIDE_DIRTY_SEED: i64 = 2;
pub const SSCC_CASCADE_NARROW_CASC: i64 = 3;

#[cfg(not(test))]
static RT_CYCLE_COLLECTOR_MODE: AtomicI64 = AtomicI64::new(CYCLE_COLLECTOR_BR_FIXED);
#[cfg(not(test))]
static RT_ALLOCATOR_MODE: AtomicI64 = AtomicI64::new(ALLOCATOR_SLAB);
#[cfg(not(test))]
static RT_COMPACT_LIST_MODE: AtomicI64 = AtomicI64::new(COMPACT_LIST_ON);
#[cfg(not(test))]
static RT_MIXED_ALLOCATOR_MODE: AtomicBool = AtomicBool::new(false);
#[cfg(not(test))]
static RT_SLAB_OBJ_ALLOC_SEEN: AtomicBool = AtomicBool::new(false);
#[cfg(not(test))]
static RT_SYS_OBJ_ALLOC_SEEN: AtomicBool = AtomicBool::new(false);
#[cfg(not(test))]
static RT_SSCC_COMPRESS_SCC: AtomicBool = AtomicBool::new(false);
#[cfg(not(test))]
static RT_SSCC_DIAG_CYCLES: AtomicBool = AtomicBool::new(false);
#[cfg(not(test))]
static RT_SSCC_COMPRESS_FVS: AtomicBool = AtomicBool::new(false);
#[cfg(not(test))]
static RT_GC_ADJ_MODE: AtomicI64 = AtomicI64::new(GC_ADJ_CSR);
#[cfg(not(test))]
static RT_ORACLE_ENABLED: AtomicBool = AtomicBool::new(false);
#[cfg(not(test))]
static RT_SSCC_VERIFY_FULL_RESCAN: AtomicBool = AtomicBool::new(false);
#[cfg(not(test))]
static SSCC_VERIFY_FULL_RESCAN_RUNS: AtomicU64 = AtomicU64::new(0);
#[cfg(not(test))]
static RT_SSCC_MAJOR_BUDGET_MODE: AtomicI64 = AtomicI64::new(SSCC_MAJOR_BUDGET_COUPLED);
#[cfg(not(test))]
static RT_SSCC_MAJOR_FIXED_ALLOC_INTERVAL: AtomicU64 = AtomicU64::new(0);
#[cfg(not(test))]
static RT_SSCC_MINOR_BACKOFF: AtomicBool = AtomicBool::new(false);
#[cfg(not(test))]
static RT_GC_BUDGET_OBJECTS: AtomicU64 = AtomicU64::new(0);
#[cfg(not(test))]
static RT_GC_BUDGET_BYTES: AtomicU64 = AtomicU64::new(0);
#[cfg(not(test))]
static RT_SSCC_TOTAL_ALLOC_BACKSTOP_BYTES: AtomicU64 = AtomicU64::new(0);
#[cfg(not(test))]
static RT_SSCC_CASCADE_MODE: AtomicI64 = AtomicI64::new(SSCC_CASCADE_DIRTY_SEED);
#[cfg(not(test))]
static RT_SSCC_UNSAFE_HAZARD: AtomicI64 = AtomicI64::new(SSCC_UNSAFE_HAZARD_NONE);
#[cfg(not(test))]
static RT_PAUSE_LOG_ENABLED: AtomicBool = AtomicBool::new(false);
#[cfg(not(test))]
static RT_SNAPSHOT_DECOMP_ENABLED: AtomicBool = AtomicBool::new(false);
#[cfg(not(test))]
static RT_HAZARD_SHADOW_ENABLED: AtomicBool = AtomicBool::new(false);
#[cfg(not(test))]
static RT_VERIFY_RESCAN_REPORT_ENABLED: AtomicBool = AtomicBool::new(false);
#[cfg(not(test))]
static RT_LIVE_CYC_TRACKING_ENABLED: AtomicBool = AtomicBool::new(false);
#[cfg(not(test))]
static RT_FINALIZE_NEEDED: AtomicBool = AtomicBool::new(false);
#[cfg(all(feature = "runtime-counters", not(test)))]
static RT_GC_ROUND_LOG_ENABLED: AtomicBool = AtomicBool::new(false);

#[cfg(test)]
std::thread_local! {
    static TEST_RT_CYCLE_COLLECTOR_MODE: Cell<i64> = const { Cell::new(CYCLE_COLLECTOR_BR_FIXED) };
    static TEST_RT_ALLOCATOR_MODE: Cell<i64> = const { Cell::new(ALLOCATOR_SLAB) };
    static TEST_RT_COMPACT_LIST_MODE: Cell<i64> = const { Cell::new(COMPACT_LIST_ON) };
    static TEST_RT_MIXED_ALLOCATOR_MODE: Cell<bool> = const { Cell::new(false) };
    static TEST_RT_SLAB_OBJ_ALLOC_SEEN: Cell<bool> = const { Cell::new(false) };
    static TEST_RT_SYS_OBJ_ALLOC_SEEN: Cell<bool> = const { Cell::new(false) };
    static TEST_RT_SSCC_COMPRESS_SCC: Cell<bool> = const { Cell::new(false) };
    static TEST_RT_SSCC_DIAG_CYCLES: Cell<bool> = const { Cell::new(false) };
    static TEST_RT_SSCC_COMPRESS_FVS: Cell<bool> = const { Cell::new(false) };
    static TEST_RT_GC_ADJ_MODE: Cell<i64> = const { Cell::new(GC_ADJ_CSR) };
    static TEST_RT_ORACLE_ENABLED: Cell<bool> = const { Cell::new(false) };
    static TEST_RT_SSCC_VERIFY_FULL_RESCAN: Cell<bool> = const { Cell::new(false) };
    static TEST_SSCC_VERIFY_FULL_RESCAN_RUNS: Cell<u64> = const { Cell::new(0) };
    static TEST_RT_SSCC_MAJOR_BUDGET_MODE: Cell<i64> = const { Cell::new(SSCC_MAJOR_BUDGET_COUPLED) };
    static TEST_RT_SSCC_MAJOR_FIXED_ALLOC_INTERVAL: Cell<u64> = const { Cell::new(0) };
    static TEST_RT_SSCC_MINOR_BACKOFF: Cell<bool> = const { Cell::new(false) };
    static TEST_RT_GC_BUDGET_OBJECTS: Cell<u64> = const { Cell::new(0) };
    static TEST_RT_GC_BUDGET_BYTES: Cell<u64> = const { Cell::new(0) };
    static TEST_RT_SSCC_TOTAL_ALLOC_BACKSTOP_BYTES: Cell<u64> = const { Cell::new(0) };
    static TEST_RT_SSCC_CASCADE_MODE: Cell<i64> = const { Cell::new(SSCC_CASCADE_DIRTY_SEED) };
    static TEST_RT_SSCC_UNSAFE_HAZARD: Cell<i64> = const { Cell::new(SSCC_UNSAFE_HAZARD_NONE) };
    static TEST_RT_PAUSE_LOG_ENABLED: Cell<bool> = const { Cell::new(false) };
    static TEST_RT_SNAPSHOT_DECOMP_ENABLED: Cell<bool> = const { Cell::new(false) };
    static TEST_RT_HAZARD_SHADOW_ENABLED: Cell<bool> = const { Cell::new(false) };
    static TEST_RT_VERIFY_RESCAN_REPORT_ENABLED: Cell<bool> = const { Cell::new(false) };
    static TEST_RT_LIVE_CYC_TRACKING_ENABLED: Cell<bool> = const { Cell::new(false) };
    static TEST_RT_FINALIZE_NEEDED: Cell<bool> = const { Cell::new(false) };
    static TEST_RT_GC_ROUND_LOG_ENABLED: Cell<bool> = const { Cell::new(false) };
}

#[inline(always)]
pub fn runtime_cycle_collector_mode() -> i64 {
    #[cfg(test)]
    {
        TEST_RT_CYCLE_COLLECTOR_MODE.with(Cell::get)
    }
    #[cfg(not(test))]
    {
        RT_CYCLE_COLLECTOR_MODE.load(Ordering::Relaxed)
    }
}

#[inline(always)]
pub fn runtime_allocator_mode() -> i64 {
    #[cfg(test)]
    {
        TEST_RT_ALLOCATOR_MODE.with(Cell::get)
    }
    #[cfg(not(test))]
    {
        RT_ALLOCATOR_MODE.load(Ordering::Relaxed)
    }
}

#[inline(always)]
pub fn runtime_compact_list_enabled() -> bool {
    #[cfg(test)]
    {
        TEST_RT_COMPACT_LIST_MODE.with(Cell::get) != COMPACT_LIST_OFF
    }
    #[cfg(not(test))]
    {
        RT_COMPACT_LIST_MODE.load(Ordering::Relaxed) != COMPACT_LIST_OFF
    }
}

#[inline(always)]
fn mixed_allocator_mode() -> bool {
    #[cfg(test)]
    {
        TEST_RT_MIXED_ALLOCATOR_MODE.with(Cell::get)
    }
    #[cfg(not(test))]
    {
        RT_MIXED_ALLOCATOR_MODE.load(Ordering::Relaxed)
    }
}

#[inline]
fn set_mixed_allocator_mode() {
    #[cfg(not(test))]
    RT_MIXED_ALLOCATOR_MODE.store(true, Ordering::Relaxed);
    #[cfg(test)]
    TEST_RT_MIXED_ALLOCATOR_MODE.with(|c| c.set(true));
}

#[inline(always)]
fn slab_obj_alloc_seen() -> bool {
    #[cfg(test)]
    {
        TEST_RT_SLAB_OBJ_ALLOC_SEEN.with(Cell::get)
    }
    #[cfg(not(test))]
    {
        RT_SLAB_OBJ_ALLOC_SEEN.load(Ordering::Relaxed)
    }
}

#[inline(always)]
fn sys_obj_alloc_seen() -> bool {
    #[cfg(test)]
    {
        TEST_RT_SYS_OBJ_ALLOC_SEEN.with(Cell::get)
    }
    #[cfg(not(test))]
    {
        RT_SYS_OBJ_ALLOC_SEEN.load(Ordering::Relaxed)
    }
}

#[inline(always)]
fn mark_slab_obj_alloc_seen() {
    #[cfg(not(test))]
    if !RT_SLAB_OBJ_ALLOC_SEEN.load(Ordering::Relaxed) {
        RT_SLAB_OBJ_ALLOC_SEEN.store(true, Ordering::Relaxed);
    }
    #[cfg(test)]
    TEST_RT_SLAB_OBJ_ALLOC_SEEN.with(|c| c.set(true));
}

#[inline(always)]
fn mark_sys_obj_alloc_seen() {
    #[cfg(not(test))]
    if !RT_SYS_OBJ_ALLOC_SEEN.load(Ordering::Relaxed) {
        RT_SYS_OBJ_ALLOC_SEEN.store(true, Ordering::Relaxed);
    }
    #[cfg(test)]
    TEST_RT_SYS_OBJ_ALLOC_SEEN.with(|c| c.set(true));
}

#[inline(always)]
pub fn runtime_sscc_compress_scc() -> bool {
    #[cfg(test)]
    {
        TEST_RT_SSCC_COMPRESS_SCC.with(Cell::get)
    }
    #[cfg(not(test))]
    {
        RT_SSCC_COMPRESS_SCC.load(Ordering::Relaxed)
    }
}

#[inline(always)]
pub fn runtime_sscc_diag_cycles() -> bool {
    #[cfg(test)]
    {
        TEST_RT_SSCC_DIAG_CYCLES.with(Cell::get)
    }
    #[cfg(not(test))]
    {
        RT_SSCC_DIAG_CYCLES.load(Ordering::Relaxed)
    }
}

pub fn runtime_get_sscc_config() -> (bool, bool) {
    (runtime_sscc_compress_scc(), runtime_sscc_diag_cycles())
}

#[inline(always)]
pub fn runtime_sscc_compress_fvs() -> bool {
    #[cfg(test)]
    {
        TEST_RT_SSCC_COMPRESS_FVS.with(Cell::get)
    }
    #[cfg(not(test))]
    {
        RT_SSCC_COMPRESS_FVS.load(Ordering::Relaxed)
    }
}

#[inline(always)]
pub fn runtime_gc_adj_mode() -> i64 {
    #[cfg(test)]
    {
        TEST_RT_GC_ADJ_MODE.with(Cell::get)
    }
    #[cfg(not(test))]
    {
        RT_GC_ADJ_MODE.load(Ordering::Relaxed)
    }
}

#[inline(always)]
pub fn runtime_gc_adj_csr() -> bool {
    runtime_gc_adj_mode() != GC_ADJ_LEGACY
}

pub fn runtime_get_sscc_ext_config() -> (bool, i64) {
    (runtime_sscc_compress_fvs(), runtime_gc_adj_mode())
}

#[inline(always)]
pub fn runtime_sscc_verify_full_rescan() -> bool {
    #[cfg(test)]
    {
        TEST_RT_SSCC_VERIFY_FULL_RESCAN.with(Cell::get)
    }
    #[cfg(not(test))]
    {
        RT_SSCC_VERIFY_FULL_RESCAN.load(Ordering::Relaxed)
    }
}

pub fn runtime_set_sscc_verify_full_rescan(enabled: bool) {
    #[cfg(not(test))]
    RT_SSCC_VERIFY_FULL_RESCAN.store(enabled, Ordering::Relaxed);
    #[cfg(test)]
    TEST_RT_SSCC_VERIFY_FULL_RESCAN.with(|c| c.set(enabled));
    sync_live_cyc_and_finalize_flags();
}

#[inline(always)]
pub fn runtime_sscc_unsafe_hazard() -> i64 {
    #[cfg(test)]
    {
        TEST_RT_SSCC_UNSAFE_HAZARD.with(Cell::get)
    }
    #[cfg(not(test))]
    {
        RT_SSCC_UNSAFE_HAZARD.load(Ordering::Relaxed)
    }
}

#[no_mangle]
pub extern "C" fn talqor_rt_configure_sscc_hazard(unsafe_hazard: i64) {
    let val = match unsafe_hazard {
        SSCC_UNSAFE_HAZARD_RC1 | SSCC_UNSAFE_HAZARD_NO_SELF_CHECK => unsafe_hazard,
        _ => SSCC_UNSAFE_HAZARD_NONE,
    };
    #[cfg(not(test))]
    RT_SSCC_UNSAFE_HAZARD.store(val, Ordering::Relaxed);
    #[cfg(test)]
    TEST_RT_SSCC_UNSAFE_HAZARD.with(|c| c.set(val));
}

#[inline(always)]
pub fn pause_log_enabled() -> bool {
    #[cfg(test)]
    {
        TEST_RT_PAUSE_LOG_ENABLED.with(Cell::get)
    }
    #[cfg(not(test))]
    {
        RT_PAUSE_LOG_ENABLED.load(Ordering::Relaxed)
    }
}

#[inline(always)]
pub fn snapshot_decomp_enabled() -> bool {
    #[cfg(test)]
    {
        TEST_RT_SNAPSHOT_DECOMP_ENABLED.with(Cell::get)
    }
    #[cfg(not(test))]
    {
        RT_SNAPSHOT_DECOMP_ENABLED.load(Ordering::Relaxed)
    }
}

#[inline(always)]
pub fn hazard_shadow_enabled() -> bool {
    #[cfg(test)]
    {
        TEST_RT_HAZARD_SHADOW_ENABLED.with(Cell::get)
    }
    #[cfg(not(test))]
    {
        RT_HAZARD_SHADOW_ENABLED.load(Ordering::Relaxed)
    }
}

#[inline(always)]
pub fn verify_rescan_report_enabled() -> bool {
    #[cfg(test)]
    {
        TEST_RT_VERIFY_RESCAN_REPORT_ENABLED.with(Cell::get)
    }
    #[cfg(not(test))]
    {
        RT_VERIFY_RESCAN_REPORT_ENABLED.load(Ordering::Relaxed)
    }
}

#[inline(always)]
pub fn live_cyc_tracking_enabled() -> bool {
    #[cfg(test)]
    {
        TEST_RT_LIVE_CYC_TRACKING_ENABLED.with(Cell::get)
    }
    #[cfg(not(test))]
    {
        RT_LIVE_CYC_TRACKING_ENABLED.load(Ordering::Relaxed)
    }
}

#[inline(always)]
fn finalize_needed() -> bool {
    #[cfg(test)]
    {
        TEST_RT_FINALIZE_NEEDED.with(Cell::get)
    }
    #[cfg(not(test))]
    {
        RT_FINALIZE_NEEDED.load(Ordering::Relaxed)
    }
}

fn sync_live_cyc_and_finalize_flags() {
    let live_track = oracle_enabled()
        || runtime_sscc_verify_full_rescan()
        || verify_rescan_report_enabled()
        || snapshot_decomp_enabled()
        || hazard_shadow_enabled();
    let fin = pause_log_enabled()
        || snapshot_decomp_enabled()
        || hazard_shadow_enabled()
        || verify_rescan_report_enabled()
        || runtime_sscc_verify_full_rescan();
    #[cfg(not(test))]
    {
        RT_LIVE_CYC_TRACKING_ENABLED.store(live_track, Ordering::Relaxed);
        RT_FINALIZE_NEEDED.store(fin, Ordering::Relaxed);
    }
    #[cfg(test)]
    {
        TEST_RT_LIVE_CYC_TRACKING_ENABLED.with(|c| c.set(live_track));
        TEST_RT_FINALIZE_NEEDED.with(|c| c.set(fin));
    }
}

#[no_mangle]
pub extern "C" fn talqor_rt_set_sscc_verify_full_rescan(enabled: i64) {
    runtime_set_sscc_verify_full_rescan(enabled != 0);
}

#[inline(always)]
fn note_sscc_verify_full_rescan_run() {
    #[cfg(test)]
    TEST_SSCC_VERIFY_FULL_RESCAN_RUNS.with(|c| c.set(c.get().saturating_add(1)));
    #[cfg(not(test))]
    SSCC_VERIFY_FULL_RESCAN_RUNS.fetch_add(1, Ordering::Relaxed);
}

pub fn runtime_sscc_verify_full_rescan_runs() -> u64 {
    #[cfg(test)]
    {
        TEST_SSCC_VERIFY_FULL_RESCAN_RUNS.with(Cell::get)
    }
    #[cfg(not(test))]
    {
        SSCC_VERIFY_FULL_RESCAN_RUNS.load(Ordering::Relaxed)
    }
}

pub fn runtime_reset_sscc_verify_full_rescan_runs() {
    #[cfg(test)]
    TEST_SSCC_VERIFY_FULL_RESCAN_RUNS.with(|c| c.set(0));
    #[cfg(not(test))]
    SSCC_VERIFY_FULL_RESCAN_RUNS.store(0, Ordering::Relaxed);
}

#[inline(always)]
pub fn runtime_sscc_major_budget_mode() -> i64 {
    #[cfg(test)]
    {
        TEST_RT_SSCC_MAJOR_BUDGET_MODE.with(Cell::get)
    }
    #[cfg(not(test))]
    {
        RT_SSCC_MAJOR_BUDGET_MODE.load(Ordering::Relaxed)
    }
}

#[inline(always)]
pub fn runtime_sscc_major_fixed_alloc_interval() -> u64 {
    #[cfg(test)]
    {
        TEST_RT_SSCC_MAJOR_FIXED_ALLOC_INTERVAL.with(Cell::get)
    }
    #[cfg(not(test))]
    {
        RT_SSCC_MAJOR_FIXED_ALLOC_INTERVAL.load(Ordering::Relaxed)
    }
}

#[inline(always)]
pub fn runtime_sscc_minor_backoff() -> bool {
    #[cfg(test)]
    {
        TEST_RT_SSCC_MINOR_BACKOFF.with(Cell::get)
    }
    #[cfg(not(test))]
    {
        RT_SSCC_MINOR_BACKOFF.load(Ordering::Relaxed)
    }
}

pub fn runtime_get_sscc_schedule_config() -> (i64, u64, bool) {
    (
        runtime_sscc_major_budget_mode(),
        runtime_sscc_major_fixed_alloc_interval(),
        runtime_sscc_minor_backoff(),
    )
}

#[inline(always)]
pub fn runtime_gc_budget_objects() -> u64 {
    #[cfg(test)]
    {
        TEST_RT_GC_BUDGET_OBJECTS.with(Cell::get)
    }
    #[cfg(not(test))]
    {
        RT_GC_BUDGET_OBJECTS.load(Ordering::Relaxed)
    }
}

#[inline(always)]
pub fn runtime_gc_budget_bytes() -> u64 {
    #[cfg(test)]
    {
        TEST_RT_GC_BUDGET_BYTES.with(Cell::get)
    }
    #[cfg(not(test))]
    {
        RT_GC_BUDGET_BYTES.load(Ordering::Relaxed)
    }
}

#[inline(always)]
pub fn runtime_sscc_total_alloc_backstop_bytes() -> u64 {
    #[cfg(test)]
    {
        TEST_RT_SSCC_TOTAL_ALLOC_BACKSTOP_BYTES.with(Cell::get)
    }
    #[cfg(not(test))]
    {
        RT_SSCC_TOTAL_ALLOC_BACKSTOP_BYTES.load(Ordering::Relaxed)
    }
}

/// Parse a non-negative byte size specification with optional binary/decimal unit suffix
/// (`B`, `K`/`KiB`, `M`/`MiB`, `G`/`GiB`, `KB`, `MB`, `GB`, case-insensitive).
pub fn parse_byte_size_spec(raw: &str) -> Option<u64> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return None;
    }
    let lower = trimmed.to_ascii_lowercase();
    let (num_str, mult): (&str, u64) = if let Some(p) = lower.strip_suffix("gib") {
        (p, 1024 * 1024 * 1024)
    } else if let Some(p) = lower.strip_suffix("mib") {
        (p, 1024 * 1024)
    } else if let Some(p) = lower.strip_suffix("kib") {
        (p, 1024)
    } else if let Some(p) = lower.strip_suffix("gb") {
        (p, 1_000_000_000)
    } else if let Some(p) = lower.strip_suffix("mb") {
        (p, 1_000_000)
    } else if let Some(p) = lower.strip_suffix("kb") {
        (p, 1_000)
    } else if let Some(p) = lower.strip_suffix('g') {
        (p, 1024 * 1024 * 1024)
    } else if let Some(p) = lower.strip_suffix('m') {
        (p, 1024 * 1024)
    } else if let Some(p) = lower.strip_suffix('k') {
        (p, 1024)
    } else if let Some(p) = lower.strip_suffix('b') {
        (p, 1)
    } else {
        (lower.as_str(), 1)
    };
    let num = num_str.trim().parse::<u64>().ok()?;
    num.checked_mul(mult)
}

/// Stage Fix-7B additive C ABI setter for the orthogonal SSCC total-allocated-bytes
/// backstop (`--sscc-total-alloc-backstop=<bytes>` / `TALQOR_SSCC_TOTAL_ALLOC_BACKSTOP_BYTES`).
/// `0` disables the backstop (default; zero TLS overhead on allocation paths).
#[no_mangle]
pub extern "C" fn talqor_rt_configure_sscc_total_alloc_backstop(backstop_bytes: i64) {
    let bytes = backstop_bytes.max(0) as u64;
    #[cfg(not(test))]
    {
        RT_SSCC_TOTAL_ALLOC_BACKSTOP_BYTES.store(bytes, Ordering::Relaxed);
    }
    #[cfg(test)]
    {
        TEST_RT_SSCC_TOTAL_ALLOC_BACKSTOP_BYTES.with(|c| c.set(bytes));
    }
    let _ = SSCC_TOTAL_ALLOC_BYTES_SINCE_GC.try_with(|c| c.set(0));
}

#[inline(always)]
pub fn runtime_sscc_cascade_mode() -> i64 {
    #[cfg(test)]
    {
        TEST_RT_SSCC_CASCADE_MODE.with(Cell::get)
    }
    #[cfg(not(test))]
    {
        RT_SSCC_CASCADE_MODE.load(Ordering::Relaxed)
    }
}

#[inline(always)]
pub fn runtime_sscc_cascade_full_drain() -> bool {
    runtime_sscc_cascade_mode() == SSCC_CASCADE_FULL_DRAIN
}

#[inline(always)]
pub fn unified_gc_budget_active() -> bool {
    runtime_gc_budget_objects() > 0 || runtime_gc_budget_bytes() > 0
}

pub fn runtime_get_gc_budget_config() -> (u64, u64, i64) {
    (
        runtime_gc_budget_objects(),
        runtime_gc_budget_bytes(),
        runtime_sscc_cascade_mode(),
    )
}

/// Phase 6C Direction 2 additive C ABI setter for unified memory-budget evaluation
/// (`--gc-budget-objects`, `--gc-budget-bytes`) and CSR cascade ablation
/// (`--sscc-cascade=dirty-seed|full-drain|wide-dirty-seed|narrow-casc`).
/// `0` = narrow `P_r^{casc+}` (Thm 4B), `1` = full-drain (Thm 3A),
/// `2` = wide `P_r` (Thm 3C), `3` = narrow `P_r^{casc}` (Thm 4B, unfiltered).
#[no_mangle]
pub extern "C" fn talqor_rt_configure_gc_budget(
    budget_objects: i64,
    budget_bytes: i64,
    sscc_cascade_mode: i64,
) {
    let objs = budget_objects.max(0) as u64;
    let bytes = budget_bytes.max(0) as u64;
    let cascade = match sscc_cascade_mode {
        SSCC_CASCADE_FULL_DRAIN => SSCC_CASCADE_FULL_DRAIN,
        SSCC_CASCADE_WIDE_DIRTY_SEED => SSCC_CASCADE_WIDE_DIRTY_SEED,
        SSCC_CASCADE_NARROW_CASC => SSCC_CASCADE_NARROW_CASC,
        _ => SSCC_CASCADE_DIRTY_SEED,
    };
    #[cfg(not(test))]
    {
        RT_GC_BUDGET_OBJECTS.store(objs, Ordering::Relaxed);
        RT_GC_BUDGET_BYTES.store(bytes, Ordering::Relaxed);
        RT_SSCC_CASCADE_MODE.store(cascade, Ordering::Relaxed);
    }
    #[cfg(test)]
    {
        TEST_RT_GC_BUDGET_OBJECTS.with(|c| c.set(objs));
        TEST_RT_GC_BUDGET_BYTES.with(|c| c.set(bytes));
        TEST_RT_SSCC_CASCADE_MODE.with(|c| c.set(cascade));
    }
}

#[inline(always)]
pub fn gc_round_log_enabled() -> bool {
    #[cfg(test)]
    {
        TEST_RT_GC_ROUND_LOG_ENABLED.with(Cell::get)
    }
    #[cfg(all(feature = "runtime-counters", not(test)))]
    {
        RT_GC_ROUND_LOG_ENABLED.load(Ordering::Relaxed)
    }
    #[cfg(not(any(feature = "runtime-counters", test)))]
    {
        false
    }
}

#[cfg(any(feature = "runtime-counters", test))]
fn gc_round_log_set_enabled(enabled: bool) {
    #[cfg(all(feature = "runtime-counters", not(test)))]
    RT_GC_ROUND_LOG_ENABLED.store(enabled, Ordering::Relaxed);
    #[cfg(test)]
    TEST_RT_GC_ROUND_LOG_ENABLED.with(|c| c.set(enabled));
}

/// Phase 5B Deliverable 2 opt-in scheduling policy setter (defaults remain `COUPLED, 0, false`,
/// leaving Theorem 3B untouched unless explicitly enabled).
#[no_mangle]
pub extern "C" fn talqor_rt_configure_sscc_schedule(
    major_budget_mode: i64,
    fixed_alloc_interval: i64,
    minor_backoff: i64,
) {
    let mode = match major_budget_mode {
        SSCC_MAJOR_BUDGET_DECOUPLED
        | SSCC_MAJOR_BUDGET_FIXED
        | SSCC_MAJOR_BUDGET_ANTI_INVERSION => major_budget_mode,
        _ => SSCC_MAJOR_BUDGET_COUPLED,
    };
    let fixed = fixed_alloc_interval.max(0) as u64;
    let backoff = minor_backoff != 0;
    #[cfg(not(test))]
    {
        RT_SSCC_MAJOR_BUDGET_MODE.store(mode, Ordering::Relaxed);
        RT_SSCC_MAJOR_FIXED_ALLOC_INTERVAL.store(fixed, Ordering::Relaxed);
        RT_SSCC_MINOR_BACKOFF.store(backoff, Ordering::Relaxed);
    }
    #[cfg(test)]
    {
        TEST_RT_SSCC_MAJOR_BUDGET_MODE.with(|c| c.set(mode));
        TEST_RT_SSCC_MAJOR_FIXED_ALLOC_INTERVAL.with(|c| c.set(fixed));
        TEST_RT_SSCC_MINOR_BACKOFF.with(|c| c.set(backoff));
    }
}

/// Additive Milestone 4.0e SSCC / GC subgraph configuration setter (preserves 2-arg
/// `talqor_rt_configure_sscc` ABI).
#[no_mangle]
pub extern "C" fn talqor_rt_configure_sscc_ext(compress_fvs: i64, adj_mode: i64) {
    let fvs = compress_fvs != 0;
    let adj = if adj_mode == GC_ADJ_LEGACY {
        GC_ADJ_LEGACY
    } else {
        GC_ADJ_CSR
    };
    #[cfg(not(test))]
    {
        RT_SSCC_COMPRESS_FVS.store(fvs, Ordering::Relaxed);
        RT_GC_ADJ_MODE.store(adj, Ordering::Relaxed);
    }
    #[cfg(test)]
    {
        TEST_RT_SSCC_COMPRESS_FVS.with(|c| c.set(fvs));
        TEST_RT_GC_ADJ_MODE.with(|c| c.set(adj));
    }
}

/// Apply optional environment overrides for Milestone 4.0e (`TALQOR_SSCC_COMPRESS_FVS` and
/// `TALQOR_SSCC_ADJ` / `TALQOR_GC_ADJ`). Unlike `--sscc-compress-scc`, `--sscc-compress-fvs`
/// requires zero compiled overwrite guards and is sound to toggle at startup on any `sscc` binary.
pub fn sscc_ext_apply_env_overrides() {
    let cc = runtime_cycle_collector_mode();
    let (mut fvs, mut adj) = runtime_get_sscc_ext_config();
    if let Ok(val) = std::env::var("TALQOR_SSCC_COMPRESS_FVS") {
        match val.trim().to_ascii_lowercase().as_str() {
            "0" | "off" | "false" => fvs = false,
            "1" | "on" | "true" => {
                if cc == CYCLE_COLLECTOR_SSCC {
                    fvs = true;
                } else {
                    eprintln!(
                        "warning: ignoring TALQOR_SSCC_COMPRESS_FVS='{}' (requires --cycle-collector=sscc)",
                        val.trim()
                    );
                }
            }
            other => {
                eprintln!(
                    "warning: ignoring unknown TALQOR_SSCC_COMPRESS_FVS='{}' (expected 0|1|off|on)",
                    other
                );
            }
        }
    }
    let env_adj = std::env::var("TALQOR_SSCC_ADJ")
        .ok()
        .or_else(|| std::env::var("TALQOR_GC_ADJ").ok());
    if let Some(val) = env_adj {
        match val.trim().to_ascii_lowercase().as_str() {
            "legacy" | "0" => adj = GC_ADJ_LEGACY,
            "csr" | "1" => adj = GC_ADJ_CSR,
            other => {
                eprintln!(
                    "warning: ignoring unknown TALQOR_SSCC_ADJ='{}' (expected legacy|csr)",
                    other
                );
            }
        }
    }
    talqor_rt_configure_sscc_ext(i64::from(fvs), adj);
    if let Ok(val) = std::env::var("TALQOR_SSCC_VERIFY_FULL_RESCAN") {
        match val.trim().to_ascii_lowercase().as_str() {
            "0" | "off" | "false" => runtime_set_sscc_verify_full_rescan(false),
            "1" | "on" | "true" => runtime_set_sscc_verify_full_rescan(true),
            other => {
                eprintln!(
                    "warning: ignoring unknown TALQOR_SSCC_VERIFY_FULL_RESCAN='{}' (expected 0|1|off|on|false|true)",
                    other
                );
            }
        }
    }
    let (mut sched_mode, mut fixed_interval, mut minor_backoff) = runtime_get_sscc_schedule_config();
    if let Ok(val) = std::env::var("TALQOR_SSCC_MAJOR_BUDGET_MODE") {
        match val.trim().to_ascii_lowercase().as_str() {
            "coupled" | "0" => sched_mode = SSCC_MAJOR_BUDGET_COUPLED,
            "decoupled" | "1" => sched_mode = SSCC_MAJOR_BUDGET_DECOUPLED,
            "fixed" | "2" => sched_mode = SSCC_MAJOR_BUDGET_FIXED,
            "anti-inversion" | "anti_inversion" | "3" => {
                sched_mode = SSCC_MAJOR_BUDGET_ANTI_INVERSION
            }
            other => {
                eprintln!(
                    "warning: ignoring unknown TALQOR_SSCC_MAJOR_BUDGET_MODE='{}' (expected coupled|decoupled|fixed|anti-inversion)",
                    other
                );
            }
        }
    }
    if let Ok(val) = std::env::var("TALQOR_SSCC_MAJOR_FIXED_ALLOC_INTERVAL") {
        match val.trim().parse::<u64>() {
            Ok(v) => fixed_interval = v,
            Err(_) => {
                eprintln!(
                    "warning: ignoring invalid TALQOR_SSCC_MAJOR_FIXED_ALLOC_INTERVAL='{}' (expected u64)",
                    val.trim()
                );
            }
        }
    }
    if let Ok(val) = std::env::var("TALQOR_SSCC_MINOR_BACKOFF") {
        match val.trim().to_ascii_lowercase().as_str() {
            "0" | "off" | "false" => minor_backoff = false,
            "1" | "on" | "true" => minor_backoff = true,
            other => {
                eprintln!(
                    "warning: ignoring unknown TALQOR_SSCC_MINOR_BACKOFF='{}' (expected 0|1|off|on|false|true)",
                    other
                );
            }
        }
    }
    talqor_rt_configure_sscc_schedule(
        sched_mode,
        fixed_interval.min(i64::MAX as u64) as i64,
        i64::from(minor_backoff),
    );
    let (mut budget_objs, mut budget_bytes, mut cascade_mode) = runtime_get_gc_budget_config();
    if let Ok(val) = std::env::var("TALQOR_GC_BUDGET_OBJECTS") {
        match val.trim().parse::<u64>() {
            Ok(v) => budget_objs = v,
            Err(_) => {
                eprintln!(
                    "warning: ignoring invalid TALQOR_GC_BUDGET_OBJECTS='{}' (expected u64)",
                    val.trim()
                );
            }
        }
    }
    if let Ok(val) = std::env::var("TALQOR_GC_BUDGET_BYTES") {
        match val.trim().parse::<u64>() {
            Ok(v) => budget_bytes = v,
            Err(_) => {
                eprintln!(
                    "warning: ignoring invalid TALQOR_GC_BUDGET_BYTES='{}' (expected u64)",
                    val.trim()
                );
            }
        }
    }
    if let Ok(val) = std::env::var("TALQOR_SSCC_CASCADE") {
        match val.trim().to_ascii_lowercase().as_str() {
            "dirty-seed" | "dirty_seed" | "0" => cascade_mode = SSCC_CASCADE_DIRTY_SEED,
            "full-drain" | "full_drain" | "1" => cascade_mode = SSCC_CASCADE_FULL_DRAIN,
            "wide-dirty-seed" | "wide_dirty_seed" | "2" => {
                cascade_mode = SSCC_CASCADE_WIDE_DIRTY_SEED
            }
            "narrow-casc" | "narrow_casc" | "3" => {
                cascade_mode = SSCC_CASCADE_NARROW_CASC
            }
            other => {
                eprintln!(
                    "warning: ignoring unknown TALQOR_SSCC_CASCADE='{}' (expected dirty-seed|full-drain|wide-dirty-seed|narrow-casc)",
                    other
                );
            }
        }
    }
    talqor_rt_configure_gc_budget(
        budget_objs.min(i64::MAX as u64) as i64,
        budget_bytes.min(i64::MAX as u64) as i64,
        cascade_mode,
    );
    let env_backstop = std::env::var("TALQOR_SSCC_TOTAL_ALLOC_BACKSTOP_BYTES")
        .ok()
        .or_else(|| std::env::var("TALQOR_SSCC_TOTAL_ALLOC_BACKSTOP").ok());
    if let Some(val) = env_backstop {
        match parse_byte_size_spec(&val) {
            Some(v) => {
                talqor_rt_configure_sscc_total_alloc_backstop(v.min(i64::MAX as u64) as i64);
            }
            None => {
                eprintln!(
                    "warning: ignoring invalid TALQOR_SSCC_TOTAL_ALLOC_BACKSTOP_BYTES='{}' (expected non-negative byte count or KiB/MiB/GiB suffix)",
                    val.trim()
                );
            }
        }
    }
    gc_round_log_configure_from_env();
    fix5a_configure_diagnostics_from_env();
}

/// Pure SSCC sub-mode configuration setter (NO environment variable reads).
#[no_mangle]
pub extern "C" fn talqor_rt_configure_sscc(compress_scc: i64, diag_cycles: i64) {
    let comp = compress_scc != 0;
    let diag = diag_cycles != 0;
    #[cfg(not(test))]
    {
        RT_SSCC_COMPRESS_SCC.store(comp, Ordering::Relaxed);
        RT_SSCC_DIAG_CYCLES.store(diag, Ordering::Relaxed);
    }
    #[cfg(test)]
    {
        TEST_RT_SSCC_COMPRESS_SCC.with(|c| c.set(comp));
        TEST_RT_SSCC_DIAG_CYCLES.with(|c| c.set(diag));
    }
    if !diag {
        // T4: Clear witness-to-site map when disabling diagnostics so toggling diag off->on
        // cannot retain stale witness attributions across freed/reused addresses.
        let _ = SSCC_DIAG.try_with(|d| d.borrow_mut().clear());
    }
}

pub fn runtime_get_config() -> (i64, i64, i64) {
    (
        runtime_cycle_collector_mode(),
        runtime_allocator_mode(),
        if runtime_compact_list_enabled() {
            COMPACT_LIST_ON
        } else {
            COMPACT_LIST_OFF
        },
    )
}

#[inline]
fn sanitize_cycle_collector(mode: i64) -> i64 {
    match mode {
        CYCLE_COLLECTOR_BR_FIXED
        | CYCLE_COLLECTOR_BR_ADAPTIVE
        | CYCLE_COLLECTOR_SSCC
        | CYCLE_COLLECTOR_SSCC_ALLOC_REG => mode,
        _ => CYCLE_COLLECTOR_BR_FIXED,
    }
}

#[inline]
fn sanitize_allocator(mode: i64) -> i64 {
    match mode {
        ALLOCATOR_SYSTEM | ALLOCATOR_SLAB => mode,
        _ => ALLOCATOR_SLAB,
    }
}

#[inline]
fn sanitize_compact_list(mode: i64) -> i64 {
    if mode == COMPACT_LIST_OFF {
        COMPACT_LIST_OFF
    } else {
        COMPACT_LIST_ON
    }
}

/// Pure runtime configuration setter (NO environment variable reads).
/// Invoked by AOT `main()` wrapper before `__talqor_main()` and by JIT RAII guards.
#[no_mangle]
pub extern "C" fn talqor_rt_configure(
    cycle_collector: i64,
    allocator: i64,
    compact_list: i64,
) {
    let cc = sanitize_cycle_collector(cycle_collector);
    let alloc_mode = sanitize_allocator(allocator);
    let compact = sanitize_compact_list(compact_list);

    let prev_alloc = runtime_allocator_mode();
    if prev_alloc != alloc_mode {
        let prev_has_allocs = (prev_alloc == ALLOCATOR_SLAB && slab_obj_alloc_seen())
            || (prev_alloc == ALLOCATOR_SYSTEM && sys_obj_alloc_seen());
        if prev_has_allocs {
            set_mixed_allocator_mode();
        }
    }

    #[cfg(not(test))]
    {
        RT_CYCLE_COLLECTOR_MODE.store(cc, Ordering::Relaxed);
        RT_ALLOCATOR_MODE.store(alloc_mode, Ordering::Relaxed);
        RT_COMPACT_LIST_MODE.store(compact, Ordering::Relaxed);
    }
    #[cfg(test)]
    {
        TEST_RT_CYCLE_COLLECTOR_MODE.with(|c| c.set(cc));
        TEST_RT_ALLOCATOR_MODE.with(|c| c.set(alloc_mode));
        TEST_RT_COMPACT_LIST_MODE.with(|c| c.set(compact));
    }
}

fn resolve_env_overrides(
    mut cc: i64,
    mut alloc_mode: i64,
    mut compact: i64,
    mut comp: bool,
    mut diag: bool,
    env_cc: Option<&str>,
    env_alloc: Option<&str>,
    env_compact: Option<&str>,
    env_comp: Option<&str>,
    env_diag: Option<&str>,
) -> (i64, i64, i64, bool, bool) {
    if let Some(val) = env_cc {
        let requested = match val.trim().to_ascii_lowercase().as_str() {
            "br-fixed" | "br_fixed" | "0" => Some(CYCLE_COLLECTOR_BR_FIXED),
            "br-adaptive" | "br_adaptive" | "1" => Some(CYCLE_COLLECTOR_BR_ADAPTIVE),
            "sscc" | "2" => Some(CYCLE_COLLECTOR_SSCC),
            "sscc-alloc-reg" | "sscc_alloc_reg" | "3" => Some(CYCLE_COLLECTOR_SSCC_ALLOC_REG),
            other => {
                eprintln!(
                    "warning: ignoring unknown TALQOR_CYCLE_COLLECTOR='{}' (expected br-fixed|br-adaptive|sscc|sscc-alloc-reg)",
                    other
                );
                None
            }
        };
        if let Some(req) = requested {
            let cur_is_br = !is_sscc_family_mode(cc);
            let req_is_br = !is_sscc_family_mode(req);
            if !(cur_is_br && req_is_br) && cc != req {
                eprintln!(
                    "warning: ignoring TALQOR_CYCLE_COLLECTOR='{}' (switching across br-*/sscc/sscc-alloc-reg requires recompilation)",
                    val.trim()
                );
            } else {
                cc = req;
            }
        }
    }

    if let Some(val) = env_alloc {
        match val.trim().to_ascii_lowercase().as_str() {
            "system" | "0" => alloc_mode = ALLOCATOR_SYSTEM,
            "slab" | "1" => alloc_mode = ALLOCATOR_SLAB,
            other => {
                eprintln!(
                    "warning: ignoring unknown TALQOR_ALLOCATOR='{}' (expected system|slab)",
                    other
                );
            }
        }
    }

    if let Some(val) = env_compact {
        match val.trim().to_ascii_lowercase().as_str() {
            "0" | "off" | "false" => compact = COMPACT_LIST_OFF,
            "1" | "on" | "true" => compact = COMPACT_LIST_ON,
            other => {
                eprintln!(
                    "warning: ignoring unknown TALQOR_COMPACT_LIST='{}' (expected 0|1|off|on)",
                    other
                );
            }
        }
    }

    if let Some(val) = env_comp {
        match val.trim().to_ascii_lowercase().as_str() {
            "0" | "off" | "false" => comp = false,
            "1" | "on" | "true" => {
                // B4: Upgrading `0 -> 1` without compiled compressed-SCC old-value guards risks
                // silent figure-8 split leaks; only permit keeping `true` or downgrading `1 -> 0`.
                if !comp || cc != CYCLE_COLLECTOR_SSCC {
                    eprintln!(
                        "warning: ignoring TALQOR_SSCC_COMPRESS_SCC='{}' (enabling --sscc-compress-scc requires recompilation with compressed-SCC guards)",
                        val.trim()
                    );
                }
            }
            other => {
                eprintln!(
                    "warning: ignoring unknown TALQOR_SSCC_COMPRESS_SCC='{}' (expected 0|1|off|on)",
                    other
                );
            }
        }
    }

    if let Some(val) = env_diag {
        match val.trim().to_ascii_lowercase().as_str() {
            "0" | "off" | "false" => diag = false,
            "1" | "on" | "true" => {
                if !diag || cc != CYCLE_COLLECTOR_SSCC {
                    eprintln!(
                        "warning: ignoring TALQOR_SSCC_DIAG_CYCLES='{}' (enabling --sscc-diag-cycles requires recompilation with witness site table)",
                        val.trim()
                    );
                }
            }
            other => {
                eprintln!(
                    "warning: ignoring unknown TALQOR_SSCC_DIAG_CYCLES='{}' (expected 0|1|off|on)",
                    other
                );
            }
        }
    }

    (cc, alloc_mode, compact, comp, diag)
}

/// Apply optional AOT startup environment overrides (`TALQOR_CYCLE_COLLECTOR`,
/// `TALQOR_ALLOCATOR`, `TALQOR_COMPACT_LIST`, `TALQOR_SSCC_COMPRESS_SCC`,
/// `TALQOR_SSCC_DIAG_CYCLES`) once after `talqor_rt_configure` / `talqor_rt_configure_sscc`.
/// Rejects unsound runtime upgrades (`br-* <-> sscc`, `0 -> 1` compressed SCC / diag).
#[no_mangle]
pub extern "C" fn talqor_rt_apply_env_overrides() {
    let (cc, alloc_mode, compact) = runtime_get_config();
    let (comp, diag) = runtime_get_sscc_config();
    let env_cc = std::env::var("TALQOR_CYCLE_COLLECTOR").ok();
    let env_alloc = std::env::var("TALQOR_ALLOCATOR").ok();
    let env_compact = std::env::var("TALQOR_COMPACT_LIST").ok();
    let env_comp = std::env::var("TALQOR_SSCC_COMPRESS_SCC").ok();
    let env_diag = std::env::var("TALQOR_SSCC_DIAG_CYCLES").ok();
    let (cc, alloc_mode, compact, comp, diag) = resolve_env_overrides(
        cc,
        alloc_mode,
        compact,
        comp,
        diag,
        env_cc.as_deref(),
        env_alloc.as_deref(),
        env_compact.as_deref(),
        env_comp.as_deref(),
        env_diag.as_deref(),
    );
    talqor_rt_configure(cc, alloc_mode, compact);
    talqor_rt_configure_sscc(i64::from(comp), i64::from(diag));
    sscc_ext_apply_env_overrides();
    oracle_configure_log_from_env();
}

// ---------------------------------------------------------------------------
// Thread-local size-class slab allocator (Layer 1, <= 256 B, 16 KB chunks)
// ---------------------------------------------------------------------------

const SLAB_CLASS_SIZES: [usize; 8] = [32, 48, 64, 96, 128, 160, 192, 256];
const SLAB_NUM_CLASSES: usize = SLAB_CLASS_SIZES.len();
pub const SLAB_MAX_BYTES: usize = 256;
const SLAB_CHUNK_SIZE: usize = 16 * 1024;
const SLAB_CHUNK_ALIGN: usize = 16;
const SLAB_HEADER_BYTES: usize = 64;
const SLAB_SLOT_PREFIX_BYTES: usize = 8;
const SLAB_CHUNK_MAGIC: u64 = 0x544C_5152_534C_4142; // "TLQRSLAB"
const SLAB_MAX_IDLE_CHUNKS_TOTAL: usize = 64; // 64 * 16 KB = 1.0 MB hard idle RSS cap
const SLAB_MAX_IDLE_CHUNKS_PER_CLASS: usize = 16;

#[inline(always)]
const fn slab_size_class(bytes: usize) -> Option<usize> {
    if bytes <= 32 {
        Some(0)
    } else if bytes <= 48 {
        Some(1)
    } else if bytes <= 64 {
        Some(2)
    } else if bytes <= 96 {
        Some(3)
    } else if bytes <= 128 {
        Some(4)
    } else if bytes <= 160 {
        Some(5)
    } else if bytes <= 192 {
        Some(6)
    } else if bytes <= 256 {
        Some(7)
    } else {
        None
    }
}

#[inline(always)]
fn slab_chunk_layout() -> Layout {
    Layout::from_size_align(SLAB_CHUNK_SIZE, SLAB_CHUNK_ALIGN).expect("valid slab chunk layout")
}

#[repr(C, align(16))]
struct SlabChunk {
    magic: u64,
    class_idx: u16,
    capacity: u16,
    used_bump: u16,
    live_count: u16,
    free_head: *mut u8,
    next_avail: *mut SlabChunk,
    prev_avail: *mut SlabChunk,
    in_avail: bool,
    in_idle: bool,
}

const _: () = assert!(size_of::<SlabChunk>() <= SLAB_HEADER_BYTES);

struct SlabClassState {
    avail_head: *mut SlabChunk,
    idle_chunks: Vec<*mut SlabChunk>,
}

impl Default for SlabClassState {
    fn default() -> Self {
        Self {
            avail_head: std::ptr::null_mut(),
            idle_chunks: Vec::new(),
        }
    }
}

struct ThreadLocalSlab {
    classes: [SlabClassState; SLAB_NUM_CLASSES],
    all_chunk_bases: Vec<usize>,
    total_idle_chunks: usize,
}

impl ThreadLocalSlab {
    fn new() -> Self {
        Self {
            classes: std::array::from_fn(|_| SlabClassState::default()),
            all_chunk_bases: Vec::new(),
            total_idle_chunks: 0,
        }
    }

    #[inline]
    unsafe fn link_avail(&mut self, cls: usize, chunk: *mut SlabChunk) {
        debug_assert!(!(*chunk).in_avail);
        debug_assert!(!(*chunk).in_idle);
        let head = self.classes[cls].avail_head;
        (*chunk).prev_avail = std::ptr::null_mut();
        (*chunk).next_avail = head;
        if !head.is_null() {
            (*head).prev_avail = chunk;
        }
        self.classes[cls].avail_head = chunk;
        (*chunk).in_avail = true;
    }

    #[inline]
    unsafe fn unlink_avail(&mut self, cls: usize, chunk: *mut SlabChunk) {
        debug_assert!((*chunk).in_avail);
        let prev = (*chunk).prev_avail;
        let next = (*chunk).next_avail;
        if !prev.is_null() {
            (*prev).next_avail = next;
        } else {
            self.classes[cls].avail_head = next;
        }
        if !next.is_null() {
            (*next).prev_avail = prev;
        }
        (*chunk).prev_avail = std::ptr::null_mut();
        (*chunk).next_avail = std::ptr::null_mut();
        (*chunk).in_avail = false;
    }

    unsafe fn alloc_new_chunk(&mut self, cls: usize) -> *mut SlabChunk {
        let layout = slab_chunk_layout();
        let raw = alloc_zeroed(layout);
        if raw.is_null() {
            handle_alloc_error(layout);
        }
        let stride = SLAB_SLOT_PREFIX_BYTES + SLAB_CLASS_SIZES[cls];
        let capacity = ((SLAB_CHUNK_SIZE - SLAB_HEADER_BYTES) / stride) as u16;
        let chunk = raw as *mut SlabChunk;
        chunk.write(SlabChunk {
            magic: SLAB_CHUNK_MAGIC,
            class_idx: cls as u16,
            capacity,
            used_bump: 0,
            live_count: 0,
            free_head: std::ptr::null_mut(),
            next_avail: std::ptr::null_mut(),
            prev_avail: std::ptr::null_mut(),
            in_avail: false,
            in_idle: false,
        });
        let addr = raw as usize;
        let idx = self.all_chunk_bases.partition_point(|&b| b < addr);
        self.all_chunk_bases.insert(idx, addr);
        chunk
    }

    unsafe fn destroy_chunk(&mut self, chunk: *mut SlabChunk) {
        let addr = chunk as usize;
        if let Ok(idx) = self.all_chunk_bases.binary_search(&addr) {
            self.all_chunk_bases.remove(idx);
        }
        (*chunk).magic = 0;
        dealloc(chunk as *mut u8, slab_chunk_layout());
    }

    unsafe fn alloc_slot(&mut self, bytes: usize, zeroed: bool) -> *mut u8 {
        let cls = slab_size_class(bytes).expect("slab_alloc size class");
        let chunk = if !self.classes[cls].avail_head.is_null() {
            self.classes[cls].avail_head
        } else if let Some(idle) = self.classes[cls].idle_chunks.pop() {
            (*idle).in_idle = false;
            self.total_idle_chunks = self.total_idle_chunks.saturating_sub(1);
            self.link_avail(cls, idle);
            idle
        } else {
            let fresh = self.alloc_new_chunk(cls);
            self.link_avail(cls, fresh);
            fresh
        };

        let slot_payload = if !(*chunk).free_head.is_null() {
            let ptr = (*chunk).free_head;
            (*chunk).free_head = *(ptr as *const *mut u8);
            (*chunk).live_count += 1;
            if zeroed {
                std::ptr::write_bytes(ptr, 0, bytes);
            }
            ptr
        } else {
            debug_assert!((*chunk).used_bump < (*chunk).capacity);
            let stride = SLAB_SLOT_PREFIX_BYTES + SLAB_CLASS_SIZES[cls];
            let slot_idx = (*chunk).used_bump as usize;
            (*chunk).used_bump += 1;
            (*chunk).live_count += 1;
            let slot_base = (chunk as *mut u8).add(SLAB_HEADER_BYTES + slot_idx * stride);
            *(slot_base as *mut *mut SlabChunk) = chunk;
            slot_base.add(SLAB_SLOT_PREFIX_BYTES)
        };

        if (*chunk).free_head.is_null() && (*chunk).used_bump == (*chunk).capacity {
            self.unlink_avail(cls, chunk);
        }

        slot_payload
    }

    unsafe fn free_slot(&mut self, ptr: *mut u8) {
        let chunk = *((ptr as *const *mut SlabChunk).sub(1));
        debug_assert!(
            !chunk.is_null() && (*chunk).magic == SLAB_CHUNK_MAGIC,
            "corrupted slab slot prefix for ptr={:p}",
            ptr
        );
        let cls = (*chunk).class_idx as usize;
        debug_assert!(cls < SLAB_NUM_CLASSES && (*chunk).live_count > 0);
        *(ptr as *mut *mut u8) = (*chunk).free_head;
        (*chunk).free_head = ptr;
        (*chunk).live_count -= 1;

        if (*chunk).live_count == 0 {
            if (*chunk).in_avail {
                self.unlink_avail(cls, chunk);
            }
            if self.classes[cls].idle_chunks.len() < SLAB_MAX_IDLE_CHUNKS_PER_CLASS
                && self.total_idle_chunks < SLAB_MAX_IDLE_CHUNKS_TOTAL
            {
                (*chunk).in_idle = true;
                self.classes[cls].idle_chunks.push(chunk);
                self.total_idle_chunks += 1;
            } else {
                self.destroy_chunk(chunk);
            }
        } else if !(*chunk).in_avail {
            self.link_avail(cls, chunk);
        }
    }

    #[inline]
    fn owns_ptr(&self, ptr: *mut u8) -> bool {
        let addr = ptr as usize;
        let idx = self.all_chunk_bases.partition_point(|&base| base <= addr);
        if idx == 0 {
            return false;
        }
        let base = self.all_chunk_bases[idx - 1];
        addr >= base + SLAB_HEADER_BYTES + SLAB_SLOT_PREFIX_BYTES && addr < base + SLAB_CHUNK_SIZE
    }

    fn drain_idle(&mut self) {
        for cls in 0..SLAB_NUM_CLASSES {
            let idle: Vec<*mut SlabChunk> = std::mem::take(&mut self.classes[cls].idle_chunks);
            for chunk in idle {
                unsafe {
                    (*chunk).in_idle = false;
                    self.destroy_chunk(chunk);
                }
            }
        }
        self.total_idle_chunks = 0;
    }
}

impl Drop for ThreadLocalSlab {
    fn drop(&mut self) {
        self.drain_idle();
    }
}

thread_local! {
    static THREAD_SLAB: RefCell<ThreadLocalSlab> = RefCell::new(ThreadLocalSlab::new());
}

#[inline(never)]
unsafe fn slab_alloc(bytes: usize, zeroed: bool) -> Option<*mut u8> {
    if bytes == 0 || bytes > SLAB_MAX_BYTES {
        return None;
    }
    THREAD_SLAB
        .try_with(|slab| slab.borrow_mut().alloc_slot(bytes, zeroed))
        .ok()
}

#[inline(never)]
unsafe fn slab_free(ptr: *mut u8) {
    let _ = THREAD_SLAB.try_with(|slab| {
        slab.borrow_mut().free_slot(ptr);
    });
}

#[inline]
fn slab_drain_idle() {
    let _ = THREAD_SLAB.try_with(|slab| {
        slab.borrow_mut().drain_idle();
    });
}

#[inline]
unsafe fn object_alloc_zeroed(layout: Layout) -> *mut u8 {
    if runtime_allocator_mode() == ALLOCATOR_SLAB && layout.size() <= SLAB_MAX_BYTES {
        if let Some(ptr) = slab_alloc(layout.size(), true) {
            mark_slab_obj_alloc_seen();
            return ptr;
        }
        set_mixed_allocator_mode();
    }
    let raw = alloc_zeroed(layout);
    if raw.is_null() {
        handle_alloc_error(layout);
    }
    if layout.size() <= SLAB_MAX_BYTES {
        mark_sys_obj_alloc_seen();
    }
    raw
}

#[inline]
unsafe fn object_free(ptr: *mut u8, layout: Layout) {
    if layout.size() <= SLAB_MAX_BYTES {
        if mixed_allocator_mode() {
            match THREAD_SLAB.try_with(|slab| slab.borrow().owns_ptr(ptr)) {
                Ok(true) => {
                    slab_free(ptr);
                    return;
                }
                Ok(false) => {
                    dealloc(ptr, layout);
                    return;
                }
                Err(_) => {
                    // TLS already torn down: never risk passing a slab ptr to system dealloc.
                    return;
                }
            }
        } else if runtime_allocator_mode() == ALLOCATOR_SLAB {
            slab_free(ptr);
            return;
        }
    }
    dealloc(ptr, layout);
}

#[inline]
unsafe fn list_block_alloc(layout: Layout, zeroed: bool) -> (*mut u8, bool) {
    if runtime_allocator_mode() == ALLOCATOR_SLAB && layout.size() <= SLAB_MAX_BYTES {
        if let Some(ptr) = slab_alloc(layout.size(), zeroed) {
            return (ptr, true);
        }
    }
    let raw = if zeroed {
        alloc_zeroed(layout)
    } else {
        alloc(layout)
    };
    if raw.is_null() {
        handle_alloc_error(layout);
    }
    (raw, false)
}

#[inline]
unsafe fn list_block_free(ptr: *mut u8, layout: Layout, from_slab: bool) {
    if from_slab {
        slab_free(ptr);
    } else {
        dealloc(ptr, layout);
    }
}

// ---------------------------------------------------------------------------
// Optional runtime counters (v1.4 + v1.8 3A GC/SSCC counters)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct RuntimeCounters {
    pub allocation_count: u64,
    pub allocation_bytes: u64,
    pub list_capacity_grows: u64,
    pub bounds_checks: u64,
    pub runtime_intrinsic_calls: u64,
    pub arc_retain_calls: u64,
    pub arc_release_calls: u64,
    pub arc_deallocations: u64,
    pub string_allocations: u64,
    pub string_bytes_copied: u64,
    pub task_allocations: u64,
    pub task_allocation_bytes: u64,
    pub task_polls: u64,
    pub task_cancellations: u64,
    pub ready_await_fast_path_hits: u64,
    pub await_ready_results: u64,
    pub await_pending_results: u64,
    pub await_error_results: u64,
    pub string_builder_grows: u64,
    pub text_sink_appends: u64,
    pub text_sink_len_reads: u64,
    pub text_sink_clears: u64,
    pub text_materializations: u64,
    pub direct_numeric_appends: u64,
    pub static_string_view_hits: u64,
    pub borrowed_slice_hits: u64,
    pub borrowed_slice_invalidations: u64,
    pub typed_container_hits: u64,
    pub typed_container_materializations: u64,
    pub fused_element_loads: u64,
    pub reserved_list_pushes: u64,
    pub region_allocations: u64,
    pub region_allocation_bytes: u64,
    pub json_literal_specialization_hits: u64,
    pub sync_shadow_clone_hits: u64,
    pub task_elisions: u64,
    pub numeric_format_temp_strings: u64,
    pub gc_collects: u64,
    pub gc_cycles_reclaimed: u64,
    pub gc_time_ns: u64,
    pub purple_enqueued: u64,
    pub sscc_witnesses_inserted: u64,
    pub sscc_barriers_emitted: u64,
    pub sscc_barriers_eliminated_diffscc: u64,
    pub sscc_barriers_eliminated_fresh: u64,
    pub sscc_barriers_eliminated_unique: u64,
    pub sscc_barriers_eliminated_leaf: u64,
    pub sscc_minor_collects: u64,
    pub sscc_major_collects: u64,
    pub sscc_s_old_peak: u64,
    pub gc_max_pause_ns: u64,
    pub sscc_dyn_barriers_executed: u64,
    pub total_nodes_visited: u64,
    pub total_edges_visited: u64,
    pub repeated_node_visits: u64,
    pub max_scan_nodes: u64,
    pub witness_checks: u64,
    pub witness_insertions: u64,
    pub witness_retained: u64,
    pub gc_temp_allocations: u64,
    pub gc_temp_bytes: u64,
    pub trial_time_ns: u64,
    pub rescue_time_ns: u64,
    pub tarjan_time_ns: u64,
    pub cascade_free_time_ns: u64,
    pub sscc_s_new_peak: u64,
    pub live_cycle_capable_peak: u64,
    pub gc_reclaimed_bytes: u64,
    pub sscc_minor_backoff_doublings: u64,
    pub sscc_minor_threshold_peak: u64,
    // Phase 6A.7 Direction 1 (cost model) & Direction 2 (mid-run vs exit-cleanup split) counters:
    // 1. D_nz: non-zero reference decrements (`rc_before > 1 -> rc_after >= 1`)
    pub arc_decref_nonzero: u64,
    pub decref_nonzero_cycle_capable: u64,
    pub decref_nonzero_acyclic: u64,
    // 1b. P1.07 Joisha ISMM 2007 §3.4 BR live-root filtered non-zero decrements
    pub br_live_root_filtered_decrefs: u64,
    pub br_live_root_filtered_cycle_capable: u64,
    // 2. P_enq: purple buffer deduplicated skips & unbufferings on ARC free
    pub purple_already_buffered: u64,
    pub purple_unbuffered_on_free: u64,
    // 3. (1-e)S / I_W: already-witnessed & acyclic dynamic barrier skips
    pub sscc_witness_already_set: u64,
    pub sscc_witness_acyclic_skipped: u64,
    // 4. W & M_W: per-collection entry/exit witness sizes & maintenance ops
    pub sscc_s_new_entry_sum: u64,
    pub sscc_s_old_entry_sum: u64,
    pub sscc_s_new_exit_sum: u64,
    pub sscc_s_old_exit_sum: u64,
    pub sscc_witness_promotions: u64,
    pub sscc_witness_acyclic_discards: u64,
    pub sscc_witness_compressed_discards: u64,
    pub sscc_witness_removed_from_old: u64,
    pub sscc_fvs_sccs_replaced: u64,
    pub sscc_fvs_witnesses_saved: u64,
    pub sscc_witness_unbuffered_on_arc_free: u64,
    pub sscc_witness_unbuffered_on_white_free: u64,
    // 5. V_scan & E_scan (W_scan): per-phase node & edge counts (BR & SSCC)
    pub phase1_nodes_visited: u64,
    pub phase1_edges_visited: u64,
    pub phase2_nodes_visited: u64,
    pub phase2_edges_visited: u64,
    pub phase2b_nodes_visited: u64,
    pub phase2b_edges_visited: u64,
    pub phase3_white_nodes: u64,
    pub phase3_external_releases: u64,
    // 6. Pause quantiles (ns) across all, mid-run, and exit-cleanup collections
    pub gc_pause_p50_ns: u64,
    pub gc_pause_p95_ns: u64,
    pub gc_pause_p99_ns: u64,
    pub gc_midrun_pause_p50_ns: u64,
    pub gc_midrun_pause_p95_ns: u64,
    pub gc_midrun_pause_p99_ns: u64,
    pub gc_exit_cleanup_pause_p50_ns: u64,
    pub gc_exit_cleanup_pause_p95_ns: u64,
    pub gc_exit_cleanup_pause_p99_ns: u64,
    // 7. Mid-run automatic vs. final exit-cleanup split (BR & SSCC)
    pub gc_midrun_collects: u64,
    pub gc_midrun_minor_collects: u64,
    pub gc_midrun_major_collects: u64,
    pub gc_midrun_time_ns: u64,
    pub gc_midrun_max_pause_ns: u64,
    pub gc_midrun_nodes_visited: u64,
    pub gc_midrun_edges_visited: u64,
    pub gc_midrun_cycles_reclaimed: u64,
    pub gc_midrun_reclaimed_bytes: u64,
    pub gc_exit_cleanup_collects: u64,
    pub gc_exit_cleanup_minor_collects: u64,
    pub gc_exit_cleanup_major_collects: u64,
    pub gc_exit_cleanup_time_ns: u64,
    pub gc_exit_cleanup_max_pause_ns: u64,
    pub gc_exit_cleanup_nodes_visited: u64,
    pub gc_exit_cleanup_edges_visited: u64,
    pub gc_exit_cleanup_cycles_reclaimed: u64,
    pub gc_exit_cleanup_reclaimed_bytes: u64,
    // 8. Phase Fix-5A narrow-seed out-degree filter accounting (`P_r^{casc+}` vs `P_r^{casc}`)
    pub narrow_outdeg_candidates_checked: u64,
    pub narrow_outdeg_edges_inspected: u64,
    pub narrow_outdeg_kept: u64,
    pub narrow_outdeg_filter_ns: u64,
}

#[cfg(any(feature = "runtime-counters", test))]
type CounterAtomicU64 = AtomicU64;

#[cfg(not(any(feature = "runtime-counters", test)))]
struct StrippedCounter;

#[cfg(not(any(feature = "runtime-counters", test)))]
impl StrippedCounter {
    const fn new(_: u64) -> Self {
        Self
    }
    #[inline(always)]
    fn load(&self, _: Ordering) -> u64 {
        0
    }
    #[inline(always)]
    fn store(&self, _: u64, _: Ordering) {}
    #[inline(always)]
    fn fetch_add(&self, _: u64, _: Ordering) -> u64 {
        0
    }
    #[inline(always)]
    fn fetch_max(&self, _: u64, _: Ordering) -> u64 {
        0
    }
}

#[cfg(not(any(feature = "runtime-counters", test)))]
type CounterAtomicU64 = StrippedCounter;

#[cfg(any(feature = "runtime-counters", test))]
static RUNTIME_COUNTERS_ENABLED: AtomicBool = AtomicBool::new(false);
#[cfg(test)]
static RUNTIME_COUNTER_TEST_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

#[cfg(test)]
pub(crate) fn runtime_counter_test_lock() -> std::sync::MutexGuard<'static, ()> {
    RUNTIME_COUNTER_TEST_LOCK
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}

#[cfg(test)]
std::thread_local! {
    // Unit tests execute runtime calls concurrently in one process. Keep the
    // opt-in bit local to the test thread so unrelated runtime tests cannot
    // contaminate an absolute counter snapshot while a counter test holds the
    // reset/snapshot lock. Production binaries retain the process-wide flag.
    static TEST_RUNTIME_COUNTERS_ENABLED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}
static ALLOCATION_COUNT: CounterAtomicU64 = CounterAtomicU64::new(0);
static ALLOCATION_BYTES: CounterAtomicU64 = CounterAtomicU64::new(0);
static LIST_CAPACITY_GROWS: CounterAtomicU64 = CounterAtomicU64::new(0);
static BOUNDS_CHECKS: CounterAtomicU64 = CounterAtomicU64::new(0);
static RUNTIME_INTRINSIC_CALLS: CounterAtomicU64 = CounterAtomicU64::new(0);
static ARC_RETAIN_CALLS: CounterAtomicU64 = CounterAtomicU64::new(0);
static ARC_RELEASE_CALLS: CounterAtomicU64 = CounterAtomicU64::new(0);
static ARC_DEALLOCATIONS: CounterAtomicU64 = CounterAtomicU64::new(0);
static STRING_ALLOCATIONS: CounterAtomicU64 = CounterAtomicU64::new(0);
static STRING_BYTES_COPIED: CounterAtomicU64 = CounterAtomicU64::new(0);
static TASK_ALLOCATIONS: CounterAtomicU64 = CounterAtomicU64::new(0);
static TASK_ALLOCATION_BYTES: CounterAtomicU64 = CounterAtomicU64::new(0);
static TASK_POLLS: CounterAtomicU64 = CounterAtomicU64::new(0);
static TASK_CANCELLATIONS: CounterAtomicU64 = CounterAtomicU64::new(0);
static READY_AWAIT_FAST_PATH_HITS: CounterAtomicU64 = CounterAtomicU64::new(0);
static AWAIT_READY_RESULTS: CounterAtomicU64 = CounterAtomicU64::new(0);
static AWAIT_PENDING_RESULTS: CounterAtomicU64 = CounterAtomicU64::new(0);
static AWAIT_ERROR_RESULTS: CounterAtomicU64 = CounterAtomicU64::new(0);
static STRING_BUILDER_GROWS: CounterAtomicU64 = CounterAtomicU64::new(0);
static TEXT_SINK_APPENDS: CounterAtomicU64 = CounterAtomicU64::new(0);
static TEXT_SINK_LEN_READS: CounterAtomicU64 = CounterAtomicU64::new(0);
static TEXT_SINK_CLEARS: CounterAtomicU64 = CounterAtomicU64::new(0);
static TEXT_MATERIALIZATIONS: CounterAtomicU64 = CounterAtomicU64::new(0);
static DIRECT_NUMERIC_APPENDS: CounterAtomicU64 = CounterAtomicU64::new(0);
static STATIC_STRING_VIEW_HITS: CounterAtomicU64 = CounterAtomicU64::new(0);
static BORROWED_SLICE_HITS: CounterAtomicU64 = CounterAtomicU64::new(0);
static BORROWED_SLICE_INVALIDATIONS: CounterAtomicU64 = CounterAtomicU64::new(0);
static TYPED_CONTAINER_HITS: CounterAtomicU64 = CounterAtomicU64::new(0);
static TYPED_CONTAINER_MATERIALIZATIONS: CounterAtomicU64 = CounterAtomicU64::new(0);
static FUSED_ELEMENT_LOADS: CounterAtomicU64 = CounterAtomicU64::new(0);
static RESERVED_LIST_PUSHES: CounterAtomicU64 = CounterAtomicU64::new(0);
static REGION_ALLOCATIONS: CounterAtomicU64 = CounterAtomicU64::new(0);
static REGION_ALLOCATION_BYTES: CounterAtomicU64 = CounterAtomicU64::new(0);
static JSON_LITERAL_SPECIALIZATION_HITS: CounterAtomicU64 = CounterAtomicU64::new(0);
static SYNC_SHADOW_CLONE_HITS: CounterAtomicU64 = CounterAtomicU64::new(0);
static TASK_ELISIONS: CounterAtomicU64 = CounterAtomicU64::new(0);
static NUMERIC_FORMAT_TEMP_STRINGS: CounterAtomicU64 = CounterAtomicU64::new(0);
static GC_COLLECTS: CounterAtomicU64 = CounterAtomicU64::new(0);
static GC_CYCLES_RECLAIMED: CounterAtomicU64 = CounterAtomicU64::new(0);
static GC_TIME_NS: CounterAtomicU64 = CounterAtomicU64::new(0);
static PURPLE_ENQUEUED: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_WITNESSES_INSERTED: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_BARRIERS_EMITTED: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_BARRIERS_ELIMINATED_DIFFSCC: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_BARRIERS_ELIMINATED_FRESH: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_BARRIERS_ELIMINATED_UNIQUE: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_BARRIERS_ELIMINATED_LEAF: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_MINOR_COLLECTS: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_MAJOR_COLLECTS: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_S_OLD_PEAK: CounterAtomicU64 = CounterAtomicU64::new(0);
static GC_MAX_PAUSE_NS: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_DYN_BARRIERS_EXECUTED: CounterAtomicU64 = CounterAtomicU64::new(0);
static TOTAL_NODES_VISITED: CounterAtomicU64 = CounterAtomicU64::new(0);
static TOTAL_EDGES_VISITED: CounterAtomicU64 = CounterAtomicU64::new(0);
static REPEATED_NODE_VISITS: CounterAtomicU64 = CounterAtomicU64::new(0);
static MAX_SCAN_NODES: CounterAtomicU64 = CounterAtomicU64::new(0);
static WITNESS_CHECKS: CounterAtomicU64 = CounterAtomicU64::new(0);
static WITNESS_INSERTIONS: CounterAtomicU64 = CounterAtomicU64::new(0);
static WITNESS_RETAINED: CounterAtomicU64 = CounterAtomicU64::new(0);
static GC_TEMP_ALLOCATIONS: CounterAtomicU64 = CounterAtomicU64::new(0);
static GC_TEMP_BYTES: CounterAtomicU64 = CounterAtomicU64::new(0);
static TRIAL_TIME_NS: CounterAtomicU64 = CounterAtomicU64::new(0);
static RESCUE_TIME_NS: CounterAtomicU64 = CounterAtomicU64::new(0);
static TARJAN_TIME_NS: CounterAtomicU64 = CounterAtomicU64::new(0);
static CASCADE_FREE_TIME_NS: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_S_NEW_PEAK: CounterAtomicU64 = CounterAtomicU64::new(0);
static LIVE_CYCLE_CAPABLE_PEAK: CounterAtomicU64 = CounterAtomicU64::new(0);
static GC_RECLAIMED_BYTES: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_MINOR_BACKOFF_DOUBLINGS: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_MINOR_THRESHOLD_PEAK: CounterAtomicU64 = CounterAtomicU64::new(0);
static ARC_DECREF_NONZERO: CounterAtomicU64 = CounterAtomicU64::new(0);
static DECREF_NONZERO_CYCLE_CAPABLE: CounterAtomicU64 = CounterAtomicU64::new(0);
static DECREF_NONZERO_ACYCLIC: CounterAtomicU64 = CounterAtomicU64::new(0);
static BR_LIVE_ROOT_FILTERED_DECREFS: CounterAtomicU64 = CounterAtomicU64::new(0);
static BR_LIVE_ROOT_FILTERED_CYCLE_CAPABLE: CounterAtomicU64 = CounterAtomicU64::new(0);
static PURPLE_ALREADY_BUFFERED: CounterAtomicU64 = CounterAtomicU64::new(0);
static PURPLE_UNBUFFERED_ON_FREE: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_WITNESS_ALREADY_SET: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_WITNESS_ACYCLIC_SKIPPED: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_S_NEW_ENTRY_SUM: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_S_OLD_ENTRY_SUM: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_S_NEW_EXIT_SUM: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_S_OLD_EXIT_SUM: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_WITNESS_PROMOTIONS: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_WITNESS_ACYCLIC_DISCARDS: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_WITNESS_COMPRESSED_DISCARDS: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_WITNESS_REMOVED_FROM_OLD: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_FVS_SCCS_REPLACED: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_FVS_WITNESSES_SAVED: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_WITNESS_UNBUFFERED_ON_ARC_FREE: CounterAtomicU64 = CounterAtomicU64::new(0);
static SSCC_WITNESS_UNBUFFERED_ON_WHITE_FREE: CounterAtomicU64 = CounterAtomicU64::new(0);
static PHASE1_NODES_VISITED: CounterAtomicU64 = CounterAtomicU64::new(0);
static PHASE1_EDGES_VISITED: CounterAtomicU64 = CounterAtomicU64::new(0);
static PHASE2_NODES_VISITED: CounterAtomicU64 = CounterAtomicU64::new(0);
static PHASE2_EDGES_VISITED: CounterAtomicU64 = CounterAtomicU64::new(0);
static PHASE2B_NODES_VISITED: CounterAtomicU64 = CounterAtomicU64::new(0);
static PHASE2B_EDGES_VISITED: CounterAtomicU64 = CounterAtomicU64::new(0);
static PHASE3_WHITE_NODES: CounterAtomicU64 = CounterAtomicU64::new(0);
static PHASE3_EXTERNAL_RELEASES: CounterAtomicU64 = CounterAtomicU64::new(0);
static GC_MIDRUN_COLLECTS: CounterAtomicU64 = CounterAtomicU64::new(0);
static GC_MIDRUN_MINOR_COLLECTS: CounterAtomicU64 = CounterAtomicU64::new(0);
static GC_MIDRUN_MAJOR_COLLECTS: CounterAtomicU64 = CounterAtomicU64::new(0);
static GC_MIDRUN_TIME_NS: CounterAtomicU64 = CounterAtomicU64::new(0);
static GC_MIDRUN_MAX_PAUSE_NS: CounterAtomicU64 = CounterAtomicU64::new(0);
static GC_MIDRUN_NODES_VISITED: CounterAtomicU64 = CounterAtomicU64::new(0);
static GC_MIDRUN_EDGES_VISITED: CounterAtomicU64 = CounterAtomicU64::new(0);
static GC_MIDRUN_CYCLES_RECLAIMED: CounterAtomicU64 = CounterAtomicU64::new(0);
static GC_MIDRUN_RECLAIMED_BYTES: CounterAtomicU64 = CounterAtomicU64::new(0);
static GC_EXIT_CLEANUP_COLLECTS: CounterAtomicU64 = CounterAtomicU64::new(0);
static GC_EXIT_CLEANUP_MINOR_COLLECTS: CounterAtomicU64 = CounterAtomicU64::new(0);
static GC_EXIT_CLEANUP_MAJOR_COLLECTS: CounterAtomicU64 = CounterAtomicU64::new(0);
static GC_EXIT_CLEANUP_TIME_NS: CounterAtomicU64 = CounterAtomicU64::new(0);
static GC_EXIT_CLEANUP_MAX_PAUSE_NS: CounterAtomicU64 = CounterAtomicU64::new(0);
static GC_EXIT_CLEANUP_NODES_VISITED: CounterAtomicU64 = CounterAtomicU64::new(0);
static GC_EXIT_CLEANUP_EDGES_VISITED: CounterAtomicU64 = CounterAtomicU64::new(0);
static GC_EXIT_CLEANUP_CYCLES_RECLAIMED: CounterAtomicU64 = CounterAtomicU64::new(0);
static GC_EXIT_CLEANUP_RECLAIMED_BYTES: CounterAtomicU64 = CounterAtomicU64::new(0);
static NARROW_OUTDEG_CANDIDATES_CHECKED: CounterAtomicU64 = CounterAtomicU64::new(0);
static NARROW_OUTDEG_EDGES_INSPECTED: CounterAtomicU64 = CounterAtomicU64::new(0);
static NARROW_OUTDEG_KEPT: CounterAtomicU64 = CounterAtomicU64::new(0);
static NARROW_OUTDEG_FILTER_NS: CounterAtomicU64 = CounterAtomicU64::new(0);

#[inline(always)]
pub fn runtime_counters_set_enabled(enabled: bool) {
    #[cfg(any(feature = "runtime-counters", test))]
    {
        RUNTIME_COUNTERS_ENABLED.store(enabled, Ordering::Relaxed);
        #[cfg(test)]
        TEST_RUNTIME_COUNTERS_ENABLED.with(|value| value.set(enabled));
    }
    #[cfg(not(any(feature = "runtime-counters", test)))]
    {
        let _ = enabled;
    }
}

#[inline(always)]
pub fn runtime_counters_enabled() -> bool {
    #[cfg(test)]
    {
        return TEST_RUNTIME_COUNTERS_ENABLED.with(std::cell::Cell::get);
    }
    #[cfg(all(feature = "runtime-counters", not(test)))]
    {
        RUNTIME_COUNTERS_ENABLED.load(Ordering::Relaxed)
    }
    #[cfg(not(any(feature = "runtime-counters", test)))]
    {
        false
    }
}

pub fn runtime_counters_reset() {
    let _ = talqor_gc_collect_exit_cleanup();
    slab_drain_idle();
    let _ = ADAPTIVE_PURPLE_THRESHOLD.try_with(|t| t.set(GC_PURPLE_THRESHOLD));
    // R4/T3: Preserve live `S_OLD` witnesses across counter resets and sync `SSCC_S_OLD_PEAK`.
    let (s_new_len, s_old_len) = SSCC_STATE
        .try_with(|s| {
            let mut st = s.borrow_mut();
            st.cycle_allocs_since_major = 0;
            st.total_cycle_allocs = 0;
            st.adaptive_minor_threshold = 0;
            st.major_epoch_live_base = 0;
            st.adaptive_major_threshold = 0;
            st.w_only_allocs_since_gc = 0;
            st.w_only_live_base = 0;
            let nlen = st.s_new.len();
            let olen = st.s_old.len();
            st.s_new_peak = nlen;
            st.s_old_peak = olen;
            (nlen, olen)
        })
        .unwrap_or((0, 0));
    let _ = TOTAL_CYCLE_CAPABLE_ALLOCS.try_with(|c| c.set(0));
    let _ = BUDGET_CYCLE_ALLOCS_SINCE_GC.try_with(|c| c.set(0));
    let _ = BUDGET_CYCLE_BYTES_SINCE_GC.try_with(|c| c.set(0));
    let _ = SSCC_TOTAL_ALLOC_BYTES_SINCE_GC.try_with(|c| c.set(0));
    let _ = CUMULATIVE_TOTAL_ALLOC_BYTES.try_with(|c| c.set(0));
    let cur_live = LIVE_CYCLE_CAPABLE_OBJECTS.try_with(Cell::get).unwrap_or(0);
    ALLOCATION_COUNT.store(0, Ordering::Relaxed);
    ALLOCATION_BYTES.store(0, Ordering::Relaxed);
    LIST_CAPACITY_GROWS.store(0, Ordering::Relaxed);
    BOUNDS_CHECKS.store(0, Ordering::Relaxed);
    RUNTIME_INTRINSIC_CALLS.store(0, Ordering::Relaxed);
    ARC_RETAIN_CALLS.store(0, Ordering::Relaxed);
    ARC_RELEASE_CALLS.store(0, Ordering::Relaxed);
    ARC_DEALLOCATIONS.store(0, Ordering::Relaxed);
    STRING_ALLOCATIONS.store(0, Ordering::Relaxed);
    STRING_BYTES_COPIED.store(0, Ordering::Relaxed);
    TASK_ALLOCATIONS.store(0, Ordering::Relaxed);
    TASK_ALLOCATION_BYTES.store(0, Ordering::Relaxed);
    TASK_POLLS.store(0, Ordering::Relaxed);
    TASK_CANCELLATIONS.store(0, Ordering::Relaxed);
    READY_AWAIT_FAST_PATH_HITS.store(0, Ordering::Relaxed);
    AWAIT_READY_RESULTS.store(0, Ordering::Relaxed);
    AWAIT_PENDING_RESULTS.store(0, Ordering::Relaxed);
    AWAIT_ERROR_RESULTS.store(0, Ordering::Relaxed);
    STRING_BUILDER_GROWS.store(0, Ordering::Relaxed);
    TEXT_SINK_APPENDS.store(0, Ordering::Relaxed);
    TEXT_SINK_LEN_READS.store(0, Ordering::Relaxed);
    TEXT_SINK_CLEARS.store(0, Ordering::Relaxed);
    TEXT_MATERIALIZATIONS.store(0, Ordering::Relaxed);
    DIRECT_NUMERIC_APPENDS.store(0, Ordering::Relaxed);
    STATIC_STRING_VIEW_HITS.store(0, Ordering::Relaxed);
    BORROWED_SLICE_HITS.store(0, Ordering::Relaxed);
    BORROWED_SLICE_INVALIDATIONS.store(0, Ordering::Relaxed);
    TYPED_CONTAINER_HITS.store(0, Ordering::Relaxed);
    TYPED_CONTAINER_MATERIALIZATIONS.store(0, Ordering::Relaxed);
    FUSED_ELEMENT_LOADS.store(0, Ordering::Relaxed);
    RESERVED_LIST_PUSHES.store(0, Ordering::Relaxed);
    REGION_ALLOCATIONS.store(0, Ordering::Relaxed);
    REGION_ALLOCATION_BYTES.store(0, Ordering::Relaxed);
    JSON_LITERAL_SPECIALIZATION_HITS.store(0, Ordering::Relaxed);
    SYNC_SHADOW_CLONE_HITS.store(0, Ordering::Relaxed);
    TASK_ELISIONS.store(0, Ordering::Relaxed);
    NUMERIC_FORMAT_TEMP_STRINGS.store(0, Ordering::Relaxed);
    GC_COLLECTS.store(0, Ordering::Relaxed);
    GC_CYCLES_RECLAIMED.store(0, Ordering::Relaxed);
    GC_TIME_NS.store(0, Ordering::Relaxed);
    PURPLE_ENQUEUED.store(0, Ordering::Relaxed);
    SSCC_WITNESSES_INSERTED.store(0, Ordering::Relaxed);
    SSCC_BARRIERS_EMITTED.store(0, Ordering::Relaxed);
    SSCC_BARRIERS_ELIMINATED_DIFFSCC.store(0, Ordering::Relaxed);
    SSCC_BARRIERS_ELIMINATED_FRESH.store(0, Ordering::Relaxed);
    SSCC_BARRIERS_ELIMINATED_UNIQUE.store(0, Ordering::Relaxed);
    SSCC_BARRIERS_ELIMINATED_LEAF.store(0, Ordering::Relaxed);
    SSCC_MINOR_COLLECTS.store(0, Ordering::Relaxed);
    SSCC_MAJOR_COLLECTS.store(0, Ordering::Relaxed);
    SSCC_S_OLD_PEAK.store(s_old_len as u64, Ordering::Relaxed);
    GC_MAX_PAUSE_NS.store(0, Ordering::Relaxed);
    SSCC_DYN_BARRIERS_EXECUTED.store(0, Ordering::Relaxed);
    TOTAL_NODES_VISITED.store(0, Ordering::Relaxed);
    TOTAL_EDGES_VISITED.store(0, Ordering::Relaxed);
    REPEATED_NODE_VISITS.store(0, Ordering::Relaxed);
    MAX_SCAN_NODES.store(0, Ordering::Relaxed);
    WITNESS_CHECKS.store(0, Ordering::Relaxed);
    WITNESS_INSERTIONS.store(0, Ordering::Relaxed);
    WITNESS_RETAINED.store(0, Ordering::Relaxed);
    GC_TEMP_ALLOCATIONS.store(0, Ordering::Relaxed);
    GC_TEMP_BYTES.store(0, Ordering::Relaxed);
    TRIAL_TIME_NS.store(0, Ordering::Relaxed);
    RESCUE_TIME_NS.store(0, Ordering::Relaxed);
    TARJAN_TIME_NS.store(0, Ordering::Relaxed);
    CASCADE_FREE_TIME_NS.store(0, Ordering::Relaxed);
    SSCC_S_NEW_PEAK.store(s_new_len as u64, Ordering::Relaxed);
    LIVE_CYCLE_CAPABLE_PEAK.store(cur_live as u64, Ordering::Relaxed);
    GC_RECLAIMED_BYTES.store(0, Ordering::Relaxed);
    SSCC_MINOR_BACKOFF_DOUBLINGS.store(0, Ordering::Relaxed);
    SSCC_MINOR_THRESHOLD_PEAK.store(0, Ordering::Relaxed);
    ARC_DECREF_NONZERO.store(0, Ordering::Relaxed);
    DECREF_NONZERO_CYCLE_CAPABLE.store(0, Ordering::Relaxed);
    DECREF_NONZERO_ACYCLIC.store(0, Ordering::Relaxed);
    BR_LIVE_ROOT_FILTERED_DECREFS.store(0, Ordering::Relaxed);
    BR_LIVE_ROOT_FILTERED_CYCLE_CAPABLE.store(0, Ordering::Relaxed);
    PURPLE_ALREADY_BUFFERED.store(0, Ordering::Relaxed);
    PURPLE_UNBUFFERED_ON_FREE.store(0, Ordering::Relaxed);
    SSCC_WITNESS_ALREADY_SET.store(0, Ordering::Relaxed);
    SSCC_WITNESS_ACYCLIC_SKIPPED.store(0, Ordering::Relaxed);
    SSCC_S_NEW_ENTRY_SUM.store(0, Ordering::Relaxed);
    SSCC_S_OLD_ENTRY_SUM.store(0, Ordering::Relaxed);
    SSCC_S_NEW_EXIT_SUM.store(0, Ordering::Relaxed);
    SSCC_S_OLD_EXIT_SUM.store(0, Ordering::Relaxed);
    SSCC_WITNESS_PROMOTIONS.store(0, Ordering::Relaxed);
    SSCC_WITNESS_ACYCLIC_DISCARDS.store(0, Ordering::Relaxed);
    SSCC_WITNESS_COMPRESSED_DISCARDS.store(0, Ordering::Relaxed);
    SSCC_WITNESS_REMOVED_FROM_OLD.store(0, Ordering::Relaxed);
    SSCC_FVS_SCCS_REPLACED.store(0, Ordering::Relaxed);
    SSCC_FVS_WITNESSES_SAVED.store(0, Ordering::Relaxed);
    SSCC_WITNESS_UNBUFFERED_ON_ARC_FREE.store(0, Ordering::Relaxed);
    SSCC_WITNESS_UNBUFFERED_ON_WHITE_FREE.store(0, Ordering::Relaxed);
    PHASE1_NODES_VISITED.store(0, Ordering::Relaxed);
    PHASE1_EDGES_VISITED.store(0, Ordering::Relaxed);
    PHASE2_NODES_VISITED.store(0, Ordering::Relaxed);
    PHASE2_EDGES_VISITED.store(0, Ordering::Relaxed);
    PHASE2B_NODES_VISITED.store(0, Ordering::Relaxed);
    PHASE2B_EDGES_VISITED.store(0, Ordering::Relaxed);
    PHASE3_WHITE_NODES.store(0, Ordering::Relaxed);
    PHASE3_EXTERNAL_RELEASES.store(0, Ordering::Relaxed);
    GC_MIDRUN_COLLECTS.store(0, Ordering::Relaxed);
    GC_MIDRUN_MINOR_COLLECTS.store(0, Ordering::Relaxed);
    GC_MIDRUN_MAJOR_COLLECTS.store(0, Ordering::Relaxed);
    GC_MIDRUN_TIME_NS.store(0, Ordering::Relaxed);
    GC_MIDRUN_MAX_PAUSE_NS.store(0, Ordering::Relaxed);
    GC_MIDRUN_NODES_VISITED.store(0, Ordering::Relaxed);
    GC_MIDRUN_EDGES_VISITED.store(0, Ordering::Relaxed);
    GC_MIDRUN_CYCLES_RECLAIMED.store(0, Ordering::Relaxed);
    GC_MIDRUN_RECLAIMED_BYTES.store(0, Ordering::Relaxed);
    GC_EXIT_CLEANUP_COLLECTS.store(0, Ordering::Relaxed);
    GC_EXIT_CLEANUP_MINOR_COLLECTS.store(0, Ordering::Relaxed);
    GC_EXIT_CLEANUP_MAJOR_COLLECTS.store(0, Ordering::Relaxed);
    GC_EXIT_CLEANUP_TIME_NS.store(0, Ordering::Relaxed);
    GC_EXIT_CLEANUP_MAX_PAUSE_NS.store(0, Ordering::Relaxed);
    GC_EXIT_CLEANUP_NODES_VISITED.store(0, Ordering::Relaxed);
    GC_EXIT_CLEANUP_EDGES_VISITED.store(0, Ordering::Relaxed);
    GC_EXIT_CLEANUP_CYCLES_RECLAIMED.store(0, Ordering::Relaxed);
    GC_EXIT_CLEANUP_RECLAIMED_BYTES.store(0, Ordering::Relaxed);
    NARROW_OUTDEG_CANDIDATES_CHECKED.store(0, Ordering::Relaxed);
    NARROW_OUTDEG_EDGES_INSPECTED.store(0, Ordering::Relaxed);
    NARROW_OUTDEG_KEPT.store(0, Ordering::Relaxed);
    NARROW_OUTDEG_FILTER_NS.store(0, Ordering::Relaxed);
    #[cfg(any(feature = "runtime-counters", test))]
    {
        let _ = GC_PAUSE_SAMPLES_NS.try_with(|v| v.borrow_mut().clear());
        let _ = GC_MIDRUN_PAUSE_SAMPLES_NS.try_with(|v| v.borrow_mut().clear());
        let _ = GC_EXIT_CLEANUP_PAUSE_SAMPLES_NS.try_with(|v| v.borrow_mut().clear());
        let _ = GC_ROUND_LOG_SEQ.try_with(|c| c.set(0));
        let _ = GC_SEEN_NODES.try_with(|s| s.borrow_mut().clear());
    }
}

fn compute_pause_quantiles_ns(samples: &[u64]) -> (u64, u64, u64) {
    if samples.is_empty() {
        return (0, 0, 0);
    }
    let mut sorted = samples.to_vec();
    sorted.sort_unstable();
    let n = sorted.len();
    let pick = |pct: usize| -> u64 {
        let idx = ((pct.saturating_mul(n)).saturating_add(99) / 100)
            .saturating_sub(1)
            .min(n - 1);
        sorted[idx]
    };
    (pick(50), pick(95), pick(99))
}

/// Snapshot raw per-round GC pause durations in nanoseconds: `(all, midrun, exit_cleanup)`.
pub fn runtime_gc_pause_samples_ns() -> (Vec<u64>, Vec<u64>, Vec<u64>) {
    #[cfg(any(feature = "runtime-counters", test))]
    {
        let all = GC_PAUSE_SAMPLES_NS
            .try_with(|v| v.borrow().clone())
            .unwrap_or_default();
        let midrun = GC_MIDRUN_PAUSE_SAMPLES_NS
            .try_with(|v| v.borrow().clone())
            .unwrap_or_default();
        let exit_cleanup = GC_EXIT_CLEANUP_PAUSE_SAMPLES_NS
            .try_with(|v| v.borrow().clone())
            .unwrap_or_default();
        (all, midrun, exit_cleanup)
    }
    #[cfg(not(any(feature = "runtime-counters", test)))]
    {
        (Vec::new(), Vec::new(), Vec::new())
    }
}

#[inline(always)]
fn record_gc_pause_ns(ns: u64, is_midrun: bool) {
    #[cfg(any(feature = "runtime-counters", test))]
    {
        let _ = GC_PAUSE_SAMPLES_NS.try_with(|v| v.borrow_mut().push(ns));
        if is_midrun {
            let _ = GC_MIDRUN_PAUSE_SAMPLES_NS.try_with(|v| v.borrow_mut().push(ns));
        } else {
            let _ = GC_EXIT_CLEANUP_PAUSE_SAMPLES_NS.try_with(|v| v.borrow_mut().push(ns));
        }
    }
    #[cfg(not(any(feature = "runtime-counters", test)))]
    {
        let _ = (ns, is_midrun);
    }
}

pub fn runtime_counters_snapshot() -> RuntimeCounters {
    let (all_pauses, midrun_pauses, exit_pauses) = runtime_gc_pause_samples_ns();
    let (gc_pause_p50_ns, gc_pause_p95_ns, gc_pause_p99_ns) =
        compute_pause_quantiles_ns(&all_pauses);
    let (gc_midrun_pause_p50_ns, gc_midrun_pause_p95_ns, gc_midrun_pause_p99_ns) =
        compute_pause_quantiles_ns(&midrun_pauses);
    let (
        gc_exit_cleanup_pause_p50_ns,
        gc_exit_cleanup_pause_p95_ns,
        gc_exit_cleanup_pause_p99_ns,
    ) = compute_pause_quantiles_ns(&exit_pauses);
    RuntimeCounters {
        allocation_count: ALLOCATION_COUNT.load(Ordering::Relaxed),
        allocation_bytes: ALLOCATION_BYTES.load(Ordering::Relaxed),
        list_capacity_grows: LIST_CAPACITY_GROWS.load(Ordering::Relaxed),
        bounds_checks: BOUNDS_CHECKS.load(Ordering::Relaxed),
        runtime_intrinsic_calls: RUNTIME_INTRINSIC_CALLS.load(Ordering::Relaxed),
        arc_retain_calls: ARC_RETAIN_CALLS.load(Ordering::Relaxed),
        arc_release_calls: ARC_RELEASE_CALLS.load(Ordering::Relaxed),
        arc_deallocations: ARC_DEALLOCATIONS.load(Ordering::Relaxed),
        string_allocations: STRING_ALLOCATIONS.load(Ordering::Relaxed),
        string_bytes_copied: STRING_BYTES_COPIED.load(Ordering::Relaxed),
        task_allocations: TASK_ALLOCATIONS.load(Ordering::Relaxed),
        task_allocation_bytes: TASK_ALLOCATION_BYTES.load(Ordering::Relaxed),
        task_polls: TASK_POLLS.load(Ordering::Relaxed),
        task_cancellations: TASK_CANCELLATIONS.load(Ordering::Relaxed),
        ready_await_fast_path_hits: READY_AWAIT_FAST_PATH_HITS.load(Ordering::Relaxed),
        await_ready_results: AWAIT_READY_RESULTS.load(Ordering::Relaxed),
        await_pending_results: AWAIT_PENDING_RESULTS.load(Ordering::Relaxed),
        await_error_results: AWAIT_ERROR_RESULTS.load(Ordering::Relaxed),
        string_builder_grows: STRING_BUILDER_GROWS.load(Ordering::Relaxed),
        text_sink_appends: TEXT_SINK_APPENDS.load(Ordering::Relaxed),
        text_sink_len_reads: TEXT_SINK_LEN_READS.load(Ordering::Relaxed),
        text_sink_clears: TEXT_SINK_CLEARS.load(Ordering::Relaxed),
        text_materializations: TEXT_MATERIALIZATIONS.load(Ordering::Relaxed),
        direct_numeric_appends: DIRECT_NUMERIC_APPENDS.load(Ordering::Relaxed),
        static_string_view_hits: STATIC_STRING_VIEW_HITS.load(Ordering::Relaxed),
        borrowed_slice_hits: BORROWED_SLICE_HITS.load(Ordering::Relaxed),
        borrowed_slice_invalidations: BORROWED_SLICE_INVALIDATIONS.load(Ordering::Relaxed),
        typed_container_hits: TYPED_CONTAINER_HITS.load(Ordering::Relaxed),
        typed_container_materializations: TYPED_CONTAINER_MATERIALIZATIONS.load(Ordering::Relaxed),
        fused_element_loads: FUSED_ELEMENT_LOADS.load(Ordering::Relaxed),
        reserved_list_pushes: RESERVED_LIST_PUSHES.load(Ordering::Relaxed),
        region_allocations: REGION_ALLOCATIONS.load(Ordering::Relaxed),
        region_allocation_bytes: REGION_ALLOCATION_BYTES.load(Ordering::Relaxed),
        json_literal_specialization_hits: JSON_LITERAL_SPECIALIZATION_HITS.load(Ordering::Relaxed),
        sync_shadow_clone_hits: SYNC_SHADOW_CLONE_HITS.load(Ordering::Relaxed),
        task_elisions: TASK_ELISIONS.load(Ordering::Relaxed),
        numeric_format_temp_strings: NUMERIC_FORMAT_TEMP_STRINGS.load(Ordering::Relaxed),
        gc_collects: GC_COLLECTS.load(Ordering::Relaxed),
        gc_cycles_reclaimed: GC_CYCLES_RECLAIMED.load(Ordering::Relaxed),
        gc_time_ns: GC_TIME_NS.load(Ordering::Relaxed),
        purple_enqueued: PURPLE_ENQUEUED.load(Ordering::Relaxed),
        sscc_witnesses_inserted: SSCC_WITNESSES_INSERTED.load(Ordering::Relaxed),
        sscc_barriers_emitted: SSCC_BARRIERS_EMITTED.load(Ordering::Relaxed),
        sscc_barriers_eliminated_diffscc: SSCC_BARRIERS_ELIMINATED_DIFFSCC.load(Ordering::Relaxed),
        sscc_barriers_eliminated_fresh: SSCC_BARRIERS_ELIMINATED_FRESH.load(Ordering::Relaxed),
        sscc_barriers_eliminated_unique: SSCC_BARRIERS_ELIMINATED_UNIQUE.load(Ordering::Relaxed),
        sscc_barriers_eliminated_leaf: SSCC_BARRIERS_ELIMINATED_LEAF.load(Ordering::Relaxed),
        sscc_minor_collects: SSCC_MINOR_COLLECTS.load(Ordering::Relaxed),
        sscc_major_collects: SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed),
        sscc_s_old_peak: SSCC_S_OLD_PEAK.load(Ordering::Relaxed),
        gc_max_pause_ns: GC_MAX_PAUSE_NS.load(Ordering::Relaxed),
        sscc_dyn_barriers_executed: SSCC_DYN_BARRIERS_EXECUTED.load(Ordering::Relaxed),
        total_nodes_visited: TOTAL_NODES_VISITED.load(Ordering::Relaxed),
        total_edges_visited: TOTAL_EDGES_VISITED.load(Ordering::Relaxed),
        repeated_node_visits: REPEATED_NODE_VISITS.load(Ordering::Relaxed),
        max_scan_nodes: MAX_SCAN_NODES.load(Ordering::Relaxed),
        witness_checks: WITNESS_CHECKS.load(Ordering::Relaxed),
        witness_insertions: WITNESS_INSERTIONS.load(Ordering::Relaxed),
        witness_retained: WITNESS_RETAINED.load(Ordering::Relaxed),
        gc_temp_allocations: GC_TEMP_ALLOCATIONS.load(Ordering::Relaxed),
        gc_temp_bytes: GC_TEMP_BYTES.load(Ordering::Relaxed),
        trial_time_ns: TRIAL_TIME_NS.load(Ordering::Relaxed),
        rescue_time_ns: RESCUE_TIME_NS.load(Ordering::Relaxed),
        tarjan_time_ns: TARJAN_TIME_NS.load(Ordering::Relaxed),
        cascade_free_time_ns: CASCADE_FREE_TIME_NS.load(Ordering::Relaxed),
        sscc_s_new_peak: SSCC_S_NEW_PEAK.load(Ordering::Relaxed),
        live_cycle_capable_peak: LIVE_CYCLE_CAPABLE_PEAK.load(Ordering::Relaxed),
        gc_reclaimed_bytes: GC_RECLAIMED_BYTES.load(Ordering::Relaxed),
        sscc_minor_backoff_doublings: SSCC_MINOR_BACKOFF_DOUBLINGS.load(Ordering::Relaxed),
        sscc_minor_threshold_peak: SSCC_MINOR_THRESHOLD_PEAK.load(Ordering::Relaxed),
        arc_decref_nonzero: ARC_DECREF_NONZERO.load(Ordering::Relaxed),
        decref_nonzero_cycle_capable: DECREF_NONZERO_CYCLE_CAPABLE.load(Ordering::Relaxed),
        decref_nonzero_acyclic: DECREF_NONZERO_ACYCLIC.load(Ordering::Relaxed),
        br_live_root_filtered_decrefs: BR_LIVE_ROOT_FILTERED_DECREFS.load(Ordering::Relaxed),
        br_live_root_filtered_cycle_capable: BR_LIVE_ROOT_FILTERED_CYCLE_CAPABLE
            .load(Ordering::Relaxed),
        purple_already_buffered: PURPLE_ALREADY_BUFFERED.load(Ordering::Relaxed),
        purple_unbuffered_on_free: PURPLE_UNBUFFERED_ON_FREE.load(Ordering::Relaxed),
        sscc_witness_already_set: SSCC_WITNESS_ALREADY_SET.load(Ordering::Relaxed),
        sscc_witness_acyclic_skipped: SSCC_WITNESS_ACYCLIC_SKIPPED.load(Ordering::Relaxed),
        sscc_s_new_entry_sum: SSCC_S_NEW_ENTRY_SUM.load(Ordering::Relaxed),
        sscc_s_old_entry_sum: SSCC_S_OLD_ENTRY_SUM.load(Ordering::Relaxed),
        sscc_s_new_exit_sum: SSCC_S_NEW_EXIT_SUM.load(Ordering::Relaxed),
        sscc_s_old_exit_sum: SSCC_S_OLD_EXIT_SUM.load(Ordering::Relaxed),
        sscc_witness_promotions: SSCC_WITNESS_PROMOTIONS.load(Ordering::Relaxed),
        sscc_witness_acyclic_discards: SSCC_WITNESS_ACYCLIC_DISCARDS.load(Ordering::Relaxed),
        sscc_witness_compressed_discards: SSCC_WITNESS_COMPRESSED_DISCARDS.load(Ordering::Relaxed),
        sscc_witness_removed_from_old: SSCC_WITNESS_REMOVED_FROM_OLD.load(Ordering::Relaxed),
        sscc_fvs_sccs_replaced: SSCC_FVS_SCCS_REPLACED.load(Ordering::Relaxed),
        sscc_fvs_witnesses_saved: SSCC_FVS_WITNESSES_SAVED.load(Ordering::Relaxed),
        sscc_witness_unbuffered_on_arc_free: SSCC_WITNESS_UNBUFFERED_ON_ARC_FREE
            .load(Ordering::Relaxed),
        sscc_witness_unbuffered_on_white_free: SSCC_WITNESS_UNBUFFERED_ON_WHITE_FREE
            .load(Ordering::Relaxed),
        phase1_nodes_visited: PHASE1_NODES_VISITED.load(Ordering::Relaxed),
        phase1_edges_visited: PHASE1_EDGES_VISITED.load(Ordering::Relaxed),
        phase2_nodes_visited: PHASE2_NODES_VISITED.load(Ordering::Relaxed),
        phase2_edges_visited: PHASE2_EDGES_VISITED.load(Ordering::Relaxed),
        phase2b_nodes_visited: PHASE2B_NODES_VISITED.load(Ordering::Relaxed),
        phase2b_edges_visited: PHASE2B_EDGES_VISITED.load(Ordering::Relaxed),
        phase3_white_nodes: PHASE3_WHITE_NODES.load(Ordering::Relaxed),
        phase3_external_releases: PHASE3_EXTERNAL_RELEASES.load(Ordering::Relaxed),
        gc_pause_p50_ns,
        gc_pause_p95_ns,
        gc_pause_p99_ns,
        gc_midrun_pause_p50_ns,
        gc_midrun_pause_p95_ns,
        gc_midrun_pause_p99_ns,
        gc_exit_cleanup_pause_p50_ns,
        gc_exit_cleanup_pause_p95_ns,
        gc_exit_cleanup_pause_p99_ns,
        gc_midrun_collects: GC_MIDRUN_COLLECTS.load(Ordering::Relaxed),
        gc_midrun_minor_collects: GC_MIDRUN_MINOR_COLLECTS.load(Ordering::Relaxed),
        gc_midrun_major_collects: GC_MIDRUN_MAJOR_COLLECTS.load(Ordering::Relaxed),
        gc_midrun_time_ns: GC_MIDRUN_TIME_NS.load(Ordering::Relaxed),
        gc_midrun_max_pause_ns: GC_MIDRUN_MAX_PAUSE_NS.load(Ordering::Relaxed),
        gc_midrun_nodes_visited: GC_MIDRUN_NODES_VISITED.load(Ordering::Relaxed),
        gc_midrun_edges_visited: GC_MIDRUN_EDGES_VISITED.load(Ordering::Relaxed),
        gc_midrun_cycles_reclaimed: GC_MIDRUN_CYCLES_RECLAIMED.load(Ordering::Relaxed),
        gc_midrun_reclaimed_bytes: GC_MIDRUN_RECLAIMED_BYTES.load(Ordering::Relaxed),
        gc_exit_cleanup_collects: GC_EXIT_CLEANUP_COLLECTS.load(Ordering::Relaxed),
        gc_exit_cleanup_minor_collects: GC_EXIT_CLEANUP_MINOR_COLLECTS.load(Ordering::Relaxed),
        gc_exit_cleanup_major_collects: GC_EXIT_CLEANUP_MAJOR_COLLECTS.load(Ordering::Relaxed),
        gc_exit_cleanup_time_ns: GC_EXIT_CLEANUP_TIME_NS.load(Ordering::Relaxed),
        gc_exit_cleanup_max_pause_ns: GC_EXIT_CLEANUP_MAX_PAUSE_NS.load(Ordering::Relaxed),
        gc_exit_cleanup_nodes_visited: GC_EXIT_CLEANUP_NODES_VISITED.load(Ordering::Relaxed),
        gc_exit_cleanup_edges_visited: GC_EXIT_CLEANUP_EDGES_VISITED.load(Ordering::Relaxed),
        gc_exit_cleanup_cycles_reclaimed: GC_EXIT_CLEANUP_CYCLES_RECLAIMED.load(Ordering::Relaxed),
        gc_exit_cleanup_reclaimed_bytes: GC_EXIT_CLEANUP_RECLAIMED_BYTES.load(Ordering::Relaxed),
        narrow_outdeg_candidates_checked: NARROW_OUTDEG_CANDIDATES_CHECKED.load(Ordering::Relaxed),
        narrow_outdeg_edges_inspected: NARROW_OUTDEG_EDGES_INSPECTED.load(Ordering::Relaxed),
        narrow_outdeg_kept: NARROW_OUTDEG_KEPT.load(Ordering::Relaxed),
        narrow_outdeg_filter_ns: NARROW_OUTDEG_FILTER_NS.load(Ordering::Relaxed),
    }
}

fn push_u64_json_array(out: &mut String, values: &[u64]) {
    out.push('[');
    for (i, &v) in values.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "{}", v);
    }
    out.push(']');
}

fn format_runtime_counters_json(
    c: &RuntimeCounters,
    all_pauses: &[u64],
    midrun_pauses: &[u64],
    exit_pauses: &[u64],
) -> String {
    let runtime_element_load_fallbacks = c
        .runtime_intrinsic_calls
        .saturating_sub(c.borrowed_slice_hits + c.fused_element_loads);
    let sscc_barriers_eliminated_total = c
        .sscc_barriers_eliminated_diffscc
        .saturating_add(c.sscc_barriers_eliminated_fresh)
        .saturating_add(c.sscc_barriers_eliminated_unique)
        .saturating_add(c.sscc_barriers_eliminated_leaf);
    let sscc_barriers_total = c
        .sscc_barriers_emitted
        .saturating_add(sscc_barriers_eliminated_total);
    let sscc_witness_maint_ops = c
        .sscc_witness_promotions
        .saturating_add(c.sscc_witness_acyclic_discards)
        .saturating_add(c.sscc_witness_compressed_discards)
        .saturating_add(c.sscc_witness_removed_from_old)
        .saturating_add(c.sscc_witness_unbuffered_on_arc_free)
        .saturating_add(c.sscc_witness_unbuffered_on_white_free);
    let mut out = String::with_capacity(
        4608 + (all_pauses.len() + midrun_pauses.len() + exit_pauses.len()) * 10,
    );
    let _ = write!(
        out,
        "{{\
        \"allocation_count\":{},\
        \"allocation_bytes\":{},\
        \"list_capacity_grows\":{},\
        \"bounds_checks\":{},\
        \"runtime_intrinsic_calls\":{},\
        \"arc_retain_calls\":{},\
        \"arc_release_calls\":{},\
        \"arc_deallocations\":{},\
        \"string_allocations\":{},\
        \"string_bytes_copied\":{},\
        \"task_allocations\":{},\
        \"task_allocation_bytes\":{},\
        \"task_polls\":{},\
        \"task_cancellations\":{},\
        \"ready_await_fast_path_hits\":{},\
        \"await_ready_results\":{},\
        \"await_pending_results\":{},\
        \"await_error_results\":{},\
        \"string_builder_grows\":{},\
        \"text_sink_appends\":{},\
        \"text_sink_len_reads\":{},\
        \"text_sink_clears\":{},\
        \"text_materializations\":{},\
        \"direct_numeric_appends\":{},\
        \"static_string_view_hits\":{},\
        \"borrowed_slice_hits\":{},\
        \"borrowed_slice_invalidations\":{},\
        \"typed_container_hits\":{},\
        \"typed_container_materializations\":{},\
        \"fused_element_loads\":{},\
        \"reserved_list_pushes\":{},\
        \"region_allocations\":{},\
        \"region_allocation_bytes\":{},\
        \"json_literal_specialization_hits\":{},\
        \"sync_shadow_clone_hits\":{},\
        \"task_elisions\":{},\
        \"numeric_format_temp_strings\":{},\
        \"text_sink_direct_byte_appends\":{},\
        \"text_sink_heap_materializations\":{},\
        \"text_sink_capacity_growths\":{},\
        \"text_sink_terminal_users\":{},\
        \"typed_buffer_allocations\":{},\
        \"typed_buffer_stores\":{},\
        \"generic_list_materializations\":{},\
        \"typed_buffer_escape_fallbacks\":{},\
        \"raw_slice_loads\":{},\
        \"typed_buffer_loads\":{},\
        \"fused_unchecked_loads\":{},\
        \"runtime_element_load_fallbacks\":{},\
        \"sync_shadow_inlined_calls\":{},\
        \"ready_chain_direct_exprs\":{},\
        \"pending_runtime_preserved\":{},\
        \"gc_collects\":{},\
        \"gc_cycles_reclaimed\":{},\
        \"gc_time_ns\":{},\
        \"purple_enqueued\":{},\
        \"sscc_witnesses_inserted\":{},\
        \"sscc_barriers_emitted\":{},\
        \"sscc_barriers_eliminated_diffscc\":{},\
        \"sscc_barriers_eliminated_fresh\":{},\
        \"sscc_barriers_eliminated_unique\":{},\
        \"sscc_barriers_eliminated_leaf\":{},\
        \"sscc_minor_collects\":{},\
        \"sscc_major_collects\":{},\
        \"sscc_s_old_peak\":{},\
        \"gc_max_pause_ns\":{},\
        \"sscc_dyn_barriers_executed\":{},\
        \"total_nodes_visited\":{},\
        \"total_edges_visited\":{},\
        \"repeated_node_visits\":{},\
        \"max_scan_nodes\":{},\
        \"witness_checks\":{},\
        \"witness_insertions\":{},\
        \"witness_retained\":{},\
        \"gc_temp_allocations\":{},\
        \"gc_temp_bytes\":{},\
        \"trial_time_ns\":{},\
        \"rescue_time_ns\":{},\
        \"tarjan_time_ns\":{},\
        \"cascade_free_time_ns\":{},\
        \"sscc_s_new_peak\":{},\
        \"live_cycle_capable_peak\":{},\
        \"gc_reclaimed_bytes\":{},\
        \"sscc_minor_backoff_doublings\":{},\
        \"sscc_minor_threshold_peak\":{},\
        \"arc_decref_nonzero\":{},\
        \"decref_nonzero_cycle_capable\":{},\
        \"decref_nonzero_acyclic\":{},\
        \"br_live_root_filtered_decrefs\":{},\
        \"br_live_root_filtered_cycle_capable\":{},\
        \"purple_already_buffered\":{},\
        \"purple_unbuffered_on_free\":{},\
        \"sscc_barriers_eliminated_total\":{},\
        \"sscc_barriers_total\":{},\
        \"sscc_witness_inserted\":{},\
        \"sscc_witness_already_set\":{},\
        \"sscc_witness_acyclic_skipped\":{},\
        \"sscc_s_new_entry_sum\":{},\
        \"sscc_s_old_entry_sum\":{},\
        \"sscc_s_new_exit_sum\":{},\
        \"sscc_s_old_exit_sum\":{},\
        \"sscc_witness_promotions\":{},\
        \"sscc_witness_acyclic_discards\":{},\
        \"sscc_witness_compressed_discards\":{},\
        \"sscc_witness_removed_from_old\":{},\
        \"sscc_fvs_sccs_replaced\":{},\
        \"sscc_fvs_witnesses_saved\":{},\
        \"sscc_witness_unbuffered_on_arc_free\":{},\
        \"sscc_witness_unbuffered_on_white_free\":{},\
        \"sscc_witness_maint_ops\":{},\
        \"phase1_nodes_visited\":{},\
        \"phase1_edges_visited\":{},\
        \"phase2_nodes_visited\":{},\
        \"phase2_edges_visited\":{},\
        \"phase2b_nodes_visited\":{},\
        \"phase2b_edges_visited\":{},\
        \"phase3_white_nodes\":{},\
        \"phase3_external_releases\":{},\
        \"gc_pause_p50_ns\":{},\
        \"gc_pause_p95_ns\":{},\
        \"gc_pause_p99_ns\":{},\
        \"gc_midrun_pause_p50_ns\":{},\
        \"gc_midrun_pause_p95_ns\":{},\
        \"gc_midrun_pause_p99_ns\":{},\
        \"gc_exit_cleanup_pause_p50_ns\":{},\
        \"gc_exit_cleanup_pause_p95_ns\":{},\
        \"gc_exit_cleanup_pause_p99_ns\":{},\
        \"gc_midrun_collects\":{},\
        \"gc_midrun_minor_collects\":{},\
        \"gc_midrun_major_collects\":{},\
        \"gc_midrun_time_ns\":{},\
        \"gc_midrun_max_pause_ns\":{},\
        \"gc_midrun_nodes_visited\":{},\
        \"gc_midrun_edges_visited\":{},\
        \"gc_midrun_cycles_reclaimed\":{},\
        \"gc_midrun_reclaimed_bytes\":{},\
        \"gc_exit_cleanup_collects\":{},\
        \"gc_exit_cleanup_minor_collects\":{},\
        \"gc_exit_cleanup_major_collects\":{},\
        \"gc_exit_cleanup_time_ns\":{},\
        \"gc_exit_cleanup_max_pause_ns\":{},\
        \"gc_exit_cleanup_nodes_visited\":{},\
        \"gc_exit_cleanup_edges_visited\":{},\
        \"gc_exit_cleanup_cycles_reclaimed\":{},\
        \"gc_exit_cleanup_reclaimed_bytes\":{},\
        \"narrow_outdeg_candidates_checked\":{},\
        \"narrow_outdeg_edges_inspected\":{},\
        \"narrow_outdeg_kept\":{},\
        \"narrow_outdeg_filter_ns\":{}",
        c.allocation_count,
        c.allocation_bytes,
        c.list_capacity_grows,
        c.bounds_checks,
        c.runtime_intrinsic_calls,
        c.arc_retain_calls,
        c.arc_release_calls,
        c.arc_deallocations,
        c.string_allocations,
        c.string_bytes_copied,
        c.task_allocations,
        c.task_allocation_bytes,
        c.task_polls,
        c.task_cancellations,
        c.ready_await_fast_path_hits,
        c.await_ready_results,
        c.await_pending_results,
        c.await_error_results,
        c.string_builder_grows,
        c.text_sink_appends,
        c.text_sink_len_reads,
        c.text_sink_clears,
        c.text_materializations,
        c.direct_numeric_appends,
        c.static_string_view_hits,
        c.borrowed_slice_hits,
        c.borrowed_slice_invalidations,
        c.typed_container_hits,
        c.typed_container_materializations,
        c.fused_element_loads,
        c.reserved_list_pushes,
        c.region_allocations,
        c.region_allocation_bytes,
        c.json_literal_specialization_hits,
        c.sync_shadow_clone_hits,
        c.task_elisions,
        c.numeric_format_temp_strings,
        c.string_bytes_copied,
        c.text_materializations,
        c.string_builder_grows,
        c.text_materializations,
        c.typed_container_hits,
        c.reserved_list_pushes,
        c.typed_container_materializations,
        c.borrowed_slice_invalidations,
        c.borrowed_slice_hits,
        c.typed_container_hits,
        c.fused_element_loads,
        runtime_element_load_fallbacks,
        c.sync_shadow_clone_hits,
        c.task_elisions,
        c.await_pending_results,
        c.gc_collects,
        c.gc_cycles_reclaimed,
        c.gc_time_ns,
        c.purple_enqueued,
        c.sscc_witnesses_inserted,
        c.sscc_barriers_emitted,
        c.sscc_barriers_eliminated_diffscc,
        c.sscc_barriers_eliminated_fresh,
        c.sscc_barriers_eliminated_unique,
        c.sscc_barriers_eliminated_leaf,
        c.sscc_minor_collects,
        c.sscc_major_collects,
        c.sscc_s_old_peak,
        c.gc_max_pause_ns,
        c.sscc_dyn_barriers_executed,
        c.total_nodes_visited,
        c.total_edges_visited,
        c.repeated_node_visits,
        c.max_scan_nodes,
        c.witness_checks,
        c.witness_insertions,
        c.witness_retained,
        c.gc_temp_allocations,
        c.gc_temp_bytes,
        c.trial_time_ns,
        c.rescue_time_ns,
        c.tarjan_time_ns,
        c.cascade_free_time_ns,
        c.sscc_s_new_peak,
        c.live_cycle_capable_peak,
        c.gc_reclaimed_bytes,
        c.sscc_minor_backoff_doublings,
        c.sscc_minor_threshold_peak,
        c.arc_decref_nonzero,
        c.decref_nonzero_cycle_capable,
        c.decref_nonzero_acyclic,
        c.br_live_root_filtered_decrefs,
        c.br_live_root_filtered_cycle_capable,
        c.purple_already_buffered,
        c.purple_unbuffered_on_free,
        sscc_barriers_eliminated_total,
        sscc_barriers_total,
        c.sscc_witnesses_inserted,
        c.sscc_witness_already_set,
        c.sscc_witness_acyclic_skipped,
        c.sscc_s_new_entry_sum,
        c.sscc_s_old_entry_sum,
        c.sscc_s_new_exit_sum,
        c.sscc_s_old_exit_sum,
        c.sscc_witness_promotions,
        c.sscc_witness_acyclic_discards,
        c.sscc_witness_compressed_discards,
        c.sscc_witness_removed_from_old,
        c.sscc_fvs_sccs_replaced,
        c.sscc_fvs_witnesses_saved,
        c.sscc_witness_unbuffered_on_arc_free,
        c.sscc_witness_unbuffered_on_white_free,
        sscc_witness_maint_ops,
        c.phase1_nodes_visited,
        c.phase1_edges_visited,
        c.phase2_nodes_visited,
        c.phase2_edges_visited,
        c.phase2b_nodes_visited,
        c.phase2b_edges_visited,
        c.phase3_white_nodes,
        c.phase3_external_releases,
        c.gc_pause_p50_ns,
        c.gc_pause_p95_ns,
        c.gc_pause_p99_ns,
        c.gc_midrun_pause_p50_ns,
        c.gc_midrun_pause_p95_ns,
        c.gc_midrun_pause_p99_ns,
        c.gc_exit_cleanup_pause_p50_ns,
        c.gc_exit_cleanup_pause_p95_ns,
        c.gc_exit_cleanup_pause_p99_ns,
        c.gc_midrun_collects,
        c.gc_midrun_minor_collects,
        c.gc_midrun_major_collects,
        c.gc_midrun_time_ns,
        c.gc_midrun_max_pause_ns,
        c.gc_midrun_nodes_visited,
        c.gc_midrun_edges_visited,
        c.gc_midrun_cycles_reclaimed,
        c.gc_midrun_reclaimed_bytes,
        c.gc_exit_cleanup_collects,
        c.gc_exit_cleanup_minor_collects,
        c.gc_exit_cleanup_major_collects,
        c.gc_exit_cleanup_time_ns,
        c.gc_exit_cleanup_max_pause_ns,
        c.gc_exit_cleanup_nodes_visited,
        c.gc_exit_cleanup_edges_visited,
        c.gc_exit_cleanup_cycles_reclaimed,
        c.gc_exit_cleanup_reclaimed_bytes,
        c.narrow_outdeg_candidates_checked,
        c.narrow_outdeg_edges_inspected,
        c.narrow_outdeg_kept,
        c.narrow_outdeg_filter_ns,
    );
    out.push_str(",\"gc_pause_ns_samples\":");
    push_u64_json_array(&mut out, all_pauses);
    out.push_str(",\"gc_midrun_pause_ns_samples\":");
    push_u64_json_array(&mut out, midrun_pauses);
    out.push_str(",\"gc_exit_cleanup_pause_ns_samples\":");
    push_u64_json_array(&mut out, exit_pauses);
    out.push('}');
    out
}

pub fn runtime_counters_json() -> String {
    let (all_pauses, midrun_pauses, exit_pauses) = runtime_gc_pause_samples_ns();
    let snap = runtime_counters_snapshot();
    format_runtime_counters_json(&snap, &all_pauses, &midrun_pauses, &exit_pauses)
}

#[no_mangle]
pub extern "C" fn talqor_runtime_counters_enable(enabled: i64) {
    #[cfg(not(any(feature = "runtime-counters", test)))]
    if enabled != 0 {
        eprintln!(
            "error: runtime counters are compiled out in this build; rebuild with --features runtime-counters"
        );
        std::process::exit(1);
    }
    runtime_counters_set_enabled(enabled != 0);
}

#[no_mangle]
pub extern "C" fn talqor_runtime_counters_reset() {
    runtime_counters_reset();
}

#[no_mangle]
pub extern "C" fn talqor_runtime_counters_print_json() {
    runtime_counters_set_enabled(false);
    eprintln!("RUNTIME_COUNTERS_JSON {}", runtime_counters_json());
}

#[no_mangle]
pub extern "C" fn talqor_rt_record_sscc_compile_stats(
    emitted: i64,
    elim_diffscc: i64,
    elim_fresh: i64,
    elim_unique: i64,
    elim_leaf: i64,
) {
    if emitted > 0 {
        counter_add(&SSCC_BARRIERS_EMITTED, emitted as u64);
    }
    if elim_diffscc > 0 {
        counter_add(&SSCC_BARRIERS_ELIMINATED_DIFFSCC, elim_diffscc as u64);
    }
    if elim_fresh > 0 {
        counter_add(&SSCC_BARRIERS_ELIMINATED_FRESH, elim_fresh as u64);
    }
    if elim_unique > 0 {
        counter_add(&SSCC_BARRIERS_ELIMINATED_UNIQUE, elim_unique as u64);
    }
    if elim_leaf > 0 {
        counter_add(&SSCC_BARRIERS_ELIMINATED_LEAF, elim_leaf as u64);
    }
}

#[inline(always)]
fn counter_add(counter: &CounterAtomicU64, amount: u64) {
    #[cfg(any(feature = "runtime-counters", test))]
    if runtime_counters_enabled() {
        counter.fetch_add(amount, Ordering::Relaxed);
    }
    #[cfg(not(any(feature = "runtime-counters", test)))]
    {
        let _ = (counter, amount);
    }
}

#[inline(always)]
fn counter_inc(counter: &CounterAtomicU64) {
    counter_add(counter, 1);
}

#[inline(always)]
fn counter_max(counter: &CounterAtomicU64, value: u64) {
    #[cfg(any(feature = "runtime-counters", test))]
    if runtime_counters_enabled() {
        counter.fetch_max(value, Ordering::Relaxed);
    }
    #[cfg(not(any(feature = "runtime-counters", test)))]
    {
        let _ = (counter, value);
    }
}

#[inline(always)]
fn note_decref_nonzero_enabled(cycle_capable: bool) {
    #[cfg(any(feature = "runtime-counters", test))]
    {
        ARC_DECREF_NONZERO.fetch_add(1, Ordering::Relaxed);
        if cycle_capable {
            DECREF_NONZERO_CYCLE_CAPABLE.fetch_add(1, Ordering::Relaxed);
        } else {
            DECREF_NONZERO_ACYCLIC.fetch_add(1, Ordering::Relaxed);
        }
    }
    #[cfg(not(any(feature = "runtime-counters", test)))]
    {
        let _ = cycle_capable;
    }
}

#[inline(always)]
fn note_decref_nonzero(cycle_capable: bool) {
    #[cfg(any(feature = "runtime-counters", test))]
    if runtime_counters_enabled() {
        note_decref_nonzero_enabled(cycle_capable);
    }
    #[cfg(not(any(feature = "runtime-counters", test)))]
    {
        let _ = cycle_capable;
    }
}

#[inline(always)]
fn note_br_live_root_filtered_enabled(cycle_capable: bool) {
    #[cfg(any(feature = "runtime-counters", test))]
    {
        BR_LIVE_ROOT_FILTERED_DECREFS.fetch_add(1, Ordering::Relaxed);
        if cycle_capable {
            BR_LIVE_ROOT_FILTERED_CYCLE_CAPABLE.fetch_add(1, Ordering::Relaxed);
        }
    }
    #[cfg(not(any(feature = "runtime-counters", test)))]
    {
        let _ = cycle_capable;
    }
}

#[inline(always)]
fn gc_counters_note_node_freed(key: (i64, usize)) {
    #[cfg(any(feature = "runtime-counters", test))]
    if runtime_counters_enabled() {
        let _ = GC_SEEN_NODES.try_with(|s| {
            let mut seen = s.borrow_mut();
            if !seen.is_empty() {
                seen.remove(&key);
            }
        });
    }
    #[cfg(not(any(feature = "runtime-counters", test)))]
    {
        let _ = key;
    }
}

#[inline(always)]
fn gc_temp_vec_cap<T>(v: &Vec<T>, allocs: &mut u64, bytes: &mut u64) {
    let cap = v.capacity();
    if cap > 0 {
        *allocs = allocs.saturating_add(1);
        *bytes = bytes.saturating_add((cap.saturating_mul(size_of::<T>())) as u64);
    }
}

#[inline(always)]
fn gc_temp_deque_cap<T>(q: &VecDeque<T>, allocs: &mut u64, bytes: &mut u64) {
    let cap = q.capacity();
    if cap > 0 {
        *allocs = allocs.saturating_add(1);
        *bytes = bytes.saturating_add((cap.saturating_mul(size_of::<T>())) as u64);
    }
}

#[inline(always)]
fn gc_temp_map_cap<K, V, S>(m: &HashMap<K, V, S>, allocs: &mut u64, bytes: &mut u64) {
    let cap = m.capacity();
    if cap > 0 {
        let slot_bytes = size_of::<K>() + size_of::<V>() + 1;
        *allocs = allocs.saturating_add(1);
        *bytes = bytes.saturating_add((cap.saturating_mul(slot_bytes)) as u64);
    }
}

#[inline(always)]
fn gc_temp_set_cap<K, S>(s: &HashSet<K, S>, allocs: &mut u64, bytes: &mut u64) {
    let cap = s.capacity();
    if cap > 0 {
        let slot_bytes = size_of::<K>() + 1;
        *allocs = allocs.saturating_add(1);
        *bytes = bytes.saturating_add((cap.saturating_mul(slot_bytes)) as u64);
    }
}

#[inline(always)]
fn elapsed_ns_u64(t0: Instant) -> u64 {
    t0.elapsed().as_nanos().min(u64::MAX as u128) as u64
}

#[inline(always)]
fn note_arc_deallocation() {
    counter_inc(&ARC_DEALLOCATIONS);
}

/// Unconditional fast-path total-allocated-bytes backstop hook (compiled in even
/// without `feature = "runtime-counters"`). Executes a single relaxed atomic load
/// with zero TLS traffic when `--sscc-total-alloc-backstop=0`.
///
/// Latch-only: NEVER runs GC directly (callers flush via `maybe_flush_backstop_gc()`
/// strictly at safe points with initialized headers and zero active `&mut` borrows).
#[inline(always)]
pub(crate) fn note_sscc_total_alloc_bytes(bytes: usize) {
    if bytes == 0 {
        return;
    }
    #[cfg(any(feature = "runtime-counters", test))]
    if gc_round_log_enabled() {
        let _ = CUMULATIVE_TOTAL_ALLOC_BYTES
            .try_with(|c| c.set(c.get().saturating_add(bytes as u64)));
    }
    let limit = runtime_sscc_total_alloc_backstop_bytes();
    if limit != 0 {
        note_sscc_total_alloc_bytes_slow(bytes as u64, limit);
    }
}

#[cold]
#[inline(never)]
fn note_sscc_total_alloc_bytes_slow(bytes: u64, limit: u64) {
    if !is_sscc_family_mode(runtime_cycle_collector_mode())
        || IN_GC.try_with(Cell::get).unwrap_or(true)
    {
        return;
    }
    let w_nonempty = SSCC_STATE
        .try_with(|s| s.borrow().total_len() > 0)
        .unwrap_or(false);
    if !w_nonempty {
        let _ = SSCC_TOTAL_ALLOC_BYTES_SINCE_GC.try_with(|c| c.set(0));
        return;
    }
    let hit = SSCC_TOTAL_ALLOC_BYTES_SINCE_GC
        .try_with(|c| {
            let next = c.get().saturating_add(bytes);
            c.set(next);
            next >= limit
        })
        .unwrap_or(false);
    if hit {
        let _ = SSCC_TOTAL_ALLOC_BYTES_SINCE_GC.try_with(|c| c.set(0));
        record_pending_gc(PendingGcKind::Major);
    }
}

/// Flush a backstop-latched pending `MajorGC` strictly at an outermost safe point
/// (`GC_DEFER_DEPTH == 0 && ARC_RELEASE_DEPTH == 0 && !IN_GC`, zero `&mut` borrows).
/// Zero TLS cost when `--sscc-total-alloc-backstop=0`.
#[inline(always)]
pub(crate) fn maybe_flush_backstop_gc() {
    if runtime_sscc_total_alloc_backstop_bytes() != 0 {
        let _ = flush_pending_gc();
    }
}

pub fn runtime_sscc_total_alloc_bytes_since_gc() -> u64 {
    SSCC_TOTAL_ALLOC_BYTES_SINCE_GC
        .try_with(Cell::get)
        .unwrap_or(0)
}

pub fn runtime_cumulative_total_alloc_bytes() -> u64 {
    CUMULATIVE_TOTAL_ALLOC_BYTES
        .try_with(Cell::get)
        .unwrap_or(0)
}

pub fn runtime_has_pending_gc() -> bool {
    has_pending_gc()
}

/// Execute `f` inside a no-flush `GcStoreDeferGuard` (identical to the `mu_4..mu_5`
/// split-store window). Used by integration tests verifying deferred backstop latching.
pub fn with_gc_store_defer_no_flush<F: FnOnce() -> R, R>(f: F) -> R {
    let _defer = GcStoreDeferGuard::enter(false);
    f()
}

#[inline(always)]
fn note_allocation(bytes: usize) {
    note_sscc_total_alloc_bytes(bytes);
    #[cfg(any(feature = "runtime-counters", test))]
    if runtime_counters_enabled() {
        ALLOCATION_COUNT.fetch_add(1, Ordering::Relaxed);
        ALLOCATION_BYTES.fetch_add(bytes as u64, Ordering::Relaxed);
    }
}

#[inline(always)]
fn note_string_allocation(bytes: usize) {
    note_sscc_total_alloc_bytes(size_of::<TalqorString>() + bytes);
    #[cfg(any(feature = "runtime-counters", test))]
    if runtime_counters_enabled() {
        STRING_ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        ALLOCATION_COUNT.fetch_add(1, Ordering::Relaxed);
        ALLOCATION_BYTES.fetch_add((size_of::<String>() + bytes) as u64, Ordering::Relaxed);
    }
}

#[inline(always)]
fn note_task_allocation(bytes: usize) {
    note_sscc_total_alloc_bytes(bytes);
    #[cfg(any(feature = "runtime-counters", test))]
    if runtime_counters_enabled() {
        TASK_ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        TASK_ALLOCATION_BYTES.fetch_add(bytes as u64, Ordering::Relaxed);
        ALLOCATION_COUNT.fetch_add(1, Ordering::Relaxed);
        ALLOCATION_BYTES.fetch_add(bytes as u64, Ordering::Relaxed);
    }
}

// ---------------------------------------------------------------------------
// Type tags for heterogeneous storage (collections, closures)
// ---------------------------------------------------------------------------

pub const TAG_INT: i64 = 0;
pub const TAG_FLOAT: i64 = 1;
pub const TAG_BOOL: i64 = 2;
pub const TAG_STRING: i64 = 3;
pub const TAG_NONE: i64 = 4;
pub const TAG_OBJECT: i64 = 5;
pub const TAG_LIST: i64 = 6;
pub const TAG_TUPLE: i64 = 7;
pub const TAG_DICT: i64 = 8;
pub const TAG_VECTOR: i64 = 9;
pub const TAG_CLOSURE: i64 = 10;
pub const TAG_ITERATOR: i64 = 11;
pub const TAG_TASK: i64 = 12;
pub const TAG_PYOBJECT: i64 = 13;
pub const TAG_TENSOR: i64 = 14;
pub const TAG_WEAK: i64 = 15;
pub const TAG_UNKNOWN_ANY: i64 = -2;
pub const TAG_UNKNOWN_ANY_CONSUME: i64 = -3;

/// ARC-managed string allocation. The pointer exposed through the runtime ABI
/// always addresses this header; generated code must not assume a Rust
/// `String` starts at the returned address.
#[repr(C)]
pub struct TalqorString {
    // Keep the payload first for compatibility with existing runtime helpers
    // that borrow the pointer as `*const String`. The allocation itself is a
    // TalqorString and ARC uses the complete header.
    pub value: String,
    pub ref_count: i64,
}

pub const IMMORTAL_STRING_REFCOUNT: i64 = i64::MAX;

// Task status codes — match ADR 0003 and codegen expectations.
// Exposed to generated code as i64 for a uniform Cranelift signature.
pub const TASK_PENDING: i64 = 0;
pub const TASK_READY: i64 = 1;
pub const TASK_ERROR: i64 = 2;

fn string_ptr_no_flush(text: impl Into<String>) -> i64 {
    let text = text.into();
    note_string_allocation(text.len());
    Box::into_raw(Box::new(TalqorString {
        value: text,
        ref_count: 1,
    })) as i64
}

fn string_ptr(text: impl Into<String>) -> i64 {
    let raw = string_ptr_no_flush(text);
    maybe_flush_backstop_gc();
    raw
}

#[inline]
unsafe fn string_ref<'a>(ptr: i64) -> &'a String {
    &(*(ptr as *const TalqorString)).value
}

fn clone_string(ptr: i64) -> String {
    if ptr == 0 {
        String::new()
    } else {
        unsafe { string_ref(ptr) }.clone()
    }
}

fn raise_runtime_error(message: impl Into<String>) {
    let msg_ptr = string_ptr_no_flush(message.into());
    talqor_raise(msg_ptr);
    talqor_arc_release(TAG_STRING, msg_ptr);
}

fn digest_hex(bytes: &[u8]) -> String {
    let mut text = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        let high = byte >> 4;
        let low = byte & 0x0f;
        text.push(match high {
            0..=9 => (b'0' + high) as char,
            _ => (b'a' + (high - 10)) as char,
        });
        text.push(match low {
            0..=9 => (b'0' + low) as char,
            _ => (b'a' + (low - 10)) as char,
        });
    }
    text
}

fn json_to_tagged(value: &serde_json::Value) -> (i64, i64) {
    match value {
        serde_json::Value::Null => (TAG_NONE, 0),
        serde_json::Value::Bool(v) => (TAG_BOOL, if *v { 1 } else { 0 }),
        serde_json::Value::Number(v) => {
            if let Some(int_value) = v.as_i64() {
                (TAG_INT, int_value)
            } else if let Some(float_value) = v.as_f64() {
                (TAG_FLOAT, float_value.to_bits() as i64)
            } else {
                (TAG_NONE, 0)
            }
        }
        serde_json::Value::String(v) => (TAG_STRING, string_ptr(v.clone())),
        serde_json::Value::Array(items) => {
            let list_ptr = talqor_list_new();
            for item in items {
                let (tag, data) = json_to_tagged(item);
                talqor_list_push(list_ptr, tag, data);
                talqor_arc_release(tag, data);
            }
            (TAG_LIST, list_ptr)
        }
        serde_json::Value::Object(entries) => {
            let dict_ptr = talqor_dict_new();
            for (key, item) in entries {
                let key_ptr = string_ptr(key.clone());
                let (tag, data) = json_to_tagged(item);
                talqor_dict_set(dict_ptr, key_ptr, tag, data);
                talqor_arc_release(TAG_STRING, key_ptr);
                talqor_arc_release(tag, data);
            }
            (TAG_DICT, dict_ptr)
        }
    }
}

fn tagged_to_json(tag: i64, data: i64) -> serde_json::Value {
    match tag {
        TAG_NONE => serde_json::Value::Null,
        TAG_BOOL => serde_json::Value::Bool(data != 0),
        TAG_INT => serde_json::Value::Number(serde_json::Number::from(data)),
        TAG_FLOAT => serde_json::Number::from_f64(f64::from_bits(data as u64))
            .map(serde_json::Value::Number)
            .unwrap_or(serde_json::Value::Null),
        TAG_STRING => serde_json::Value::String(clone_string(data)),
        TAG_LIST => {
            if data == 0 {
                return serde_json::Value::Array(Vec::new());
            }
            let list = unsafe { &*(data as *const TalqorList) };
            let slice = talqor_list_data_slice(list);
            let mut values = Vec::with_capacity(slice.len());
            for (index, &val) in slice.iter().enumerate() {
                let elem_tag = talqor_list_tag_at(list, index, val);
                values.push(tagged_to_json(elem_tag, val));
            }
            serde_json::Value::Array(values)
        }
        TAG_DICT => {
            let mut map = serde_json::Map::new();
            if data == 0 {
                return serde_json::Value::Object(map);
            }
            let dict = unsafe { &*(data as *const TalqorDict) };
            for index in 0..dict.keys.len() {
                map.insert(
                    dict.keys[index].clone(),
                    tagged_to_json(dict.value_tags[index], dict.value_data[index]),
                );
            }
            serde_json::Value::Object(map)
        }
        _ => serde_json::Value::Null,
    }
}

#[inline]
fn list_number_to_f64(list: &TalqorList, index: usize) -> f64 {
    let slice = talqor_list_data_slice(list);
    let Some(&raw) = slice.get(index) else {
        return 0.0;
    };
    match talqor_list_tag_at(list, index, raw) {
        TAG_INT => raw as f64,
        TAG_FLOAT => f64::from_bits(raw as u64),
        TAG_BOOL => {
            if raw != 0 {
                1.0
            } else {
                0.0
            }
        }
        _ => 0.0,
    }
}

// ---------------------------------------------------------------------------
// Object model — fixed-offset #[repr(C)] classes and boxed structures (ADR 0013)
// ---------------------------------------------------------------------------

/// Type metadata flags stored in `TalqorTypeMeta::flags`.
pub const META_IS_STRUCTURE: i64 = 1 << 0;
pub const META_HAS_DYNAMIC_TAGS: i64 = 1 << 1;
pub const META_NO_ARC_SLOTS: i64 = 1 << 2;
pub const META_MAY_CYCLE: i64 = 1 << 3;

/// Sentinel static slot tags for 2-slot `TyKind::Any` / `ScalarNullable` fields:
/// `SLOT_TAG_DYNAMIC_PAYLOAD` sits at `slot_idx` and its runtime `TAG_*` sits at `slot_idx + 1`.
pub const SLOT_TAG_DYNAMIC_PAYLOAD: i64 = -1;
pub const SLOT_TAG_DYNAMIC_TAG: i64 = -2;
pub const SLOT_TAG_WEAK: i64 = TAG_WEAK;

/// Low-bit flags stored in `TalqorObjectHeader::vtable_ptr` (`TalqorTypeMeta` is 8-byte aligned).
pub const HDR_VTABLE_FLAG_PURPLE: i64 = 1;
pub const HDR_VTABLE_FLAG_HAS_WEAK: i64 = 2;
pub const HDR_VTABLE_FLAG_ACYCLIC: i64 = 4;
pub const HDR_VTABLE_FAST_DEC_MASK: i64 = HDR_VTABLE_FLAG_PURPLE | HDR_VTABLE_FLAG_ACYCLIC;
pub const HDR_VTABLE_PTR_MASK: i64 = !7;

#[inline(always)]
pub const fn header_meta_ptr(vtable_ptr: i64) -> *const TalqorTypeMeta {
    (vtable_ptr & HDR_VTABLE_PTR_MASK) as *const TalqorTypeMeta
}

#[inline(always)]
unsafe fn initial_header_vtable_ptr(meta_ptr: *const TalqorTypeMeta) -> i64 {
    let clean = (meta_ptr as i64) & HDR_VTABLE_PTR_MASK;
    // Under SSCC / SSCC-AllocReg, bit 2 (4) aliases `HDR_VTABLE_FLAG_IN_COMPRESSED_SCC` and must start 0.
    if is_sscc_family_mode(runtime_cycle_collector_mode()) {
        return clean;
    }
    if !meta_ptr.is_null()
        && ((*meta_ptr).flags & (META_MAY_CYCLE | META_HAS_DYNAMIC_TAGS)) == 0
    {
        clean | HDR_VTABLE_FLAG_ACYCLIC
    } else {
        clean
    }
}

#[inline]
pub const fn is_arc_tag(tag: i64) -> bool {
    matches!(
        tag,
        TAG_STRING
            | TAG_OBJECT
            | TAG_LIST
            | TAG_TUPLE
            | TAG_DICT
            | TAG_VECTOR
            | TAG_CLOSURE
            | TAG_ITERATOR
            | TAG_TASK
            | TAG_PYOBJECT
            | TAG_TENSOR
            | TAG_WEAK
    )
}

/// Static (or inline dynamic) class/struct layout & vtable descriptor pointed to
/// by `TalqorObjectHeader::vtable_ptr`.
///
/// Memory layout (`32` bytes header + trailing `slot_tags: [i64; num_slots]` when `!META_HAS_DYNAMIC_TAGS`):
/// - `+0`:  `type_id: i64`
/// - `+8`:  `num_slots: i64`
/// - `+16`: `flags: i64`
/// - `+24`: `vtable_len: i64`
/// - `+32`: `slot_tags: [i64; num_slots]`
#[repr(C)]
pub struct TalqorTypeMeta {
    pub type_id: i64,
    pub num_slots: i64,
    pub flags: i64,
    pub vtable_len: i64,
}

/// Unified contiguous `#[repr(C)]` heap object header for all `TAG_OBJECT` values.
///
/// Memory layout (24 bytes total, ABI frozen):
/// - `+0`:  `ref_count: i64`
/// - `+8`:  `type_id: u32`
/// - `+12`: `gc_buf_slot: u32` (intrusive 1-based slot index + bit-31 `IN_OLD` for `GcNodeBuffer`)
/// - `+16`: `vtable_ptr: i64` (`*const TalqorTypeMeta`)
/// - `+24 .. +(24 + 8 * num_slots)`: inline 8-byte payload slots (`i64` / `f64` bits / pointer)
///
/// When `META_HAS_DYNAMIC_TAGS != 0` (`talqor_obj_new` / `talqor_struct_new`):
/// - `+(24 + 8 * num_slots) .. +(24 + 16 * num_slots)`: mutable `dynamic_tags: [i64; num_slots]` (initialized to `TAG_NONE`)
/// - `+(24 + 16 * num_slots) .. +(56 + 16 * num_slots)`: inline `TalqorTypeMeta`
#[repr(C)]
pub struct TalqorObjectHeader {
    pub ref_count: i64,
    pub type_id: u32,
    pub gc_buf_slot: u32,
    pub vtable_ptr: i64,
}

const _: () = assert!(size_of::<TalqorObjectHeader>() == 24);

pub type TalqorObject = TalqorObjectHeader;

pub const TALQOR_OBJ_HEADER_BYTES: usize = size_of::<TalqorObjectHeader>();
pub const TALQOR_TYPE_META_HEADER_BYTES: usize = size_of::<TalqorTypeMeta>();

#[inline]
unsafe fn obj_meta<'a>(ptr: i64) -> (&'a TalqorObjectHeader, &'a TalqorTypeMeta) {
    let header = &*(ptr as *const TalqorObjectHeader);
    let meta = &*header_meta_ptr(header.vtable_ptr);
    (header, meta)
}

#[inline]
unsafe fn meta_static_tags_ptr(meta: *const TalqorTypeMeta) -> *const i64 {
    (meta as *const u8).add(TALQOR_TYPE_META_HEADER_BYTES) as *const i64
}

#[inline]
#[allow(dead_code)]
pub(crate) unsafe fn meta_vtable_ptrs_ptr(meta: *const TalqorTypeMeta) -> *const usize {
    let num_slots = (*meta).num_slots.max(0) as usize;
    (meta as *const u8).add(TALQOR_TYPE_META_HEADER_BYTES + 8 * num_slots) as *const usize
}

#[inline]
unsafe fn obj_slots_ptr(ptr: i64) -> *const i64 {
    (ptr as *const u8).add(TALQOR_OBJ_HEADER_BYTES) as *const i64
}

#[inline]
unsafe fn obj_slots_mut_ptr(ptr: i64) -> *mut i64 {
    (ptr as *mut u8).add(TALQOR_OBJ_HEADER_BYTES) as *mut i64
}

#[inline]
unsafe fn obj_dynamic_tags_mut_ptr(ptr: i64, num_slots: usize) -> *mut i64 {
    obj_slots_mut_ptr(ptr).add(num_slots)
}

#[inline]
unsafe fn obj_slot_effective_tag(
    vals_ptr: *const i64,
    meta: &TalqorTypeMeta,
    num_slots: usize,
    idx: usize,
) -> i64 {
    if (meta.flags & META_HAS_DYNAMIC_TAGS) != 0 {
        *vals_ptr.add(num_slots + idx)
    } else {
        let static_tag = *meta_static_tags_ptr(meta as *const TalqorTypeMeta).add(idx);
        if static_tag == SLOT_TAG_DYNAMIC_PAYLOAD {
            if idx + 1 < num_slots {
                *vals_ptr.add(idx + 1)
            } else {
                TAG_NONE
            }
        } else if static_tag == SLOT_TAG_DYNAMIC_TAG {
            TAG_INT
        } else {
            static_tag
        }
    }
}

#[inline]
fn fixed_object_layout(num_slots: usize) -> Layout {
    let total_bytes = num_slots
        .checked_mul(size_of::<i64>())
        .and_then(|s| s.checked_add(TALQOR_OBJ_HEADER_BYTES))
        .expect("fixed object size overflow");
    Layout::from_size_align(total_bytes, align_of::<i64>()).expect("valid fixed object layout")
}

#[inline]
fn dynamic_object_layout(num_slots: usize) -> (Layout, usize) {
    let meta_offset = num_slots
        .checked_mul(size_of::<i64>() * 2)
        .and_then(|s| s.checked_add(TALQOR_OBJ_HEADER_BYTES))
        .expect("dynamic object size overflow");
    let total_bytes = meta_offset
        .checked_add(TALQOR_TYPE_META_HEADER_BYTES)
        .expect("dynamic object meta overflow");
    let layout =
        Layout::from_size_align(total_bytes, align_of::<i64>()).expect("valid dynamic object layout");
    (layout, meta_offset)
}

#[no_mangle]
pub extern "C" fn talqor_null_obj_error() {
    raise_runtime_error("null object dereference");
}

#[no_mangle]
pub extern "C" fn talqor_negative_repeat_error() {
    raise_runtime_error("list repeat count cannot be negative");
}

#[no_mangle]
pub extern "C" fn talqor_obj_alloc_meta(meta_ptr: i64) -> i64 {
    let clean_meta_ptr = meta_ptr & HDR_VTABLE_PTR_MASK;
    if clean_meta_ptr == 0 {
        raise_runtime_error("null type metadata");
        return 0;
    }
    debug_assert_eq!(
        meta_ptr, clean_meta_ptr,
        "TalqorTypeMeta pointer must be 8-byte aligned with cleared flag bits"
    );
    let meta = unsafe { &*(clean_meta_ptr as *const TalqorTypeMeta) };
    let num_slots = meta.num_slots.max(0) as usize;
    let layout = fixed_object_layout(num_slots);
    note_allocation(layout.size());
    let raw = unsafe { object_alloc_zeroed(layout) };
    let header = raw as *mut TalqorObjectHeader;
    unsafe {
        (*header).ref_count = 1;
        (*header).type_id = u32::try_from(meta.type_id).expect("object type_id fits u32");
        (*header).gc_buf_slot = 0;
        (*header).vtable_ptr = initial_header_vtable_ptr(meta as *const TalqorTypeMeta);
    }
    if (meta.flags & (META_MAY_CYCLE | META_HAS_DYNAMIC_TAGS)) != 0 {
        note_cycle_capable_alloc(TAG_OBJECT, raw as usize, layout.size());
    } else {
        maybe_flush_backstop_gc();
    }
    raw as i64
}

fn alloc_dynamic_tagged_object(class_id: i64, num_fields: i64, is_structure: bool) -> i64 {
    let num_slots = num_fields.max(0) as usize;
    let (layout, meta_offset) = dynamic_object_layout(num_slots);
    note_allocation(layout.size());
    let raw = unsafe { object_alloc_zeroed(layout) };
    unsafe {
        let inline_meta = raw.add(meta_offset) as *mut TalqorTypeMeta;
        (*inline_meta).type_id = class_id;
        (*inline_meta).num_slots = num_slots as i64;
        (*inline_meta).flags =
            META_HAS_DYNAMIC_TAGS | if is_structure { META_IS_STRUCTURE } else { 0 };
        (*inline_meta).vtable_len = 0;

        let header = raw as *mut TalqorObjectHeader;
        (*header).ref_count = 1;
        (*header).type_id = u32::try_from(class_id).expect("dynamic object class_id fits u32");
        (*header).gc_buf_slot = 0;
        (*header).vtable_ptr = initial_header_vtable_ptr(inline_meta as *const TalqorTypeMeta);

        if num_slots > 0 {
            let tags_ptr = obj_dynamic_tags_mut_ptr(raw as i64, num_slots);
            std::slice::from_raw_parts_mut(tags_ptr, num_slots).fill(TAG_NONE);
        }
    }
    note_cycle_capable_alloc(TAG_OBJECT, raw as usize, layout.size());
    raw as i64
}

#[no_mangle]
pub extern "C" fn talqor_obj_new(class_id: i64, num_fields: i64) -> i64 {
    alloc_dynamic_tagged_object(class_id, num_fields, false)
}

#[no_mangle]
pub extern "C" fn talqor_struct_new(class_id: i64, num_fields: i64) -> i64 {
    alloc_dynamic_tagged_object(class_id, num_fields, true)
}

#[no_mangle]
pub extern "C" fn talqor_struct_box_meta(src_stack_ptr: i64, meta_ptr: i64) -> i64 {
    let _defer = GcDeferGuard::enter();
    let clean_meta_ptr = header_meta_ptr(meta_ptr);
    if src_stack_ptr == 0 || clean_meta_ptr.is_null() {
        raise_runtime_error("null struct dereference");
        return 0;
    }
    let box_ptr = talqor_obj_alloc_meta(clean_meta_ptr as i64);
    if box_ptr == 0 {
        return 0;
    }
    unsafe {
        let meta = &*clean_meta_ptr;
        let num_slots = meta.num_slots.max(0) as usize;
        if num_slots > 0 {
            let src_words = src_stack_ptr as *const i64;
            let dst_words = obj_slots_mut_ptr(box_ptr);
            std::ptr::copy_nonoverlapping(src_words, dst_words, num_slots);
            if (meta.flags & META_NO_ARC_SLOTS) == 0 && (meta.flags & META_HAS_DYNAMIC_TAGS) == 0 {
                let static_tags = meta_static_tags_ptr(clean_meta_ptr);
                for i in 0..num_slots {
                    let st = *static_tags.add(i);
                    let val = *src_words.add(i);
                    if st == SLOT_TAG_DYNAMIC_PAYLOAD {
                        if val != 0 && i + 1 < num_slots {
                            let rt_tag = *src_words.add(i + 1);
                            if is_arc_tag(rt_tag) {
                                talqor_arc_retain(rt_tag, val);
                            }
                        }
                    } else if val != 0 && is_arc_tag(st) {
                        talqor_arc_retain(st, val);
                    }
                }
            }
        }
    }
    box_ptr
}

#[no_mangle]
pub extern "C" fn talqor_struct_unbox_meta(dst_stack_ptr: i64, box_ptr: i64, meta_ptr: i64) {
    let _defer = GcDeferGuard::enter();
    let clean_meta_ptr = header_meta_ptr(meta_ptr);
    if dst_stack_ptr == 0 || box_ptr == 0 || clean_meta_ptr.is_null() {
        raise_runtime_error("null struct dereference");
        return;
    }
    unsafe {
        let meta = &*clean_meta_ptr;
        let num_slots = meta.num_slots.max(0) as usize;
        if num_slots == 0 {
            return;
        }
        let src_words = obj_slots_ptr(box_ptr);
        let dst_words = dst_stack_ptr as *mut i64;
        if (meta.flags & META_NO_ARC_SLOTS) != 0 || (meta.flags & META_HAS_DYNAMIC_TAGS) != 0 {
            if src_words != dst_words as *const i64 {
                std::ptr::copy(src_words, dst_words, num_slots);
            }
            return;
        }
        let static_tags = meta_static_tags_ptr(clean_meta_ptr);
        let mut i = 0;
        while i < num_slots {
            let st = *static_tags.add(i);
            if st == SLOT_TAG_DYNAMIC_PAYLOAD && i + 1 < num_slots {
                let new_val = *src_words.add(i);
                let new_tag = *src_words.add(i + 1);
                if new_val != 0 && is_arc_tag(new_tag) {
                    talqor_arc_retain(new_tag, new_val);
                }
                let old_val = *dst_words.add(i);
                let old_tag = *dst_words.add(i + 1);
                *dst_words.add(i) = new_val;
                *dst_words.add(i + 1) = new_tag;
                if old_val != 0 && is_arc_tag(old_tag) {
                    talqor_arc_release(old_tag, old_val);
                }
                i += 2;
                continue;
            }
            let new_val = *src_words.add(i);
            if is_arc_tag(st) {
                if new_val != 0 {
                    talqor_arc_retain(st, new_val);
                }
                let old_val = *dst_words.add(i);
                *dst_words.add(i) = new_val;
                if old_val != 0 {
                    talqor_arc_release(st, old_val);
                }
            } else {
                *dst_words.add(i) = new_val;
            }
            i += 1;
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_obj_get(ptr: i64, idx: i64) -> i64 {
    if ptr == 0 {
        raise_runtime_error("null object dereference");
        return 0;
    }
    if idx < 0 {
        return 0;
    }
    unsafe {
        let (_, meta) = obj_meta(ptr);
        let num_slots = meta.num_slots.max(0) as usize;
        let i = idx as usize;
        if i < num_slots {
            let vals = obj_slots_ptr(ptr);
            let value = *vals.add(i);
            let tag = obj_slot_effective_tag(vals, meta, num_slots, i);
            if value != 0 && is_arc_tag(tag) {
                talqor_arc_retain(tag, value);
            }
            value
        } else {
            0
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_obj_get_f64(ptr: i64, idx: i64) -> f64 {
    if ptr == 0 {
        raise_runtime_error("null object dereference");
        return 0.0;
    }
    if idx < 0 {
        return 0.0;
    }
    unsafe {
        let (_, meta) = obj_meta(ptr);
        let num_slots = meta.num_slots.max(0) as usize;
        let i = idx as usize;
        if i < num_slots {
            f64::from_bits((*obj_slots_ptr(ptr).add(i)) as u64)
        } else {
            0.0
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_obj_get_tag(ptr: i64, idx: i64) -> i64 {
    if ptr == 0 {
        raise_runtime_error("null object dereference");
        return TAG_NONE;
    }
    if idx < 0 {
        return TAG_NONE;
    }
    unsafe {
        let (_, meta) = obj_meta(ptr);
        let num_slots = meta.num_slots.max(0) as usize;
        let i = idx as usize;
        if i < num_slots {
            obj_slot_effective_tag(obj_slots_ptr(ptr), meta, num_slots, i)
        } else {
            TAG_NONE
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_obj_set(ptr: i64, idx: i64, val: i64) {
    // Split-store payload write preceding `talqor_obj_set_tag` + mu_5: never flush GC mid-split.
    let _defer = GcStoreDeferGuard::enter(false);
    if ptr == 0 {
        raise_runtime_error("null object dereference");
        return;
    }
    if idx < 0 {
        return;
    }
    let old_slot = unsafe {
        let was_compressed = is_node_in_compressed_scc(TAG_OBJECT, ptr);
        let (_, meta) = obj_meta(ptr);
        let num_slots = meta.num_slots.max(0) as usize;
        let i = idx as usize;
        if i < num_slots {
            let vals = obj_slots_mut_ptr(ptr);
            let old_val = *vals.add(i);
            let old_tag = obj_slot_effective_tag(vals as *const i64, meta, num_slots, i);
            *vals.add(i) = 0;
            Some((i, was_compressed, old_tag, old_val))
        } else {
            None
        }
    };
    if let Some((i, was_compressed, old_tag, old_val)) = old_slot {
        if old_val != 0 && is_arc_tag(old_tag) {
            unsafe {
                sscc_release_old_from_container(was_compressed, old_tag, old_val);
            }
        }
        unsafe {
            *obj_slots_mut_ptr(ptr).add(i) = val;
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_obj_set_f64(ptr: i64, idx: i64, val: f64) {
    let _defer = GcStoreDeferGuard::enter(true);
    if ptr == 0 {
        raise_runtime_error("null object dereference");
        return;
    }
    if idx < 0 {
        return;
    }
    let old_slot = unsafe {
        let was_compressed = is_node_in_compressed_scc(TAG_OBJECT, ptr);
        let (_, meta) = obj_meta(ptr);
        let num_slots = meta.num_slots.max(0) as usize;
        let i = idx as usize;
        if i < num_slots {
            let vals = obj_slots_mut_ptr(ptr);
            let old_val = *vals.add(i);
            let old_tag = obj_slot_effective_tag(vals as *const i64, meta, num_slots, i);
            *vals.add(i) = val.to_bits() as i64;
            if (meta.flags & META_HAS_DYNAMIC_TAGS) != 0 {
                *obj_dynamic_tags_mut_ptr(ptr, num_slots).add(i) = TAG_FLOAT;
            } else {
                let st = *meta_static_tags_ptr(meta as *const TalqorTypeMeta).add(i);
                if st == SLOT_TAG_DYNAMIC_PAYLOAD && i + 1 < num_slots {
                    *vals.add(i + 1) = TAG_FLOAT;
                }
            }
            Some((was_compressed, old_tag, old_val))
        } else {
            None
        }
    };
    if let Some((was_compressed, old_tag, old_val)) = old_slot {
        if old_val != 0 && is_arc_tag(old_tag) {
            unsafe {
                sscc_release_old_from_container(was_compressed, old_tag, old_val);
            }
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_obj_set_tag(ptr: i64, idx: i64, tag: i64) {
    if ptr == 0 {
        raise_runtime_error("null object dereference");
        return;
    }
    if idx < 0 {
        return;
    }
    unsafe {
        let (_, meta) = obj_meta(ptr);
        let num_slots = meta.num_slots.max(0) as usize;
        let i = idx as usize;
        if i < num_slots {
            let vals = obj_slots_mut_ptr(ptr);
            let cur = *vals.add(i);
            if cur != 0 && is_arc_tag(tag) {
                talqor_arc_retain(tag, cur);
            }
            if (meta.flags & META_HAS_DYNAMIC_TAGS) != 0 {
                *obj_dynamic_tags_mut_ptr(ptr, num_slots).add(i) = tag;
            } else {
                let st = *meta_static_tags_ptr(meta as *const TalqorTypeMeta).add(i);
                if st == SLOT_TAG_DYNAMIC_PAYLOAD && i + 1 < num_slots {
                    *vals.add(i + 1) = tag;
                }
            }
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_obj_clone(ptr: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    let _defer = GcDeferGuard::enter();
    unsafe {
        // R3/T2: Extract scalar metadata and drop `&TalqorObjectHeader` before retaining slots
        // (self-referential object slots call `talqor_arc_retain(TAG_OBJECT, ptr)`) or allocating.
        let (type_id, clean_meta_ptr, num_slots, meta_flags) = {
            let (header, meta) = obj_meta(ptr);
            (
                i64::from(header.type_id),
                header_meta_ptr(header.vtable_ptr) as i64,
                meta.num_slots.max(0) as usize,
                meta.flags,
            )
        };
        let meta = &*(clean_meta_ptr as *const TalqorTypeMeta);
        let src_vals = obj_slots_ptr(ptr);
        for i in 0..num_slots {
            let val = *src_vals.add(i);
            if val != 0 {
                let tag = obj_slot_effective_tag(src_vals, meta, num_slots, i);
                if is_arc_tag(tag) {
                    talqor_arc_retain(tag, val);
                }
            }
        }
        if (meta_flags & META_HAS_DYNAMIC_TAGS) != 0 {
            let is_structure = (meta_flags & META_IS_STRUCTURE) != 0;
            let clone = alloc_dynamic_tagged_object(type_id, num_slots as i64, is_structure);
            if num_slots > 0 {
                std::ptr::copy_nonoverlapping(
                    obj_slots_ptr(ptr),
                    obj_slots_mut_ptr(clone),
                    num_slots * 2,
                );
            }
            clone
        } else {
            let clone = talqor_obj_alloc_meta(clean_meta_ptr);
            if num_slots > 0 {
                std::ptr::copy_nonoverlapping(
                    obj_slots_ptr(ptr),
                    obj_slots_mut_ptr(clone),
                    num_slots,
                );
            }
            clone
        }
    }
}

// ---------------------------------------------------------------------------
// Fixed-offset object / stack-struct runtime intrinsic fallbacks
// ---------------------------------------------------------------------------

#[no_mangle]
pub extern "C" fn talqor_intrinsic_obj_alloc_fixed(type_id: i64, num_slots: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    talqor_obj_new(type_id, num_slots)
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_struct_stack_alloc(
    _slot_id: i64,
    type_id: i64,
    byte_size: i64,
) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    let num_slots = ((byte_size.max(8) + 7) / 8).max(1);
    let box_ptr = talqor_struct_new(type_id, num_slots);
    box_ptr + (TALQOR_OBJ_HEADER_BYTES as i64)
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_mem_load_i64(
    base_ptr: i64,
    byte_offset: i64,
    check_null: i64,
) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    if base_ptr == 0 && check_null != 0 {
        talqor_null_obj_error();
        return 0;
    }
    if base_ptr == 0 {
        return 0;
    }
    unsafe {
        let addr = (base_ptr as *const u8).offset(byte_offset as isize) as *const i64;
        addr.read_unaligned()
    }
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_mem_load_f64(
    base_ptr: i64,
    byte_offset: i64,
    check_null: i64,
) -> f64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    if base_ptr == 0 && check_null != 0 {
        talqor_null_obj_error();
        return 0.0;
    }
    if base_ptr == 0 {
        return 0.0;
    }
    unsafe {
        let addr = (base_ptr as *const u8).offset(byte_offset as isize) as *const f64;
        addr.read_unaligned()
    }
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_mem_store_i64(
    base_ptr: i64,
    byte_offset: i64,
    val: i64,
    check_null: i64,
) {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    if base_ptr == 0 {
        if check_null != 0 {
            talqor_null_obj_error();
        }
        return;
    }
    unsafe {
        let addr = (base_ptr as *mut u8).offset(byte_offset as isize) as *mut i64;
        addr.write_unaligned(val);
    }
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_mem_store_f64(
    base_ptr: i64,
    byte_offset: i64,
    val: f64,
    check_null: i64,
) {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    if base_ptr == 0 {
        if check_null != 0 {
            talqor_null_obj_error();
        }
        return;
    }
    unsafe {
        let addr = (base_ptr as *mut u8).offset(byte_offset as isize) as *mut f64;
        addr.write_unaligned(val);
    }
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_obj_load_ptr(
    base_ptr: i64,
    byte_offset: i64,
    tag: i64,
    check_null: i64,
) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    if base_ptr == 0 {
        if check_null != 0 {
            talqor_null_obj_error();
        }
        return 0;
    }
    unsafe {
        let addr = (base_ptr as *const u8).offset(byte_offset as isize) as *const i64;
        let val = addr.read_unaligned();
        if val != 0 && is_arc_tag(tag) {
            talqor_arc_retain(tag, val);
        }
        val
    }
}

/// Store-flag bitmask for `talqor_intrinsic_obj_store_ptr` and
/// `talqor_intrinsic_typed_list_store_ptr` (100% back-compatible with `retain_new = 0 | 1`).
pub const ARC_STORE_FLAG_RETAIN_NEW: i64 = 1 << 0;
pub const ARC_STORE_FLAG_SKIP_RELEASE_OLD: i64 = 1 << 1;
/// Set when `base_ptr` is a headerless `StructSlot` or interior `PtrOffset` rather than a
/// `TalqorObjectHeader` base (prevents OOB `+16` compressed-SCC header reads, `#126` R1).
pub const ARC_STORE_FLAG_NON_HEAP_BASE: i64 = 1 << 2;

#[no_mangle]
pub extern "C" fn talqor_intrinsic_obj_store_ptr(
    base_ptr: i64,
    byte_offset: i64,
    tag: i64,
    new_ptr: i64,
    store_flags: i64,
    check_null: i64,
) {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    let should_retain_new = (store_flags & ARC_STORE_FLAG_RETAIN_NEW) != 0;
    let should_release_old = (store_flags & ARC_STORE_FLAG_SKIP_RELEASE_OLD) == 0;
    let is_non_heap_base = (store_flags & ARC_STORE_FLAG_NON_HEAP_BASE) != 0
        || byte_offset < (TALQOR_OBJ_HEADER_BYTES as i64);
    let flush_on_exit = runtime_cycle_collector_mode() != CYCLE_COLLECTOR_SSCC
        || base_ptr == 0
        || new_ptr == 0
        || is_non_heap_base
        || !is_cycle_capable_elem_tag(tag);
    let _defer = GcStoreDeferGuard::enter(flush_on_exit);
    if base_ptr == 0 {
        if !should_retain_new && new_ptr != 0 && is_arc_tag(tag) {
            talqor_arc_release(tag, new_ptr);
        }
        if check_null != 0 {
            talqor_null_obj_error();
        }
        return;
    }
    if should_retain_new && new_ptr != 0 && is_arc_tag(tag) {
        talqor_arc_retain(tag, new_ptr);
    }
    unsafe {
        let was_compressed =
            !is_non_heap_base && is_node_in_compressed_scc(TAG_OBJECT, base_ptr);
        let addr = (base_ptr as *mut u8).offset(byte_offset as isize) as *mut i64;
        let need_old = should_release_old || (was_compressed && is_cycle_capable_elem_tag(tag));
        let old = if need_old { addr.read_unaligned() } else { 0 };
        addr.write_unaligned(new_ptr);
        if old != 0 && is_arc_tag(tag) {
            if should_release_old {
                sscc_release_old_from_container(was_compressed, tag, old);
            } else if was_compressed && is_cycle_capable_elem_tag(tag) {
                talqor_sscc_record_witness_deferred(tag, old);
            }
        }
    }
}

/// Fused 2-slot `DynamicAny` fixed-field store (`[byte_offset] = payload`, `[byte_offset + 8] = tag`)
/// with overwrite-before-release ARC semantics and `--sscc-compress-scc` old-value guarding (`#120`).
#[no_mangle]
pub extern "C" fn talqor_intrinsic_obj_store_any(
    base_ptr: i64,
    byte_offset: i64,
    new_val: i64,
    new_tag: i64,
    store_flags: i64,
    check_null: i64,
) {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    let should_retain_new = (store_flags & ARC_STORE_FLAG_RETAIN_NEW) != 0;
    let should_release_old = (store_flags & ARC_STORE_FLAG_SKIP_RELEASE_OLD) == 0;
    let is_non_heap_base = (store_flags & ARC_STORE_FLAG_NON_HEAP_BASE) != 0
        || byte_offset < (TALQOR_OBJ_HEADER_BYTES as i64);
    let flush_on_exit = runtime_cycle_collector_mode() != CYCLE_COLLECTOR_SSCC
        || base_ptr == 0
        || new_val == 0
        || is_non_heap_base
        || !is_cycle_capable_elem_tag(new_tag);
    let _defer = GcStoreDeferGuard::enter(flush_on_exit);
    if base_ptr == 0 {
        if !should_retain_new && new_val != 0 && is_arc_tag(new_tag) {
            talqor_arc_release(new_tag, new_val);
        }
        if check_null != 0 {
            talqor_null_obj_error();
        }
        return;
    }
    if should_retain_new && new_val != 0 && is_arc_tag(new_tag) {
        talqor_arc_retain(new_tag, new_val);
    }
    unsafe {
        let was_compressed =
            !is_non_heap_base && is_node_in_compressed_scc(TAG_OBJECT, base_ptr);
        let val_addr = (base_ptr as *mut u8).offset(byte_offset as isize) as *mut i64;
        let tag_addr = val_addr.add(1);
        let (old_val, old_tag) = if should_release_old || was_compressed {
            (val_addr.read_unaligned(), tag_addr.read_unaligned())
        } else {
            (0, TAG_NONE)
        };
        val_addr.write_unaligned(new_val);
        tag_addr.write_unaligned(new_tag);
        if old_val != 0 && is_arc_tag(old_tag) {
            if should_release_old {
                sscc_release_old_from_container(was_compressed, old_tag, old_val);
            } else if was_compressed && is_cycle_capable_elem_tag(old_tag) {
                talqor_sscc_record_witness_deferred(old_tag, old_val);
            }
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_struct_box(_src_stack_ptr: i64, _type_id: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    raise_runtime_error("unlowered struct_box/unbox intrinsic fallback");
    0
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_struct_unbox(
    _dst_stack_ptr: i64,
    _box_ptr: i64,
    _type_id: i64,
) {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    raise_runtime_error("unlowered struct_box/unbox intrinsic fallback");
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_ptr_offset(base_ptr: i64, byte_offset: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    base_ptr.wrapping_add(byte_offset)
}

// ---------------------------------------------------------------------------
// List — unified tagless homogeneous `list[T]` & dynamic `list` (ADR 0013 §3)
// ---------------------------------------------------------------------------

pub const LIST_ELEM_DYNAMIC: i64 = -1;
pub const LIST_SPEC_ALLOW_NULL: i64 = 1 << 8;

#[inline]
pub const fn pack_typed_list_elem_spec(
    elem_tag: i64,
    allow_null: bool,
    expected_type_id: i64,
) -> i64 {
    if elem_tag < 0 {
        LIST_ELEM_DYNAMIC
    } else {
        let null_bit = if allow_null { LIST_SPEC_ALLOW_NULL } else { 0 };
        let tid = if expected_type_id > 0 {
            expected_type_id << 16
        } else {
            0
        };
        (elem_tag & 0xFF) | null_bit | tid
    }
}

thread_local! {
    static LIVE_LIST_PTRS: RefCell<FastPtrSet> = RefCell::new(FastPtrSet::default());
}

#[inline]
fn register_live_list(ptr: i64) -> i64 {
    if ptr != 0 {
        LIVE_LIST_PTRS.with(|s| {
            s.borrow_mut().insert(ptr as usize);
        });
    }
    ptr
}

#[inline]
fn unregister_live_list(ptr: i64) {
    if ptr != 0 {
        let _ = LIVE_LIST_PTRS.try_with(|s| {
            s.borrow_mut().remove(&(ptr as usize));
        });
    }
}

#[inline]
pub fn is_live_list_ptr(ptr: i64) -> bool {
    ptr != 0 && LIVE_LIST_PTRS.with(|s| s.borrow().contains(&(ptr as usize)))
}

pub const TALQOR_LIST_REF_COUNT_OFFSET: usize = 0;
pub const TALQOR_LIST_LEN_OFFSET: usize = 8;
pub const TALQOR_LIST_DATA_PTR_OFFSET: usize = 16;
pub const TALQOR_LIST_CAP_OFFSET: usize = 24;
pub const TALQOR_LIST_ELEM_TAG_OFFSET: usize = 32;
pub const TALQOR_LIST_FLAGS_OFFSET: usize = 40;

pub const LIST_FLAG_STATIC_TYPED: u64 = 1 << 0;
pub const LIST_FLAG_GC_BUFFERED: u64 = 1 << 1;
pub const LIST_FLAG_INLINE_BUF: u64 = 1 << 2;
pub const LIST_FLAG_HAS_TAGS: u64 = 1 << 3;
pub const LIST_FLAG_HDR_SLAB: u64 = 1 << 4;
pub const LIST_FLAG_BUF_SLAB: u64 = 1 << 5;
pub const LIST_FLAG_ACYCLIC: u64 = 1 << 6;
pub const LIST_FLAG_CYCLE_TRACKED: u64 = 1 << 7;
pub const LIST_FLAG_FAST_DEC_MASK: u64 = LIST_FLAG_GC_BUFFERED | LIST_FLAG_ACYCLIC;

const INLINE_LIST_MAX_CAP: usize = 64;

#[repr(C)]
pub struct TalqorList {
    pub ref_count: i64,          // +0  (ABI frozen)
    pub len: i64,                // +8  (ABI frozen)
    pub data_ptr: *mut i64,      // +16 (ABI frozen)
    pub cap: i64,                // +24 (ABI frozen)
    pub elem_tag: i64,           // +32 (ABI frozen)
    pub flags: u64,              // +40 (LIST_FLAG_*, including FAST_DEC_MASK)
    pub header_alloc_bytes: u32, // +48 (exact byte size of header+inline allocation)
    pub gc_buf_slot: u32,        // +52 (intrusive GcNodeBuffer slot; total 56 B, 8-byte aligned)
}

pub const TALQOR_LIST_HEADER_BYTES: usize = size_of::<TalqorList>();
const _: () = assert!(TALQOR_LIST_HEADER_BYTES == 56);

#[inline(always)]
pub const fn is_cycle_capable_elem_tag(tag: i64) -> bool {
    matches!(
        tag,
        LIST_ELEM_DYNAMIC
            | TAG_OBJECT
            | TAG_LIST
            | TAG_TUPLE
            | TAG_DICT
            | TAG_CLOSURE
            | TAG_ITERATOR
            | TAG_TASK
    )
}

impl TalqorList {
    #[inline(always)]
    pub fn is_static_typed(&self) -> bool {
        (self.flags & LIST_FLAG_STATIC_TYPED) != 0
    }

    #[inline(always)]
    pub fn is_gc_buffered(&self) -> bool {
        (self.flags & LIST_FLAG_GC_BUFFERED) != 0
    }

    #[inline(always)]
    pub fn set_gc_buffered(&mut self, buffered: bool) {
        if buffered {
            self.flags |= LIST_FLAG_GC_BUFFERED;
        } else {
            self.flags &= !LIST_FLAG_GC_BUFFERED;
        }
    }

    #[inline(always)]
    pub fn has_tags(&self) -> bool {
        (self.flags & LIST_FLAG_HAS_TAGS) != 0
    }

    #[inline(always)]
    pub fn is_inline_buf(&self) -> bool {
        (self.flags & LIST_FLAG_INLINE_BUF) != 0
    }
}

#[inline(always)]
fn align_up_8(n: usize) -> usize {
    n.checked_add(7).expect("list buffer alignment overflow") & !7
}

#[inline(always)]
fn list_buf_bytes(cap: usize, has_tags: bool) -> usize {
    let data_bytes = cap
        .checked_mul(size_of::<i64>())
        .expect("list data size overflow");
    if has_tags {
        data_bytes
            .checked_add(align_up_8(cap))
            .expect("list tag plane size overflow")
    } else {
        data_bytes
    }
}

#[inline(always)]
fn list_buf_layout(cap: usize, has_tags: bool) -> Layout {
    let bytes = list_buf_bytes(cap, has_tags);
    Layout::from_size_align(bytes, align_of::<i64>()).expect("valid list buffer layout")
}

#[inline(always)]
unsafe fn list_tags_ptr(list: &TalqorList) -> *const i8 {
    (list.data_ptr as *const u8).add((list.cap.max(0) as usize) * size_of::<i64>()) as *const i8
}

#[inline(always)]
unsafe fn list_tags_mut_ptr(list: &mut TalqorList) -> *mut i8 {
    (list.data_ptr as *mut u8).add((list.cap.max(0) as usize) * size_of::<i64>()) as *mut i8
}

#[inline(always)]
unsafe fn list_write_tag(list: &mut TalqorList, idx: usize, tag: i64) {
    debug_assert!(
        i8::try_from(tag).is_ok(),
        "list tag out of i8 range: {}",
        tag
    );
    *list_tags_mut_ptr(list).add(idx) = tag as i8;
}

fn alloc_talqor_list(
    cap: usize,
    elem_tag: i64,
    is_static_typed: bool,
    with_tags: bool,
    zero_payload: bool,
) -> *mut TalqorList {
    debug_assert_eq!(with_tags, elem_tag == LIST_ELEM_DYNAMIC);
    let use_inline = cap > 0 && cap <= INLINE_LIST_MAX_CAP && runtime_compact_list_enabled();
    let payload_bytes = if cap > 0 {
        list_buf_bytes(cap, with_tags)
    } else {
        0
    };
    let header_bytes = if use_inline {
        TALQOR_LIST_HEADER_BYTES
            .checked_add(payload_bytes)
            .expect("inline list size overflow")
    } else {
        TALQOR_LIST_HEADER_BYTES
    };
    let header_alloc_bytes =
        u32::try_from(header_bytes).expect("list header_alloc_bytes overflow");
    let header_layout = Layout::from_size_align(header_bytes, align_of::<TalqorList>())
        .expect("valid list header layout");

    let (hdr_raw, hdr_slab) = unsafe { list_block_alloc(header_layout, use_inline && zero_payload) };
    let (data_ptr, buf_slab) = if cap == 0 {
        (NonNull::<i64>::dangling().as_ptr(), false)
    } else if use_inline {
        (
            unsafe { hdr_raw.add(TALQOR_LIST_HEADER_BYTES) as *mut i64 },
            false,
        )
    } else {
        let buf_layout = list_buf_layout(cap, with_tags);
        let (buf_raw, from_slab) = unsafe { list_block_alloc(buf_layout, zero_payload) };
        (buf_raw as *mut i64, from_slab)
    };

    let mut flags: u64 = 0;
    if is_static_typed {
        flags |= LIST_FLAG_STATIC_TYPED;
    }
    if use_inline {
        flags |= LIST_FLAG_INLINE_BUF;
    }
    if with_tags {
        flags |= LIST_FLAG_HAS_TAGS;
    }
    if hdr_slab {
        flags |= LIST_FLAG_HDR_SLAB;
    }
    if buf_slab {
        flags |= LIST_FLAG_BUF_SLAB;
    }
    // In 3A, CYCLE_COLLECTOR_SSCC delegates safely to br-fixed; never mark dynamic
    // lists acyclic because their elem_tag may later upgrade to a cycle-capable pointer tag.
    let is_acyclic = is_static_typed && !is_cycle_capable_elem_tag(elem_tag);
    if is_acyclic {
        flags |= LIST_FLAG_ACYCLIC;
    } else {
        flags |= LIST_FLAG_CYCLE_TRACKED;
    }

    let alloc_bytes = if use_inline {
        header_bytes
    } else {
        header_bytes + payload_bytes
    };
    note_allocation(alloc_bytes);

    let ptr = hdr_raw as *mut TalqorList;
    unsafe {
        ptr.write(TalqorList {
            ref_count: 1,
            len: 0,
            data_ptr,
            cap: cap as i64,
            elem_tag,
            flags,
            header_alloc_bytes,
            gc_buf_slot: 0,
        });
    }
    register_live_list(ptr as i64);
    if !is_acyclic {
        note_cycle_capable_alloc(TAG_LIST, ptr as usize, alloc_bytes);
    } else {
        maybe_flush_backstop_gc();
    }
    ptr
}

pub(crate) fn alloc_talqor_list_from_i64_slice(
    elem_tag: i64,
    values: &[i64],
    is_static_typed: bool,
) -> i64 {
    let _defer = GcDeferGuard::enter();
    let n = values.len();
    let ptr = alloc_talqor_list(n, elem_tag, is_static_typed, false, false);
    unsafe {
        if n > 0 {
            std::ptr::copy_nonoverlapping(values.as_ptr(), (*ptr).data_ptr, n);
            (*ptr).len = n as i64;
        }
    }
    ptr as i64
}

unsafe fn free_talqor_list_shell(ptr: *mut TalqorList) -> usize {
    let flags = (*ptr).flags;
    let cap = (*ptr).cap.max(0) as usize;
    let data_ptr = (*ptr).data_ptr;
    let header_bytes = (*ptr).header_alloc_bytes as usize;
    let mut freed_bytes = header_bytes;

    if (flags & LIST_FLAG_CYCLE_TRACKED) != 0 {
        dec_live_cycle_capable();
    }
    if (flags & LIST_FLAG_INLINE_BUF) == 0 && cap > 0 {
        let has_tags = (flags & LIST_FLAG_HAS_TAGS) != 0;
        let buf_layout = list_buf_layout(cap, has_tags);
        freed_bytes = freed_bytes.saturating_add(buf_layout.size());
        list_block_free(
            data_ptr as *mut u8,
            buf_layout,
            (flags & LIST_FLAG_BUF_SLAB) != 0,
        );
    }
    let hdr_layout = Layout::from_size_align(header_bytes, align_of::<TalqorList>())
        .expect("valid list header layout");
    list_block_free(ptr as *mut u8, hdr_layout, (flags & LIST_FLAG_HDR_SLAB) != 0);
    freed_bytes
}

#[inline]
fn homogeneous_value_tag(elem_tag: i64, val: i64) -> i64 {
    if val == 0 && is_arc_tag(elem_tag) {
        TAG_NONE
    } else {
        elem_tag
    }
}

#[inline]
pub(crate) fn talqor_list_data_slice(list: &TalqorList) -> &[i64] {
    let len = (list.len.max(0) as usize).min(list.cap.max(0) as usize);
    if len == 0 {
        &[]
    } else {
        unsafe { std::slice::from_raw_parts(list.data_ptr, len) }
    }
}

#[inline]
pub(crate) fn talqor_list_tag_at(list: &TalqorList, idx: usize, val: i64) -> i64 {
    if !list.has_tags() {
        homogeneous_value_tag(list.elem_tag, val)
    } else {
        let len = (list.len.max(0) as usize).min(list.cap.max(0) as usize);
        if idx < len {
            unsafe { *list_tags_ptr(list).add(idx) as i64 }
        } else {
            TAG_NONE
        }
    }
}

unsafe fn talqor_list_reallocate_buffer(
    list: &mut TalqorList,
    new_cap: usize,
    new_has_tags: bool,
    materialize_prev_tag: Option<i64>,
) {
    let old_cap = list.cap.max(0) as usize;
    let len = (list.len.max(0) as usize).min(old_cap);
    let old_has_tags = list.has_tags();
    let old_inline = list.is_inline_buf();
    let old_buf_slab = (list.flags & LIST_FLAG_BUF_SLAB) != 0;
    let old_data_ptr = list.data_ptr;

    debug_assert!(new_cap >= len && new_cap > 0);
    let new_layout = list_buf_layout(new_cap, new_has_tags);
    note_sscc_total_alloc_bytes(new_layout.size());
    let (new_raw, new_buf_slab) = list_block_alloc(new_layout, false);
    let new_data_ptr = new_raw as *mut i64;

    if len > 0 {
        std::ptr::copy_nonoverlapping(old_data_ptr, new_data_ptr, len);
    }

    if new_has_tags {
        let new_tags_ptr = new_raw.add(new_cap * size_of::<i64>()) as *mut i8;
        if old_has_tags {
            if len > 0 {
                let old_tags_ptr =
                    (old_data_ptr as *const u8).add(old_cap * size_of::<i64>()) as *const i8;
                std::ptr::copy_nonoverlapping(old_tags_ptr, new_tags_ptr, len);
            }
        } else if let Some(prev_tag) = materialize_prev_tag {
            if is_arc_tag(prev_tag) {
                for i in 0..len {
                    let d = *new_data_ptr.add(i);
                    let t = homogeneous_value_tag(prev_tag, d);
                    debug_assert!(i8::try_from(t).is_ok());
                    *new_tags_ptr.add(i) = t as i8;
                }
            } else {
                debug_assert!(i8::try_from(prev_tag).is_ok());
                for i in 0..len {
                    *new_tags_ptr.add(i) = prev_tag as i8;
                }
            }
        }
    }

    if !old_inline && old_cap > 0 {
        let old_layout = list_buf_layout(old_cap, old_has_tags);
        list_block_free(old_data_ptr as *mut u8, old_layout, old_buf_slab);
    }

    list.data_ptr = new_data_ptr;
    list.cap = new_cap as i64;
    list.len = len as i64;
    list.flags &= !(LIST_FLAG_INLINE_BUF | LIST_FLAG_BUF_SLAB | LIST_FLAG_HAS_TAGS);
    if new_buf_slab {
        list.flags |= LIST_FLAG_BUF_SLAB;
    }
    if new_has_tags {
        list.flags |= LIST_FLAG_HAS_TAGS;
    }
}

#[inline]
fn talqor_list_ensure_capacity(list: &mut TalqorList, min_cap: usize) {
    let cur_cap = list.cap.max(0) as usize;
    if min_cap <= cur_cap {
        return;
    }
    let doubled = if cur_cap == 0 {
        4
    } else {
        cur_cap.checked_mul(2).expect("list capacity overflow")
    };
    let new_cap = doubled.max(min_cap);
    let has_tags = list.has_tags();
    unsafe {
        talqor_list_reallocate_buffer(list, new_cap, has_tags, None);
    }
    counter_inc(&LIST_CAPACITY_GROWS);
}

#[inline]
fn talqor_list_sync_cycle_tracking_after_widen(list: &mut TalqorList) {
    let now_cyc = list.has_tags() || is_cycle_capable_elem_tag(list.elem_tag);
    if (list.flags & LIST_FLAG_ACYCLIC) != 0 && now_cyc {
        list.flags &= !LIST_FLAG_ACYCLIC;
        if (list.flags & LIST_FLAG_CYCLE_TRACKED) == 0 {
            list.flags |= LIST_FLAG_CYCLE_TRACKED;
            // R3: Never trigger GC while holding `&mut TalqorList`.
            inc_live_cycle_capable_no_gc();
            oracle_note_node_alloc(TAG_LIST, list as *mut TalqorList as usize);
        }
    }
    if now_cyc {
        let lp = list as *mut TalqorList as usize;
        live_cyc_note_node_alloc(TAG_LIST, lp);
        if is_sscc_alloc_reg_mode(runtime_cycle_collector_mode()) {
            let live = LIVE_CYCLE_CAPABLE_OBJECTS.try_with(Cell::get).unwrap_or(0);
            unsafe {
                alloc_reg_register_node_no_gc(TAG_LIST, lp, live);
            }
        }
    }
}

#[inline]
fn talqor_list_prepare_tag_write(list: &mut TalqorList, tag: i64, val: i64, min_cap: usize) {
    let prev_tag = list.elem_tag;
    if prev_tag == LIST_ELEM_DYNAMIC
        || tag == prev_tag
        || (tag == TAG_NONE && val == 0 && is_arc_tag(prev_tag))
    {
        return;
    }
    if prev_tag == TAG_NONE && is_arc_tag(tag) {
        list.elem_tag = tag;
        talqor_list_sync_cycle_tracking_after_widen(list);
        return;
    }
    counter_inc(&TYPED_CONTAINER_MATERIALIZATIONS);
    let cur_cap = list.cap.max(0) as usize;
    let grew = min_cap > cur_cap;
    let new_cap = if grew {
        let doubled = if cur_cap == 0 {
            4
        } else {
            cur_cap.checked_mul(2).expect("list capacity overflow")
        };
        doubled.max(min_cap)
    } else {
        cur_cap.max(min_cap).max(4)
    };
    unsafe {
        talqor_list_reallocate_buffer(list, new_cap, true, Some(prev_tag));
    }
    list.elem_tag = LIST_ELEM_DYNAMIC;
    talqor_list_sync_cycle_tracking_after_widen(list);
    if grew {
        counter_inc(&LIST_CAPACITY_GROWS);
    }
}

#[inline]
fn normalize_list_index(len: usize, idx: i64) -> Option<usize> {
    let len_i64 = len as i64;
    let norm = if idx < 0 {
        len_i64.saturating_add(idx)
    } else {
        idx
    };
    if (norm as u64) < (len as u64) {
        Some(norm as usize)
    } else {
        None
    }
}

#[no_mangle]
pub extern "C" fn talqor_list_new() -> i64 {
    alloc_talqor_list(0, LIST_ELEM_DYNAMIC, false, true, false) as i64
}

#[no_mangle]
pub extern "C" fn talqor_list_with_capacity(capacity: i64) -> i64 {
    let cap = capacity.max(0) as usize;
    alloc_talqor_list(cap, LIST_ELEM_DYNAMIC, false, true, false) as i64
}

#[no_mangle]
pub extern "C" fn talqor_list_push(ptr: i64, tag: i64, data: i64) {
    if ptr == 0 {
        return;
    }
    if !is_live_list_ptr(ptr) {
        raise_runtime_error("append expects a list");
        return;
    }
    {
        let list = unsafe { &mut *(ptr as *mut TalqorList) };
        if list.is_static_typed() {
            raise_runtime_error("cannot dynamically mutate a statically typed list");
            return;
        }
        let val = if tag == TAG_BOOL {
            i64::from(data != 0)
        } else {
            data
        };
        if val != 0 && is_arc_tag(tag) {
            talqor_arc_retain(tag, val);
        }
        let len = (list.len.max(0) as usize).min(list.cap.max(0) as usize);
        let next_len = len.checked_add(1).expect("list len overflow");
        talqor_list_prepare_tag_write(list, tag, val, next_len);
        talqor_list_ensure_capacity(list, next_len);
        unsafe {
            *list.data_ptr.add(len) = val;
            if list.has_tags() {
                list_write_tag(list, len, tag);
            }
        }
        list.len = next_len as i64;
    }
    if !is_sscc_family_mode(runtime_cycle_collector_mode()) || !is_cycle_capable_elem_tag(tag) {
        maybe_flush_backstop_gc();
    }
}

#[no_mangle]
pub extern "C" fn talqor_list_push_f64(ptr: i64, val: f64) {
    talqor_list_push(ptr, TAG_FLOAT, val.to_bits() as i64);
}

#[no_mangle]
pub extern "C" fn talqor_list_len(ptr: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    let list = unsafe { &*(ptr as *const TalqorList) };
    list.len
}

#[no_mangle]
pub extern "C" fn talqor_list_get_tag(ptr: i64, idx: i64) -> i64 {
    counter_inc(&BOUNDS_CHECKS);
    if ptr == 0 {
        return TAG_NONE;
    }
    let list = unsafe { &*(ptr as *const TalqorList) };
    let slice = talqor_list_data_slice(list);
    if let Some(i) = normalize_list_index(slice.len(), idx) {
        talqor_list_tag_at(list, i, slice[i])
    } else {
        TAG_NONE
    }
}

#[no_mangle]
pub extern "C" fn talqor_list_get_data(ptr: i64, idx: i64) -> i64 {
    counter_inc(&BOUNDS_CHECKS);
    if ptr == 0 {
        return 0;
    }
    let list = unsafe { &*(ptr as *const TalqorList) };
    let slice = talqor_list_data_slice(list);
    if let Some(i) = normalize_list_index(slice.len(), idx) {
        let value = slice[i];
        let tag = talqor_list_tag_at(list, i, value);
        if value != 0 && is_arc_tag(tag) {
            talqor_arc_retain(tag, value);
        }
        value
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn talqor_list_get_data_f64(ptr: i64, idx: i64) -> f64 {
    counter_inc(&BOUNDS_CHECKS);
    if ptr == 0 {
        return 0.0;
    }
    let list = unsafe { &*(ptr as *const TalqorList) };
    let slice = talqor_list_data_slice(list);
    if let Some(i) = normalize_list_index(slice.len(), idx) {
        f64::from_bits(slice[i] as u64)
    } else {
        0.0
    }
}

#[no_mangle]
pub extern "C" fn talqor_list_set(ptr: i64, idx: i64, tag: i64, data: i64) {
    counter_inc(&BOUNDS_CHECKS);
    if ptr == 0 {
        return;
    }
    let flush_on_exit = runtime_cycle_collector_mode() != CYCLE_COLLECTOR_SSCC
        || data == 0
        || !is_cycle_capable_elem_tag(tag);
    let _defer = GcStoreDeferGuard::enter(flush_on_exit);
    if !is_live_list_ptr(ptr) {
        raise_runtime_error("index assignment expects a list");
        return;
    }
    // T2: Validate index and retain before taking `&mut TalqorList` (avoids aliasing on `x[i] = x`).
    let i = {
        let list = unsafe { &*(ptr as *const TalqorList) };
        if list.is_static_typed() {
            raise_runtime_error("cannot dynamically mutate a statically typed list");
            return;
        }
        let len = (list.len.max(0) as usize).min(list.cap.max(0) as usize);
        let Some(i) = normalize_list_index(len, idx) else {
            return;
        };
        i
    };
    let val = if tag == TAG_BOOL {
        i64::from(data != 0)
    } else {
        data
    };
    if val != 0 && is_arc_tag(tag) {
        talqor_arc_retain(tag, val);
    }
    let old_slot = {
        let list = unsafe { &mut *(ptr as *mut TalqorList) };
        let was_compressed = (list.flags & LIST_FLAG_IN_COMPRESSED_SCC) != 0;
        let old_val = unsafe { *list.data_ptr.add(i) };
        let old_tag = talqor_list_tag_at(list, i, old_val);
        let cur_cap = list.cap.max(0) as usize;
        talqor_list_prepare_tag_write(list, tag, val, cur_cap);
        unsafe {
            if list.has_tags() {
                list_write_tag(list, i, tag);
            }
            *list.data_ptr.add(i) = val;
        }
        (was_compressed, old_tag, old_val)
    };
    let (was_compressed, old_tag, old_val) = old_slot;
    if old_val != 0 && is_arc_tag(old_tag) {
        unsafe {
            sscc_release_old_from_container(was_compressed, old_tag, old_val);
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_list_set_f64(ptr: i64, idx: i64, val: f64) {
    talqor_list_set(ptr, idx, TAG_FLOAT, val.to_bits() as i64);
}

#[no_mangle]
pub extern "C" fn talqor_list_slice(ptr: i64, start: i64, end: i64) -> i64 {
    if ptr == 0 {
        return talqor_list_new();
    }
    let _defer = GcDeferGuard::enter();
    if !is_live_list_ptr(ptr) {
        raise_runtime_error("slice expects a list");
        return talqor_list_new();
    }
    // R3: Extract scalar metadata and drop `&TalqorList` before `alloc_talqor_list`,
    // which calls `inc_live_cycle_capable()` and may run `run_sscc_collect(true)`.
    let (s, count, elem_tag, is_static_typed, has_tags) = {
        let list = unsafe { &*(ptr as *const TalqorList) };
        let len = (list.len.max(0) as usize).min(list.cap.max(0) as usize) as i64;
        let s = if start < 0 {
            len.saturating_add(start).clamp(0, len) as usize
        } else {
            start.min(len) as usize
        };
        let e = if end < 0 {
            len.saturating_add(end).clamp(0, len) as usize
        } else {
            end.min(len) as usize
        }
        .max(s);
        let elem_tag = list.elem_tag;
        (
            s,
            e - s,
            elem_tag,
            list.is_static_typed(),
            elem_tag == LIST_ELEM_DYNAMIC,
        )
    };
    let result = alloc_talqor_list(count, elem_tag, is_static_typed, has_tags, false);
    unsafe {
        if count > 0 {
            let list = &*(ptr as *const TalqorList);
            let slice = talqor_list_data_slice(list);
            std::ptr::copy_nonoverlapping(slice.as_ptr().add(s), (*result).data_ptr, count);
            if has_tags {
                let dst_tags = list_tags_mut_ptr(&mut *result);
                if list.has_tags() {
                    std::ptr::copy_nonoverlapping(list_tags_ptr(list).add(s), dst_tags, count);
                } else {
                    for i in 0..count {
                        let t = talqor_list_tag_at(list, s + i, slice[s + i]);
                        debug_assert!(i8::try_from(t).is_ok());
                        *dst_tags.add(i) = t as i8;
                    }
                }
                for i in 0..count {
                    let t = *dst_tags.add(i) as i64;
                    let v = *(*result).data_ptr.add(i);
                    if v != 0 && is_arc_tag(t) {
                        talqor_arc_retain(t, v);
                    }
                }
            } else if is_arc_tag(elem_tag) {
                for i in 0..count {
                    let v = *(*result).data_ptr.add(i);
                    if v != 0 {
                        talqor_arc_retain(elem_tag, v);
                    }
                }
            }
            (*result).len = count as i64;
        }
    }
    result as i64
}

#[no_mangle]
pub extern "C" fn talqor_typed_list_with_capacity(elem_tag: i64, capacity: i64) -> i64 {
    if elem_tag < 0 {
        return talqor_list_with_capacity(capacity);
    }
    let cap = capacity.max(0) as usize;
    alloc_talqor_list(cap, elem_tag, true, false, false) as i64
}

fn alloc_list_fill_i64(elem_tag: i64, val: i64, count: i64, is_static_typed: bool) -> i64 {
    let _defer = GcDeferGuard::enter();
    if count < 0 {
        raise_runtime_error("list repeat count cannot be negative");
        return if is_static_typed {
            talqor_typed_list_with_capacity(elem_tag, 0)
        } else {
            talqor_list_new()
        };
    }
    let effective_tag = if elem_tag < 0 { TAG_NONE } else { elem_tag };
    let fill_val = if effective_tag == TAG_BOOL {
        i64::from(val != 0)
    } else if effective_tag == TAG_NONE {
        0
    } else {
        val
    };
    let n = count as usize;
    let zero_payload = fill_val == 0;
    let ptr = alloc_talqor_list(n, effective_tag, is_static_typed, false, zero_payload);
    unsafe {
        if n > 0 {
            if !zero_payload {
                std::slice::from_raw_parts_mut((*ptr).data_ptr, n).fill(fill_val);
            }
            if fill_val != 0 && is_arc_tag(effective_tag) {
                talqor_arc_retain_n(effective_tag, fill_val, count);
            }
            (*ptr).len = count;
        }
    }
    ptr as i64
}

#[no_mangle]
pub extern "C" fn talqor_typed_list_fill_i64(elem_tag: i64, val: i64, count: i64) -> i64 {
    alloc_list_fill_i64(elem_tag, val, count, elem_tag >= 0)
}

#[no_mangle]
pub extern "C" fn talqor_typed_list_fill_f64(val_f64: f64, count: i64) -> i64 {
    talqor_typed_list_fill_i64(TAG_FLOAT, val_f64.to_bits() as i64, count)
}

#[no_mangle]
pub extern "C" fn talqor_list_fill_dynamic(tag: i64, val: i64, count: i64) -> i64 {
    alloc_list_fill_i64(tag, val, count, false)
}

#[no_mangle]
pub extern "C" fn talqor_typed_list_push_i64(ptr: i64, val: i64) {
    if ptr == 0 {
        return;
    }
    {
        let list = unsafe { &mut *(ptr as *mut TalqorList) };
        let norm_val = if list.elem_tag == TAG_BOOL {
            i64::from(val != 0)
        } else {
            val
        };
        let len = (list.len.max(0) as usize).min(list.cap.max(0) as usize);
        let next_len = len.checked_add(1).expect("list len overflow");
        talqor_list_ensure_capacity(list, next_len);
        unsafe {
            *list.data_ptr.add(len) = norm_val;
            if list.has_tags() {
                list_write_tag(list, len, TAG_INT);
            }
        }
        list.len = next_len as i64;
    }
    maybe_flush_backstop_gc();
}

#[no_mangle]
pub extern "C" fn talqor_typed_list_push_f64(ptr: i64, val: f64) {
    if ptr == 0 {
        return;
    }
    {
        let list = unsafe { &mut *(ptr as *mut TalqorList) };
        let bits = val.to_bits() as i64;
        let len = (list.len.max(0) as usize).min(list.cap.max(0) as usize);
        let next_len = len.checked_add(1).expect("list len overflow");
        talqor_list_ensure_capacity(list, next_len);
        unsafe {
            *list.data_ptr.add(len) = bits;
            if list.has_tags() {
                list_write_tag(list, len, TAG_FLOAT);
            }
        }
        list.len = next_len as i64;
    }
    maybe_flush_backstop_gc();
}

#[no_mangle]
pub extern "C" fn talqor_typed_list_push_ptr(ptr: i64, tag: i64, val: i64, retain_new: i64) {
    let should_retain_new = (retain_new & ARC_STORE_FLAG_RETAIN_NEW) != 0;
    let flush_on_exit = runtime_cycle_collector_mode() != CYCLE_COLLECTOR_SSCC
        || ptr == 0
        || val == 0
        || !is_cycle_capable_elem_tag(tag);
    let _defer = GcStoreDeferGuard::enter(flush_on_exit);
    if ptr == 0 {
        if !should_retain_new && val != 0 && is_arc_tag(tag) {
            talqor_arc_release(tag, val);
        }
        return;
    }
    let list = unsafe { &mut *(ptr as *mut TalqorList) };
    if should_retain_new && val != 0 && is_arc_tag(tag) {
        talqor_arc_retain(tag, val);
    }
    let push_tag = if val == 0 && is_arc_tag(tag) {
        TAG_NONE
    } else {
        tag
    };
    let len = (list.len.max(0) as usize).min(list.cap.max(0) as usize);
    let next_len = len.checked_add(1).expect("list len overflow");
    talqor_list_prepare_tag_write(list, push_tag, val, next_len);
    talqor_list_ensure_capacity(list, next_len);
    unsafe {
        *list.data_ptr.add(len) = val;
        if list.has_tags() {
            list_write_tag(list, len, push_tag);
        }
    }
    list.len = next_len as i64;
}

#[no_mangle]
pub extern "C" fn talqor_list_clone_to_dynamic(ptr: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    let _defer = GcDeferGuard::enter();
    if !is_live_list_ptr(ptr) {
        raise_runtime_error("cannot convert non-list value to list");
        return talqor_list_new();
    }
    // R3: Do not hold `&TalqorList` across `alloc_talqor_list` or recursive clone calls.
    let len = unsafe {
        let src = &*(ptr as *const TalqorList);
        (src.len.max(0) as usize).min(src.cap.max(0) as usize)
    };
    let result = alloc_talqor_list(len, LIST_ELEM_DYNAMIC, false, true, false);
    unsafe {
        for idx in 0..len {
            let (raw, tag) = {
                let src = &*(ptr as *const TalqorList);
                let raw = *src.data_ptr.add(idx);
                (raw, talqor_list_tag_at(src, idx, raw))
            };
            let cloned_val = if tag == TAG_LIST && raw != 0 {
                talqor_list_clone_to_dynamic(raw)
            } else {
                if raw != 0 && is_arc_tag(tag) {
                    talqor_arc_retain(tag, raw);
                }
                raw
            };
            *(*result).data_ptr.add(idx) = cloned_val;
            list_write_tag(&mut *result, idx, tag);
        }
        (*result).len = len as i64;
    }
    result as i64
}

#[no_mangle]
pub extern "C" fn talqor_list_clone_to_typed(ptr: i64, elem_spec: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    let _defer = GcDeferGuard::enter();
    if elem_spec < 0 {
        return talqor_list_clone_to_dynamic(ptr);
    }
    let elem_tag = elem_spec & 0xFF;
    let allow_null = (elem_spec & LIST_SPEC_ALLOW_NULL) != 0;
    let expected_type_id = elem_spec >> 16;
    if !is_live_list_ptr(ptr) {
        raise_runtime_error("cannot convert non-list value to typed list");
        return talqor_typed_list_with_capacity(elem_tag, 0);
    }
    let src = unsafe { &*(ptr as *const TalqorList) };
    let slice = talqor_list_data_slice(src);
    let len = slice.len();
    // Pass 1: validate and convert every element before retaining any ARC slots.
    let mut converted = Vec::with_capacity(len);
    for (idx, &raw) in slice.iter().enumerate() {
        let t = talqor_list_tag_at(src, idx, raw);
        let is_null_val = t == TAG_NONE || (is_arc_tag(t) && raw == 0);
        if elem_tag == TAG_INT {
            if t == TAG_INT {
                converted.push(raw);
            } else {
                raise_runtime_error(format!(
                    "cannot cast list element of tag {} to typed list of tag {}",
                    t, elem_tag
                ));
                return talqor_typed_list_with_capacity(elem_tag, 0);
            }
        } else if elem_tag == TAG_FLOAT {
            if t == TAG_FLOAT {
                converted.push(raw);
            } else if t == TAG_INT {
                converted.push((raw as f64).to_bits() as i64);
            } else {
                raise_runtime_error(format!(
                    "cannot cast list element of tag {} to typed list of tag {}",
                    t, elem_tag
                ));
                return talqor_typed_list_with_capacity(elem_tag, 0);
            }
        } else if elem_tag == TAG_BOOL {
            if t == TAG_BOOL {
                converted.push(i64::from(raw != 0));
            } else {
                raise_runtime_error(format!(
                    "cannot cast list element of tag {} to typed list of tag {}",
                    t, elem_tag
                ));
                return talqor_typed_list_with_capacity(elem_tag, 0);
            }
        } else if elem_tag == TAG_NONE {
            if is_null_val {
                converted.push(0);
            } else {
                raise_runtime_error(format!(
                    "cannot cast list element of tag {} to typed list of tag {}",
                    t, elem_tag
                ));
                return talqor_typed_list_with_capacity(elem_tag, 0);
            }
        } else if is_arc_tag(elem_tag) {
            if is_null_val {
                if !allow_null {
                    raise_runtime_error(
                        "cannot narrow list containing 'none' to non-nullable element type",
                    );
                    return talqor_typed_list_with_capacity(elem_tag, 0);
                }
                converted.push(0);
            } else if t == elem_tag {
                if elem_tag == TAG_OBJECT && expected_type_id > 0 {
                    let hdr = unsafe { &*(raw as *const TalqorObjectHeader) };
                    if i64::from(hdr.type_id) != expected_type_id {
                        raise_runtime_error("list element nominal type mismatch");
                        return talqor_typed_list_with_capacity(elem_tag, 0);
                    }
                }
                converted.push(raw);
            } else {
                raise_runtime_error(format!(
                    "cannot cast list element of tag {} to typed list of tag {}",
                    t, elem_tag
                ));
                return talqor_typed_list_with_capacity(elem_tag, 0);
            }
        } else if t == elem_tag {
            converted.push(raw);
        } else {
            raise_runtime_error(format!(
                "cannot cast list element of tag {} to typed list of tag {}",
                t, elem_tag
            ));
            return talqor_typed_list_with_capacity(elem_tag, 0);
        }
    }
    // Pass 2: allocate target list and retain validated non-null ARC elements.
    if is_arc_tag(elem_tag) {
        for &val in &converted {
            if val != 0 {
                talqor_arc_retain(elem_tag, val);
            }
        }
    }
    alloc_talqor_list_from_i64_slice(elem_tag, &converted, true)
}

#[no_mangle]
pub extern "C" fn talqor_list_cast_from_tagged(
    src_tag: i64,
    ptr: i64,
    target_elem_spec: i64,
) -> i64 {
    let fallback_tag = if target_elem_spec < 0 {
        LIST_ELEM_DYNAMIC
    } else {
        target_elem_spec & 0xFF
    };
    if src_tag == TAG_UNKNOWN_ANY || src_tag == TAG_UNKNOWN_ANY_CONSUME {
        if ptr == 0 {
            return 0;
        }
        if !is_live_list_ptr(ptr) {
            raise_runtime_error("cannot cast non-list value to list");
            return if fallback_tag < 0 {
                talqor_list_new()
            } else {
                talqor_typed_list_with_capacity(fallback_tag, 0)
            };
        }
        let res = if target_elem_spec < 0 {
            talqor_list_clone_to_dynamic(ptr)
        } else {
            talqor_list_clone_to_typed(ptr, target_elem_spec)
        };
        if src_tag == TAG_UNKNOWN_ANY_CONSUME {
            talqor_arc_release(TAG_LIST, ptr);
        }
        return res;
    }
    if src_tag == TAG_NONE && ptr == 0 {
        return 0;
    }
    if src_tag != TAG_LIST {
        raise_runtime_error("cannot cast non-list value to list");
        return if fallback_tag < 0 {
            talqor_list_new()
        } else {
            talqor_typed_list_with_capacity(fallback_tag, 0)
        };
    }
    if ptr == 0 {
        return 0;
    }
    if target_elem_spec < 0 {
        talqor_list_clone_to_dynamic(ptr)
    } else {
        talqor_list_clone_to_typed(ptr, target_elem_spec)
    }
}

#[no_mangle]
pub extern "C" fn talqor_infer_erased_any_tag(val: i64) -> i64 {
    if val != 0 && is_live_list_ptr(val) {
        TAG_LIST
    } else {
        TAG_INT
    }
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_typed_list_load_i64(
    list_ptr: i64,
    idx: i64,
    _check_mode: i64,
) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    if list_ptr == 0 {
        return 0;
    }
    let list = unsafe { &*(list_ptr as *const TalqorList) };
    let slice = talqor_list_data_slice(list);
    let len = slice.len() as i64;
    let norm = if idx < 0 {
        len.saturating_add(idx)
    } else {
        idx
    };
    if (norm as u64) < (len as u64) {
        slice[norm as usize]
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_typed_list_load_f64(
    list_ptr: i64,
    idx: i64,
    _check_mode: i64,
) -> f64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    if list_ptr == 0 {
        return 0.0;
    }
    let list = unsafe { &*(list_ptr as *const TalqorList) };
    let slice = talqor_list_data_slice(list);
    let len = slice.len() as i64;
    let norm = if idx < 0 {
        len.saturating_add(idx)
    } else {
        idx
    };
    if (norm as u64) < (len as u64) {
        f64::from_bits(slice[norm as usize] as u64)
    } else {
        0.0
    }
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_typed_list_load_ptr(
    list_ptr: i64,
    idx: i64,
    elem_tag: i64,
    _check_mode: i64,
) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    if list_ptr == 0 {
        return 0;
    }
    let list = unsafe { &*(list_ptr as *const TalqorList) };
    let slice = talqor_list_data_slice(list);
    let len = slice.len() as i64;
    let norm = if idx < 0 {
        len.saturating_add(idx)
    } else {
        idx
    };
    if (norm as u64) < (len as u64) {
        let val = slice[norm as usize];
        if val != 0 && is_arc_tag(elem_tag) {
            talqor_arc_retain(elem_tag, val);
        }
        val
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_typed_list_store_i64(
    list_ptr: i64,
    idx: i64,
    val: i64,
    _check_mode: i64,
) {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    if list_ptr == 0 {
        return;
    }
    let _defer = GcStoreDeferGuard::enter(true);
    let old_slot = {
        let list = unsafe { &mut *(list_ptr as *mut TalqorList) };
        let len = (list.len.max(0) as usize).min(list.cap.max(0) as usize) as i64;
        let norm = if idx < 0 {
            len.saturating_add(idx)
        } else {
            idx
        };
        if (norm as u64) < (len as u64) {
            let i = norm as usize;
            let store_val = if list.elem_tag == TAG_BOOL {
                i64::from(val != 0)
            } else {
                val
            };
            unsafe {
                if list.has_tags() {
                    let was_compressed = (list.flags & LIST_FLAG_IN_COMPRESSED_SCC) != 0;
                    let old_val = *list.data_ptr.add(i);
                    let old_tag = *list_tags_ptr(list).add(i) as i64;
                    list_write_tag(list, i, TAG_INT);
                    *list.data_ptr.add(i) = store_val;
                    Some((was_compressed, old_tag, old_val))
                } else {
                    *list.data_ptr.add(i) = store_val;
                    None
                }
            }
        } else {
            None
        }
    };
    if let Some((was_compressed, old_tag, old_val)) = old_slot {
        if old_val != 0 && is_arc_tag(old_tag) {
            unsafe {
                sscc_release_old_from_container(was_compressed, old_tag, old_val);
            }
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_typed_list_store_f64(
    list_ptr: i64,
    idx: i64,
    val: f64,
    _check_mode: i64,
) {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    if list_ptr == 0 {
        return;
    }
    let _defer = GcStoreDeferGuard::enter(true);
    let old_slot = {
        let list = unsafe { &mut *(list_ptr as *mut TalqorList) };
        let len = (list.len.max(0) as usize).min(list.cap.max(0) as usize) as i64;
        let norm = if idx < 0 {
            len.saturating_add(idx)
        } else {
            idx
        };
        if (norm as u64) < (len as u64) {
            let i = norm as usize;
            let bits = val.to_bits() as i64;
            unsafe {
                if list.has_tags() {
                    let was_compressed = (list.flags & LIST_FLAG_IN_COMPRESSED_SCC) != 0;
                    let old_val = *list.data_ptr.add(i);
                    let old_tag = *list_tags_ptr(list).add(i) as i64;
                    list_write_tag(list, i, TAG_FLOAT);
                    *list.data_ptr.add(i) = bits;
                    Some((was_compressed, old_tag, old_val))
                } else {
                    *list.data_ptr.add(i) = bits;
                    None
                }
            }
        } else {
            None
        }
    };
    if let Some((was_compressed, old_tag, old_val)) = old_slot {
        if old_val != 0 && is_arc_tag(old_tag) {
            unsafe {
                sscc_release_old_from_container(was_compressed, old_tag, old_val);
            }
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_typed_list_store_ptr(
    list_ptr: i64,
    idx: i64,
    elem_tag: i64,
    new_ptr: i64,
    store_flags: i64,
    _check_mode: i64,
) {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    let should_retain_new = (store_flags & ARC_STORE_FLAG_RETAIN_NEW) != 0;
    let should_release_old = (store_flags & ARC_STORE_FLAG_SKIP_RELEASE_OLD) == 0;
    let flush_on_exit = runtime_cycle_collector_mode() != CYCLE_COLLECTOR_SSCC
        || list_ptr == 0
        || new_ptr == 0
        || !is_cycle_capable_elem_tag(elem_tag);
    let mut defer = GcStoreDeferGuard::enter(flush_on_exit);
    if list_ptr == 0 {
        if !should_retain_new && new_ptr != 0 && is_arc_tag(elem_tag) {
            talqor_arc_release(elem_tag, new_ptr);
        }
        return;
    }
    // T2: Check bounds and retain `new_ptr` before taking `&mut TalqorList` (avoids self-store aliasing).
    let target_idx = {
        let list = unsafe { &*(list_ptr as *const TalqorList) };
        let len = (list.len.max(0) as usize).min(list.cap.max(0) as usize) as i64;
        let norm = if idx < 0 {
            len.saturating_add(idx)
        } else {
            idx
        };
        if (norm as u64) < (len as u64) {
            Some(norm as usize)
        } else {
            None
        }
    };
    let Some(i) = target_idx else {
        defer.allow_flush();
        if !should_retain_new && new_ptr != 0 && is_arc_tag(elem_tag) {
            talqor_arc_release(elem_tag, new_ptr);
        }
        return;
    };
    if should_retain_new && new_ptr != 0 && is_arc_tag(elem_tag) {
        talqor_arc_retain(elem_tag, new_ptr);
    }
    let (was_compressed, old_tag, old_ptr) = {
        let list = unsafe { &mut *(list_ptr as *mut TalqorList) };
        let was_compressed = (list.flags & LIST_FLAG_IN_COMPRESSED_SCC) != 0;
        let (old_ptr, old_tag) = if should_release_old || was_compressed {
            let prev = unsafe { *list.data_ptr.add(i) };
            (prev, talqor_list_tag_at(list, i, prev))
        } else {
            (0, TAG_NONE)
        };
        let store_tag = if new_ptr == 0 && is_arc_tag(elem_tag) {
            TAG_NONE
        } else {
            elem_tag
        };
        let cur_cap = list.cap.max(0) as usize;
        talqor_list_prepare_tag_write(list, store_tag, new_ptr, cur_cap);
        unsafe {
            if list.has_tags() {
                list_write_tag(list, i, store_tag);
            }
            *list.data_ptr.add(i) = new_ptr;
        }
        (was_compressed, old_tag, old_ptr)
    };
    if old_ptr != 0 && is_arc_tag(old_tag) {
        if should_release_old {
            unsafe {
                sscc_release_old_from_container(was_compressed, old_tag, old_ptr);
            }
        } else if was_compressed && is_cycle_capable_elem_tag(old_tag) {
            talqor_sscc_record_witness_deferred(old_tag, old_ptr);
        }
    }
}

// ---------------------------------------------------------------------------
// Tuple
// ---------------------------------------------------------------------------

pub struct TalqorTuple {
    pub ref_count: i64,
    pub tags: Vec<i64>,
    pub data: Vec<i64>,
    pub gc_flags: u8,
    pub gc_buf_slot: u32,
}

impl Drop for TalqorTuple {
    fn drop(&mut self) {
        let was_buf = (self.gc_flags & GC_FLAG_BUFFERED) != 0;
        self.gc_flags &= !(GC_FLAG_BUFFERED | GC_FLAG_IN_OLD);
        if was_buf {
            remove_gc_root_key_on_drop((TAG_TUPLE, self as *mut TalqorTuple as usize));
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_tuple_new(size: i64) -> i64 {
    let len = size.max(0) as usize;
    let alloc_bytes = size_of::<TalqorTuple>() + len * size_of::<i64>() * 2;
    note_allocation(alloc_bytes);
    let tup = Box::new(TalqorTuple {
        ref_count: 1,
        tags: vec![TAG_NONE; len],
        data: vec![0; len],
        gc_flags: 0,
        gc_buf_slot: 0,
    });
    let raw = Box::into_raw(tup) as usize;
    note_cycle_capable_alloc(TAG_TUPLE, raw, alloc_bytes);
    raw as i64
}

#[no_mangle]
pub extern "C" fn talqor_tuple_set(ptr: i64, idx: i64, tag: i64, data: i64) {
    if ptr == 0 {
        return;
    }
    let flush_on_exit = runtime_cycle_collector_mode() != CYCLE_COLLECTOR_SSCC
        || data == 0
        || !is_cycle_capable_elem_tag(tag);
    let _defer = GcStoreDeferGuard::enter(flush_on_exit);
    let i = idx as usize;
    // T2: Check bounds and retain before taking `&mut TalqorTuple` (avoids self-store aliasing).
    let in_bounds = unsafe { i < (*(ptr as *const TalqorTuple)).data.len() };
    if !in_bounds {
        return;
    }
    talqor_arc_retain(tag, data);
    let (was_compressed, old_tag, old_data) = {
        let tup = unsafe { &mut *(ptr as *mut TalqorTuple) };
        let was_compressed = (tup.gc_flags & GC_FLAG_IN_COMPRESSED_SCC) != 0;
        let old_tag = tup.tags[i];
        let old_data = tup.data[i];
        tup.tags[i] = tag;
        tup.data[i] = data;
        (was_compressed, old_tag, old_data)
    };
    if old_data != 0 && is_arc_tag(old_tag) {
        unsafe {
            sscc_release_old_from_container(was_compressed, old_tag, old_data);
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_tuple_set_f64(ptr: i64, idx: i64, val: f64) {
    if ptr == 0 {
        return;
    }
    let _defer = GcStoreDeferGuard::enter(true);
    let old_slot = {
        let tup = unsafe { &mut *(ptr as *mut TalqorTuple) };
        let i = idx as usize;
        if i < tup.data.len() {
            let was_compressed = (tup.gc_flags & GC_FLAG_IN_COMPRESSED_SCC) != 0;
            let old_tag = tup.tags[i];
            let old_data = tup.data[i];
            tup.tags[i] = TAG_FLOAT;
            tup.data[i] = val.to_bits() as i64;
            Some((was_compressed, old_tag, old_data))
        } else {
            None
        }
    };
    if let Some((was_compressed, old_tag, old_data)) = old_slot {
        if old_data != 0 && is_arc_tag(old_tag) {
            unsafe {
                sscc_release_old_from_container(was_compressed, old_tag, old_data);
            }
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_tuple_get_tag(ptr: i64, idx: i64) -> i64 {
    if ptr == 0 {
        return TAG_NONE;
    }
    let tup = unsafe { &*(ptr as *const TalqorTuple) };
    let i = idx as usize;
    if i < tup.tags.len() {
        tup.tags[i]
    } else {
        TAG_NONE
    }
}

#[no_mangle]
pub extern "C" fn talqor_tuple_get_data(ptr: i64, idx: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    let tup = unsafe { &*(ptr as *const TalqorTuple) };
    let i = idx as usize;
    if i < tup.data.len() {
        let value = tup.data[i];
        talqor_arc_retain(tup.tags[i], value);
        value
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn talqor_tuple_get_data_f64(ptr: i64, idx: i64) -> f64 {
    if ptr == 0 {
        return 0.0;
    }
    let tup = unsafe { &*(ptr as *const TalqorTuple) };
    let i = idx as usize;
    if i < tup.data.len() {
        f64::from_bits(tup.data[i] as u64)
    } else {
        0.0
    }
}

#[no_mangle]
pub extern "C" fn talqor_tuple_len(ptr: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    let tup = unsafe { &*(ptr as *const TalqorTuple) };
    tup.data.len() as i64
}

// ---------------------------------------------------------------------------
// Dict
// ---------------------------------------------------------------------------

pub struct TalqorDict {
    pub ref_count: i64,
    pub keys: Vec<String>,
    pub value_tags: Vec<i64>,
    pub value_data: Vec<i64>,
    pub gc_flags: u8,
    pub gc_buf_slot: u32,
}

impl Drop for TalqorDict {
    fn drop(&mut self) {
        let was_buf = (self.gc_flags & GC_FLAG_BUFFERED) != 0;
        self.gc_flags &= !(GC_FLAG_BUFFERED | GC_FLAG_IN_OLD);
        if was_buf {
            remove_gc_root_key_on_drop((TAG_DICT, self as *mut TalqorDict as usize));
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_dict_new() -> i64 {
    note_allocation(size_of::<TalqorDict>());
    let dict = Box::new(TalqorDict {
        ref_count: 1,
        keys: Vec::new(),
        value_tags: Vec::new(),
        value_data: Vec::new(),
        gc_flags: 0,
        gc_buf_slot: 0,
    });
    let raw = Box::into_raw(dict) as usize;
    note_cycle_capable_alloc(TAG_DICT, raw, size_of::<TalqorDict>());
    raw as i64
}

#[no_mangle]
pub extern "C" fn talqor_dict_set(ptr: i64, key_ptr: i64, tag: i64, data: i64) {
    if ptr == 0 {
        return;
    }
    let flush_on_exit = runtime_cycle_collector_mode() != CYCLE_COLLECTOR_SSCC
        || data == 0
        || !is_cycle_capable_elem_tag(tag);
    let _defer = GcStoreDeferGuard::enter(flush_on_exit);
    let key = if key_ptr == 0 {
        String::new()
    } else {
        unsafe { string_ref(key_ptr) }.clone()
    };
    // T2: Retain before taking `&mut TalqorDict` (avoids aliasing on `d[k] = d`).
    talqor_arc_retain(tag, data);
    let old_slot = {
        let dict = unsafe { &mut *(ptr as *mut TalqorDict) };
        let was_compressed = (dict.gc_flags & GC_FLAG_IN_COMPRESSED_SCC) != 0;
        // Check if key already exists
        if let Some(pos) = dict.keys.iter().position(|k| k == &key) {
            let old_tag = dict.value_tags[pos];
            let old_data = dict.value_data[pos];
            dict.value_tags[pos] = tag;
            dict.value_data[pos] = data;
            Some((was_compressed, old_tag, old_data))
        } else {
            let key_bytes = key.capacity();
            let old_keys_cap = dict.keys.capacity();
            let old_tags_cap = dict.value_tags.capacity();
            let old_data_cap = dict.value_data.capacity();
            dict.keys.push(key);
            dict.value_tags.push(tag);
            dict.value_data.push(data);
            let grown_bytes = key_bytes
                .saturating_add(
                    dict.keys
                        .capacity()
                        .saturating_sub(old_keys_cap)
                        .saturating_mul(size_of::<String>()),
                )
                .saturating_add(
                    dict.value_tags
                        .capacity()
                        .saturating_sub(old_tags_cap)
                        .saturating_mul(size_of::<i64>()),
                )
                .saturating_add(
                    dict.value_data
                        .capacity()
                        .saturating_sub(old_data_cap)
                        .saturating_mul(size_of::<i64>()),
                );
            note_sscc_total_alloc_bytes(grown_bytes);
            None
        }
    };
    if let Some((was_compressed, old_tag, old_data)) = old_slot {
        if old_data != 0 && is_arc_tag(old_tag) {
            unsafe {
                sscc_release_old_from_container(was_compressed, old_tag, old_data);
            }
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_dict_set_f64(ptr: i64, key_ptr: i64, val: f64) {
    talqor_dict_set(ptr, key_ptr, TAG_FLOAT, val.to_bits() as i64);
}

#[no_mangle]
pub extern "C" fn talqor_dict_get_tag(ptr: i64, key_ptr: i64) -> i64 {
    if ptr == 0 {
        return TAG_NONE;
    }
    let dict = unsafe { &*(ptr as *const TalqorDict) };
    let key = if key_ptr == 0 {
        String::new()
    } else {
        unsafe { string_ref(key_ptr) }.clone()
    };
    if let Some(pos) = dict.keys.iter().position(|k| k == &key) {
        dict.value_tags[pos]
    } else {
        TAG_NONE
    }
}

#[no_mangle]
pub extern "C" fn talqor_dict_get_data(ptr: i64, key_ptr: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    let dict = unsafe { &*(ptr as *const TalqorDict) };
    let key = if key_ptr == 0 {
        String::new()
    } else {
        unsafe { string_ref(key_ptr) }.clone()
    };
    if let Some(pos) = dict.keys.iter().position(|k| k == &key) {
        let value = dict.value_data[pos];
        talqor_arc_retain(dict.value_tags[pos], value);
        value
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn talqor_dict_get_data_f64(ptr: i64, key_ptr: i64) -> f64 {
    let data = talqor_dict_get_data(ptr, key_ptr);
    f64::from_bits(data as u64)
}

#[no_mangle]
pub extern "C" fn talqor_dict_len(ptr: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    let dict = unsafe { &*(ptr as *const TalqorDict) };
    dict.keys.len() as i64
}

// ---------------------------------------------------------------------------
// Vector (homogeneous f64)
// ---------------------------------------------------------------------------

#[repr(C)]
pub struct TalqorVector {
    pub ref_count: i64,
    pub len: i64,
    pub data_ptr: *const f64,
    pub elements: Vec<f64>,
}

fn talqor_vec_sync_header(vec: &mut TalqorVector) {
    vec.len = vec.elements.len() as i64;
    vec.data_ptr = vec.elements.as_ptr();
}

fn talqor_vec_box_with_capacity(capacity: usize) -> Box<TalqorVector> {
    note_allocation(size_of::<TalqorVector>() + capacity * size_of::<f64>());
    let elements = Vec::with_capacity(capacity);
    Box::new(TalqorVector {
        ref_count: 1,
        len: 0,
        data_ptr: elements.as_ptr(),
        elements,
    })
}

fn talqor_vec_from_elements(elements: Vec<f64>) -> i64 {
    note_allocation(size_of::<TalqorVector>() + elements.capacity() * size_of::<f64>());
    let len = elements.len() as i64;
    let data_ptr = elements.as_ptr();
    let raw = Box::into_raw(Box::new(TalqorVector {
        ref_count: 1,
        len,
        data_ptr,
        elements,
    })) as i64;
    maybe_flush_backstop_gc();
    raw
}

#[no_mangle]
pub extern "C" fn talqor_vec_new() -> i64 {
    let raw = Box::into_raw(talqor_vec_box_with_capacity(0)) as i64;
    maybe_flush_backstop_gc();
    raw
}

#[no_mangle]
pub extern "C" fn talqor_vec_with_capacity(capacity: i64) -> i64 {
    let raw = Box::into_raw(talqor_vec_box_with_capacity(capacity.max(0) as usize)) as i64;
    maybe_flush_backstop_gc();
    raw
}

#[no_mangle]
pub extern "C" fn talqor_vec_push(ptr: i64, val: f64) {
    if ptr == 0 {
        return;
    }
    {
        let v = unsafe { &mut *(ptr as *mut TalqorVector) };
        let old_cap = v.elements.capacity();
        v.elements.push(val);
        let new_cap = v.elements.capacity();
        talqor_vec_sync_header(v);
        if new_cap > old_cap {
            note_sscc_total_alloc_bytes((new_cap - old_cap) * size_of::<f64>());
        }
    }
    maybe_flush_backstop_gc();
}

#[no_mangle]
pub extern "C" fn talqor_vec_get(ptr: i64, idx: i64) -> f64 {
    counter_inc(&BOUNDS_CHECKS);
    if ptr == 0 {
        return 0.0;
    }
    let v = unsafe { &*(ptr as *const TalqorVector) };
    let len = v.elements.len() as i64;
    let i = if idx < 0 {
        (len + idx) as usize
    } else {
        idx as usize
    };
    if i < v.elements.len() {
        v.elements[i]
    } else {
        0.0
    }
}

#[no_mangle]
pub extern "C" fn talqor_vec_set(ptr: i64, idx: i64, val: f64) {
    counter_inc(&BOUNDS_CHECKS);
    if ptr == 0 {
        return;
    }
    let v = unsafe { &mut *(ptr as *mut TalqorVector) };
    let len = v.elements.len() as i64;
    let norm = if idx < 0 {
        len.saturating_add(idx)
    } else {
        idx
    };
    if norm >= 0 && (norm as usize) < v.elements.len() {
        v.elements[norm as usize] = val;
    }
}

#[no_mangle]
pub extern "C" fn talqor_vec_len(ptr: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    let v = unsafe { &*(ptr as *const TalqorVector) };
    v.len
}

// ---------------------------------------------------------------------------
// Closure
// ---------------------------------------------------------------------------

pub struct TalqorClosure {
    pub ref_count: i64,
    pub func_ptr: i64,      // function address
    pub captures: Vec<i64>, // captured values
    pub capture_tags: Vec<i64>,
    pub gc_flags: u8,
    pub gc_buf_slot: u32,
}

impl Drop for TalqorClosure {
    fn drop(&mut self) {
        let was_buf = (self.gc_flags & GC_FLAG_BUFFERED) != 0;
        self.gc_flags &= !(GC_FLAG_BUFFERED | GC_FLAG_IN_OLD);
        if was_buf {
            remove_gc_root_key_on_drop((TAG_CLOSURE, self as *mut TalqorClosure as usize));
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_closure_new(func_ptr: i64, num_captures: i64) -> i64 {
    let captures = num_captures.max(0) as usize;
    let alloc_bytes = size_of::<TalqorClosure>() + captures * size_of::<i64>() * 2;
    note_allocation(alloc_bytes);
    let c = Box::new(TalqorClosure {
        ref_count: 1,
        func_ptr,
        captures: vec![0; captures],
        capture_tags: vec![TAG_NONE; captures],
        gc_flags: 0,
        gc_buf_slot: 0,
    });
    let raw = Box::into_raw(c) as usize;
    note_cycle_capable_alloc(TAG_CLOSURE, raw, alloc_bytes);
    raw as i64
}

#[no_mangle]
pub extern "C" fn talqor_closure_get_func(ptr: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    let c = unsafe { &*(ptr as *const TalqorClosure) };
    c.func_ptr
}

#[no_mangle]
pub extern "C" fn talqor_closure_get_env(ptr: i64, idx: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    let c = unsafe { &*(ptr as *const TalqorClosure) };
    let i = idx as usize;
    if i < c.captures.len() {
        let value = c.captures[i];
        talqor_arc_retain(c.capture_tags[i], value);
        value
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn talqor_closure_set_env(ptr: i64, idx: i64, val: i64) {
    // Split-store payload write preceding `talqor_closure_set_env_tag` + mu_5: never flush mid-split.
    let _defer = GcStoreDeferGuard::enter(false);
    if ptr == 0 {
        return;
    }
    let old_slot = unsafe {
        let c = &mut *(ptr as *mut TalqorClosure);
        let i = idx as usize;
        if i < c.captures.len() {
            let was_compressed = (c.gc_flags & GC_FLAG_IN_COMPRESSED_SCC) != 0;
            let old_tag = c.capture_tags[i];
            let old_val = c.captures[i];
            c.captures[i] = 0;
            Some((i, was_compressed, old_tag, old_val))
        } else {
            None
        }
    };
    if let Some((i, was_compressed, old_tag, old_val)) = old_slot {
        if old_val != 0 && is_arc_tag(old_tag) {
            unsafe {
                sscc_release_old_from_container(was_compressed, old_tag, old_val);
            }
        }
        unsafe {
            let c = &mut *(ptr as *mut TalqorClosure);
            if i < c.captures.len() {
                c.captures[i] = val;
            }
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_closure_set_env_tag(ptr: i64, idx: i64, tag: i64) {
    if ptr == 0 {
        return;
    }
    let c = unsafe { &mut *(ptr as *mut TalqorClosure) };
    let i = idx as usize;
    if i < c.capture_tags.len() {
        talqor_arc_retain(tag, c.captures[i]);
        c.capture_tags[i] = tag;
    }
}

// ---------------------------------------------------------------------------
// Iterator (eager, list-backed)
// ---------------------------------------------------------------------------

pub struct TalqorIterator {
    pub ref_count: i64,
    pub list_ptr: i64, // pointer to TalqorList
    pub index: usize,
    pub gc_flags: u8,
    pub gc_buf_slot: u32,
}

impl Drop for TalqorIterator {
    fn drop(&mut self) {
        let was_buf = (self.gc_flags & GC_FLAG_BUFFERED) != 0;
        self.gc_flags &= !(GC_FLAG_BUFFERED | GC_FLAG_IN_OLD);
        if was_buf {
            remove_gc_root_key_on_drop((TAG_ITERATOR, self as *mut TalqorIterator as usize));
        }
    }
}

thread_local! {
    static ITER_RESULT: RefCell<Option<(Vec<i64>, Vec<i64>)>> = RefCell::new(None);
}

#[no_mangle]
pub extern "C" fn talqor_iter_begin() {
    ITER_RESULT.with(|r| {
        *r.borrow_mut() = Some((Vec::new(), Vec::new()));
    });
}

#[no_mangle]
pub extern "C" fn talqor_iter_yield(tag: i64, data: i64) {
    ITER_RESULT.with(|r| {
        if let Some((tags, datas)) = r.borrow_mut().as_mut() {
            tags.push(tag);
            datas.push(data);
        }
    });
}

#[no_mangle]
pub extern "C" fn talqor_iter_yield_f64(val: f64) {
    talqor_iter_yield(TAG_FLOAT, val.to_bits() as i64);
}

#[no_mangle]
pub extern "C" fn talqor_iter_end() -> i64 {
    let taken = ITER_RESULT.with(|r| r.borrow_mut().take());
    if let Some((tags, data)) = taken {
        let _defer = GcDeferGuard::enter();
        let len = data.len().min(tags.len());
        let list = alloc_talqor_list(len, LIST_ELEM_DYNAMIC, false, true, false);
        unsafe {
            if len > 0 {
                std::ptr::copy_nonoverlapping(data.as_ptr(), (*list).data_ptr, len);
                for i in 0..len {
                    list_write_tag(&mut *list, i, tags[i]);
                }
                (*list).len = len as i64;
            }
        }
        let list_ptr = list as i64;
        note_allocation(size_of::<TalqorIterator>());
        let iter = Box::new(TalqorIterator {
            ref_count: 1,
            list_ptr,
            index: 0,
            gc_flags: 0,
            gc_buf_slot: 0,
        });
        let raw = Box::into_raw(iter) as usize;
        note_cycle_capable_alloc(TAG_ITERATOR, raw, size_of::<TalqorIterator>());
        raw as i64
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn talqor_iter_from_list(list_ptr: i64) -> i64 {
    note_allocation(size_of::<TalqorIterator>());
    let iter = Box::new(TalqorIterator {
        ref_count: 1,
        list_ptr,
        index: 0,
        gc_flags: 0,
        gc_buf_slot: 0,
    });
    let raw = Box::into_raw(iter) as usize;
    note_cycle_capable_alloc(TAG_ITERATOR, raw, size_of::<TalqorIterator>());
    raw as i64
}

#[no_mangle]
pub extern "C" fn talqor_iter_from_range(start: i64, stop: i64, step: i64) -> i64 {
    let _defer = GcDeferGuard::enter();
    let mut data = Vec::new();
    let mut i = start;
    if step > 0 {
        while i < stop {
            data.push(i);
            let Some(next) = i.checked_add(step) else {
                break;
            };
            i = next;
        }
    } else if step < 0 {
        while i > stop {
            data.push(i);
            let Some(next) = i.checked_add(step) else {
                break;
            };
            i = next;
        }
    }
    let list_ptr = alloc_talqor_list_from_i64_slice(TAG_INT, &data, false);
    note_allocation(size_of::<TalqorIterator>());
    let iter = Box::new(TalqorIterator {
        ref_count: 1,
        list_ptr,
        index: 0,
        gc_flags: 0,
        gc_buf_slot: 0,
    });
    let raw = Box::into_raw(iter) as usize;
    note_cycle_capable_alloc(TAG_ITERATOR, raw, size_of::<TalqorIterator>());
    raw as i64
}

#[no_mangle]
pub extern "C" fn talqor_iter_has_next(ptr: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    let iter = unsafe { &*(ptr as *const TalqorIterator) };
    if iter.list_ptr == 0 {
        return 0;
    }
    let list = unsafe { &*(iter.list_ptr as *const TalqorList) };
    let slice = talqor_list_data_slice(list);
    if iter.index < slice.len() {
        1
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn talqor_iter_next_tag(ptr: i64) -> i64 {
    if ptr == 0 {
        return TAG_NONE;
    }
    let iter = unsafe { &*(ptr as *const TalqorIterator) };
    if iter.list_ptr == 0 {
        return TAG_NONE;
    }
    let list = unsafe { &*(iter.list_ptr as *const TalqorList) };
    let slice = talqor_list_data_slice(list);
    if iter.index < slice.len() {
        talqor_list_tag_at(list, iter.index, slice[iter.index])
    } else {
        TAG_NONE
    }
}

#[no_mangle]
pub extern "C" fn talqor_iter_next_data(ptr: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    let iter = unsafe { &mut *(ptr as *mut TalqorIterator) };
    if iter.list_ptr == 0 {
        return 0;
    }
    let list = unsafe { &*(iter.list_ptr as *const TalqorList) };
    let slice = talqor_list_data_slice(list);
    if iter.index < slice.len() {
        let val = slice[iter.index];
        let tag = talqor_list_tag_at(list, iter.index, val);
        if val != 0 && is_arc_tag(tag) {
            talqor_arc_retain(tag, val);
        }
        iter.index += 1;
        val
    } else {
        0
    }
}

// ---------------------------------------------------------------------------
// Exception handling (thread-local flag)
// ---------------------------------------------------------------------------

thread_local! {
    static PENDING_EXCEPTION: RefCell<Option<i64>> = RefCell::new(None);
}

#[no_mangle]
pub extern "C" fn talqor_raise(msg_ptr: i64) {
    PENDING_EXCEPTION.with(|e| {
        talqor_arc_retain(TAG_STRING, msg_ptr);
        let previous = e.borrow_mut().replace(msg_ptr);
        if let Some(previous) = previous {
            talqor_arc_release(TAG_STRING, previous);
        }
    });
}

#[no_mangle]
pub extern "C" fn talqor_has_exception() -> i64 {
    PENDING_EXCEPTION.with(|e| if e.borrow().is_some() { 1 } else { 0 })
}

#[no_mangle]
pub extern "C" fn talqor_get_exception() -> i64 {
    PENDING_EXCEPTION.with(|e| {
        let value = e.borrow().unwrap_or(0);
        talqor_arc_retain(TAG_STRING, value);
        value
    })
}

#[no_mangle]
pub extern "C" fn talqor_clear_exception() {
    PENDING_EXCEPTION.with(|e| {
        if let Some(value) = e.borrow_mut().take() {
            talqor_arc_release(TAG_STRING, value);
        }
    });
}

#[no_mangle]
pub extern "C" fn talqor_giveup(msg_ptr: i64) {
    let msg = if msg_ptr == 0 {
        "giveup".to_string()
    } else {
        unsafe { &*(msg_ptr as *const String) }.clone()
    };
    eprintln!("FATAL: {}", msg);
    std::process::exit(1);
}

// ---------------------------------------------------------------------------
// Print / Write functions (multi-arg print support)
// ---------------------------------------------------------------------------

/// Print an i64 value followed by newline (legacy single-arg).
#[no_mangle]
pub extern "C" fn talqor_print_int(val: i64) {
    println!("{}", val);
}

/// Print an f64 value followed by newline (legacy single-arg).
#[no_mangle]
pub extern "C" fn talqor_print_float(val: f64) {
    if val.fract() == 0.0 && val.is_finite() {
        println!("{:.1}", val);
    } else {
        println!("{}", val);
    }
}

/// Print a bool (legacy single-arg).
#[no_mangle]
pub extern "C" fn talqor_print_bool(val: i64) {
    println!("{}", if val != 0 { "true" } else { "false" });
}

/// Print a heap string (legacy single-arg).
#[no_mangle]
pub extern "C" fn talqor_print_str(ptr: i64) {
    if ptr == 0 {
        println!("none");
        return;
    }
    let s = unsafe { &*(ptr as *const String) };
    println!("{}", s);
}

// -- Write functions (no newline, for multi-arg print) --

#[no_mangle]
pub extern "C" fn talqor_write_int(val: i64) {
    print!("{}", val);
}

#[no_mangle]
pub extern "C" fn talqor_write_float(val: f64) {
    if val.fract() == 0.0 && val.is_finite() {
        print!("{:.1}", val);
    } else {
        print!("{}", val);
    }
}

#[no_mangle]
pub extern "C" fn talqor_write_bool(val: i64) {
    print!("{}", if val != 0 { "true" } else { "false" });
}

#[no_mangle]
pub extern "C" fn talqor_write_str(ptr: i64) {
    if ptr == 0 {
        print!("none");
    } else {
        let s = unsafe { &*(ptr as *const String) };
        print!("{}", s);
    }
}

#[no_mangle]
pub extern "C" fn talqor_write_obj(ptr: i64) {
    if ptr == 0 {
        print!("none");
        return;
    }
    let header = unsafe { &*(ptr as *const TalqorObjectHeader) };
    let meta_ptr = header_meta_ptr(header.vtable_ptr);
    let is_structure = if !meta_ptr.is_null() {
        let meta = unsafe { &*meta_ptr };
        (meta.flags & META_IS_STRUCTURE) != 0
    } else {
        false
    };
    if is_structure {
        print!("<structure@{:x}>", ptr);
    } else {
        print!("<object@{:x}>", ptr);
    }
}

#[no_mangle]
pub extern "C" fn talqor_write_tagged(tag: i64, data: i64) {
    match tag {
        TAG_INT => print!("{}", data),
        TAG_FLOAT => {
            let f = f64::from_bits(data as u64);
            if f.fract() == 0.0 && f.is_finite() {
                print!("{:.1}", f);
            } else {
                print!("{}", f);
            }
        }
        TAG_BOOL => print!("{}", if data != 0 { "true" } else { "false" }),
        TAG_STRING => {
            if data == 0 {
                print!("none");
            } else {
                let s = unsafe { &*(data as *const String) };
                print!("{}", s);
            }
        }
        TAG_NONE => print!("none"),
        TAG_OBJECT => talqor_write_obj(data),
        TAG_LIST => talqor_write_list(data),
        TAG_TUPLE => talqor_write_tuple(data),
        TAG_DICT => talqor_write_dict(data),
        TAG_VECTOR => talqor_write_vec(data),
        TAG_TENSOR => talqor_write_tensor(data),
        TAG_WEAK => print!("<weak>"),
        _ => print!("<unknown>"),
    }
}

#[no_mangle]
pub extern "C" fn talqor_write_list(ptr: i64) {
    if ptr == 0 {
        print!("[]");
        return;
    }
    let list = unsafe { &*(ptr as *const TalqorList) };
    let slice = talqor_list_data_slice(list);
    print!("[");
    for (i, &data) in slice.iter().enumerate() {
        if i > 0 {
            print!(", ");
        }
        let tag = talqor_list_tag_at(list, i, data);
        if tag == TAG_STRING && data != 0 {
            let s = unsafe { &*(data as *const String) };
            print!("\"{}\"", s);
        } else {
            talqor_write_tagged(tag, data);
        }
    }
    print!("]");
}

#[no_mangle]
pub extern "C" fn talqor_write_tuple(ptr: i64) {
    if ptr == 0 {
        print!("()");
        return;
    }
    let tup = unsafe { &*(ptr as *const TalqorTuple) };
    print!("(");
    for (i, (tag, data)) in tup.tags.iter().zip(tup.data.iter()).enumerate() {
        if i > 0 {
            print!(", ");
        }
        talqor_write_tagged(*tag, *data);
    }
    if tup.data.len() == 1 {
        print!(",");
    }
    print!(")");
}

#[no_mangle]
pub extern "C" fn talqor_write_dict(ptr: i64) {
    if ptr == 0 {
        print!("{{}}");
        return;
    }
    let dict = unsafe { &*(ptr as *const TalqorDict) };
    print!("{{");
    for (i, key) in dict.keys.iter().enumerate() {
        if i > 0 {
            print!(", ");
        }
        print!("\"{}\": ", key);
        talqor_write_tagged(dict.value_tags[i], dict.value_data[i]);
    }
    print!("}}");
}

#[no_mangle]
pub extern "C" fn talqor_write_vec(ptr: i64) {
    if ptr == 0 {
        print!("vector[]");
        return;
    }
    let v = unsafe { &*(ptr as *const TalqorVector) };
    print!("vector[");
    for (i, val) in v.elements.iter().enumerate() {
        if i > 0 {
            print!(", ");
        }
        if val.fract() == 0.0 && val.is_finite() {
            print!("{:.1}", val);
        } else {
            print!("{}", val);
        }
    }
    print!("]");
}

#[no_mangle]
pub extern "C" fn talqor_write_space() {
    print!(" ");
}

#[no_mangle]
pub extern "C" fn talqor_write_newline() {
    println!();
}

// ---------------------------------------------------------------------------
// Built-in functions
// ---------------------------------------------------------------------------

/// Convert i64 to a heap-allocated String, return pointer as i64.
#[no_mangle]
pub extern "C" fn talqor_str_from_int(val: i64) -> i64 {
    counter_inc(&NUMERIC_FORMAT_TEMP_STRINGS);
    let s = val.to_string();
    counter_add(&STRING_BYTES_COPIED, s.len() as u64);
    string_ptr(s)
}

/// Convert f64 to a heap-allocated String, return pointer as i64.
#[no_mangle]
pub extern "C" fn talqor_str_from_float(val: f64) -> i64 {
    counter_inc(&NUMERIC_FORMAT_TEMP_STRINGS);
    let s = if val.fract() == 0.0 && val.is_finite() {
        format!("{:.1}", val)
    } else {
        val.to_string()
    };
    counter_add(&STRING_BYTES_COPIED, s.len() as u64);
    string_ptr(s)
}

#[no_mangle]
pub extern "C" fn talqor_str_from_bool(val: i64) -> i64 {
    counter_inc(&NUMERIC_FORMAT_TEMP_STRINGS);
    let s = if val != 0 {
        "true".to_string()
    } else {
        "false".to_string()
    };
    counter_add(&STRING_BYTES_COPIED, s.len() as u64);
    string_ptr(s)
}

/// Concatenate two heap Strings, return new heap String pointer.
#[no_mangle]
pub extern "C" fn talqor_str_concat(a: i64, b: i64) -> i64 {
    let a_str = if a == 0 {
        ""
    } else {
        unsafe { &*(a as *const String) }.as_str()
    };
    let b_str = if b == 0 {
        ""
    } else {
        unsafe { &*(b as *const String) }.as_str()
    };
    let mut result = String::with_capacity(a_str.len() + b_str.len());
    result.push_str(a_str);
    result.push_str(b_str);
    counter_add(&STRING_BYTES_COPIED, (a_str.len() + b_str.len()) as u64);
    string_ptr(result)
}

/// Create a heap String from raw UTF-8 bytes.
#[no_mangle]
pub extern "C" fn talqor_str_lit(ptr: *const u8, len: i64) -> i64 {
    if ptr.is_null() || len <= 0 {
        return string_ptr(String::new());
    }
    let s = unsafe { std::str::from_utf8_unchecked(std::slice::from_raw_parts(ptr, len as usize)) };
    counter_add(&STRING_BYTES_COPIED, s.len() as u64);
    string_ptr(s.to_string())
}

/// Construct the stable header for a compiler-hoisted literal. The compiler
/// calls this once in a function entry pool; loop uses only load the resulting
/// opaque handle. Immortal headers intentionally live for process lifetime.
#[no_mangle]
pub extern "C" fn talqor_str_lit_immortal(ptr: *const u8, len: i64) -> i64 {
    if ptr.is_null() || len < 0 {
        return 0;
    }
    let text =
        unsafe { std::str::from_utf8_unchecked(std::slice::from_raw_parts(ptr, len as usize)) };
    note_string_allocation(text.len());
    let raw = Box::into_raw(Box::new(TalqorString {
        value: text.to_string(),
        ref_count: IMMORTAL_STRING_REFCOUNT,
    })) as i64;
    maybe_flush_backstop_gc();
    raw
}

#[no_mangle]
pub extern "C" fn talqor_str_eq(a: i64, b: i64) -> i64 {
    let a_str = if a == 0 {
        ""
    } else {
        unsafe { &*(a as *const String) }.as_str()
    };
    let b_str = if b == 0 {
        ""
    } else {
        unsafe { &*(b as *const String) }.as_str()
    };
    if a_str == b_str {
        1
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn talqor_str_len(ptr: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    let s = unsafe { &*(ptr as *const String) };
    s.len() as i64
}

#[no_mangle]
pub extern "C" fn talqor_str_byte_len(ptr: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    unsafe { string_ref(ptr) }.len() as i64
}

#[no_mangle]
pub extern "C" fn talqor_str_byte_at(ptr: i64, idx: i64) -> i64 {
    if ptr == 0 {
        raise_runtime_error("string byte index out of bounds");
        return 0;
    }
    let bytes = unsafe { string_ref(ptr) }.as_bytes();
    let len = bytes.len() as i64;
    let norm = if idx < 0 { len.saturating_add(idx) } else { idx };
    if (norm as u64) < (len as u64) {
        bytes[norm as usize] as i64
    } else {
        raise_runtime_error("string byte index out of bounds");
        0
    }
}

#[no_mangle]
pub extern "C" fn talqor_str_byte_slice(ptr: i64, start: i64, end: i64) -> i64 {
    if ptr == 0 {
        return string_ptr(String::new());
    }
    let text = unsafe { string_ref(ptr) };
    let len = text.len() as i64;
    let raw_s = if start < 0 {
        len.saturating_add(start).clamp(0, len) as usize
    } else {
        start.min(len) as usize
    };
    let raw_e = if end < 0 {
        len.saturating_add(end).clamp(0, len) as usize
    } else {
        end.min(len) as usize
    };
    if !text.is_char_boundary(raw_s) || !text.is_char_boundary(raw_e) {
        raise_runtime_error("string slice index is not on a UTF-8 character boundary");
        return string_ptr(String::new());
    }
    let s = raw_s;
    let e = raw_e.max(raw_s);
    counter_add(&STRING_BYTES_COPIED, (e - s) as u64);
    string_ptr(text[s..e].to_string())
}

#[no_mangle]
pub extern "C" fn talqor_str_byte_slice_checked(ptr: i64, start: i64, end: i64) -> i64 {
    if ptr == 0 {
        if start == 0 && end == 0 {
            return string_ptr(String::new());
        }
        raise_runtime_error("string slice index out of bounds");
        return string_ptr(String::new());
    }
    let text = unsafe { string_ref(ptr) };
    let len = text.len() as i64;
    if start < 0 || end < start || end > len {
        raise_runtime_error("string slice index out of bounds");
        return string_ptr(String::new());
    }
    let (s, e) = (start as usize, end as usize);
    if !text.is_char_boundary(s) || !text.is_char_boundary(e) {
        raise_runtime_error("string slice index is not on a UTF-8 character boundary");
        return string_ptr(String::new());
    }
    counter_add(&STRING_BYTES_COPIED, (e - s) as u64);
    string_ptr(text[s..e].to_string())
}

#[no_mangle]
pub extern "C" fn talqor_str_char_at(ptr: i64, idx: i64) -> i64 {
    if ptr == 0 {
        raise_runtime_error("string index out of bounds");
        return string_ptr(String::new());
    }
    let text = unsafe { string_ref(ptr) };
    let len = text.len() as i64;
    let norm = if idx < 0 { len.saturating_add(idx) } else { idx };
    if (norm as u64) >= (len as u64) {
        raise_runtime_error("string index out of bounds");
        return string_ptr(String::new());
    }
    let b_idx = norm as usize;
    if !text.is_char_boundary(b_idx) {
        raise_runtime_error("string index is not on a UTF-8 character boundary");
        return string_ptr(String::new());
    }
    let ch = text[b_idx..].chars().next().unwrap();
    let end = b_idx + ch.len_utf8();
    counter_add(&STRING_BYTES_COPIED, (end - b_idx) as u64);
    string_ptr(text[b_idx..end].to_string())
}

// ---------------------------------------------------------------------------
// Tier-2 Once-Evaluated Module Constant Storage (ADR 0013 §4.1)
// ---------------------------------------------------------------------------

static MODULE_CONSTS: OnceLock<RwLock<HashMap<i64, (i64, i64)>>> = OnceLock::new();

#[inline]
fn module_consts_store() -> &'static RwLock<HashMap<i64, (i64, i64)>> {
    MODULE_CONSTS.get_or_init(|| RwLock::new(HashMap::new()))
}

#[no_mangle]
pub extern "C" fn talqor_module_const_set(slot_key: i64, tag: i64, val: i64) {
    let _defer = GcDeferGuard::enter();
    let stored_val = if tag == TAG_BOOL {
        i64::from(val != 0)
    } else {
        val
    };
    if stored_val != 0 && is_arc_tag(tag) {
        talqor_arc_retain(tag, stored_val);
    }
    let previous = {
        let mut guard = module_consts_store()
            .write()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        guard.insert(slot_key, (tag, stored_val))
    };
    if let Some((old_tag, old_val)) = previous {
        if old_val != 0 && is_arc_tag(old_tag) {
            talqor_arc_release(old_tag, old_val);
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_module_const_get(slot_key: i64) -> i64 {
    let (tag, val) = {
        let guard = module_consts_store()
            .read()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        guard.get(&slot_key).copied().unwrap_or((TAG_NONE, 0))
    };
    if val != 0 && is_arc_tag(tag) {
        talqor_arc_retain(tag, val);
    }
    val
}

#[no_mangle]
pub extern "C" fn talqor_module_const_get_tag(slot_key: i64) -> i64 {
    let guard = module_consts_store()
        .read()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    guard
        .get(&slot_key)
        .map(|&(tag, _)| tag)
        .unwrap_or(TAG_NONE)
}

#[cfg(test)]
pub(crate) fn clear_module_consts_for_test(keys: &[i64]) {
    let removed = {
        let mut guard = module_consts_store()
            .write()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        let mut out = Vec::with_capacity(keys.len());
        for key in keys {
            if let Some(entry) = guard.remove(key) {
                out.push(entry);
            }
        }
        out
    };
    for (tag, val) in removed {
        if val != 0 && is_arc_tag(tag) {
            talqor_arc_release(tag, val);
        }
    }
}

// ---------------------------------------------------------------------------
// Zero-Alloc Thread-Local Extended.Any Call/Return Tag Channel (ADR 0013)
// ---------------------------------------------------------------------------

pub const MAX_ANY_ARG_TAG_SLOTS: usize = 32;

thread_local! {
    static ANY_ARG_TAGS: [Cell<i64>; MAX_ANY_ARG_TAG_SLOTS] =
        std::array::from_fn(|_| Cell::new(TAG_INT));
    static ANY_RET_TAG: Cell<i64> = const { Cell::new(TAG_INT) };
}

#[no_mangle]
pub extern "C" fn talqor_set_any_arg_tag(slot_idx: i64, tag: i64) {
    if (slot_idx as u64) < (MAX_ANY_ARG_TAG_SLOTS as u64) {
        ANY_ARG_TAGS.with(|slots| slots[slot_idx as usize].set(tag));
    }
}

#[no_mangle]
pub extern "C" fn talqor_take_any_arg_tag(slot_idx: i64) -> i64 {
    if (slot_idx as u64) < (MAX_ANY_ARG_TAG_SLOTS as u64) {
        ANY_ARG_TAGS.with(|slots| slots[slot_idx as usize].replace(TAG_INT))
    } else {
        TAG_INT
    }
}

#[no_mangle]
pub extern "C" fn talqor_set_any_ret_tag(tag: i64) {
    ANY_RET_TAG.with(|slot| slot.set(tag));
}

#[no_mangle]
pub extern "C" fn talqor_take_any_ret_tag() -> i64 {
    ANY_RET_TAG.with(|slot| slot.replace(TAG_INT))
}

/// range(stop) or range(start, stop) or range(start, stop, step) -> iterator
#[no_mangle]
pub extern "C" fn talqor_range(start: i64, stop: i64, step: i64) -> i64 {
    talqor_iter_from_range(start, stop, step)
}

// ---------------------------------------------------------------------------
// v1.4 runtime-specialized intrinsic fallbacks
// ---------------------------------------------------------------------------

#[no_mangle]
pub extern "C" fn talqor_intrinsic_list_len_known(ptr: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    talqor_list_len(ptr)
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_list_push_reserved(ptr: i64, tag: i64, data: i64) {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&RESERVED_LIST_PUSHES);
    if ptr == 0 {
        return;
    }
    if !is_live_list_ptr(ptr) {
        raise_runtime_error("append expects a list");
        return;
    }
    let list = unsafe { &mut *(ptr as *mut TalqorList) };
    if list.is_static_typed() {
        raise_runtime_error("cannot dynamically mutate a statically typed list");
        return;
    }
    let val = if tag == TAG_BOOL {
        i64::from(data != 0)
    } else {
        data
    };
    let len = list.len.max(0) as usize;
    let cap = list.cap.max(0) as usize;
    let can_push_tagless = !list.has_tags()
        && (tag == list.elem_tag || (tag == TAG_NONE && val == 0 && is_arc_tag(list.elem_tag)));
    if len < cap && (can_push_tagless || list.has_tags()) {
        if val != 0 && is_arc_tag(tag) {
            talqor_arc_retain(tag, val);
        }
        unsafe {
            *list.data_ptr.add(len) = val;
            if list.has_tags() {
                list_write_tag(list, len, tag);
            }
        }
        list.len = (len + 1) as i64;
    } else {
        talqor_list_push(ptr, tag, val);
    }
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_list_iter_next_fast(iter: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    talqor_iter_next_data(iter)
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_list_get_data_fused_i64(ptr: i64, idx: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&FUSED_ELEMENT_LOADS);
    counter_inc(&TYPED_CONTAINER_HITS);
    if ptr == 0 {
        return 0;
    }
    let list = unsafe { &*(ptr as *const TalqorList) };
    let slice = talqor_list_data_slice(list);
    if let Some(i) = normalize_list_index(slice.len(), idx) {
        slice[i]
    } else {
        0
    }
}

fn alloc_intrinsic_typed_buffer(elem_tag: i64, capacity: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&TYPED_CONTAINER_HITS);
    let cap = capacity.max(0) as usize;
    alloc_talqor_list(cap, elem_tag, true, false, false) as i64
}

/// Allocates the physical storage used by a proof-specialized `Buffer<i64>`.
/// No tag plane is allocated: the optimizing pass guarantees homogeneous i64
/// elements and prevents the value from reaching a generic-list observer.
#[no_mangle]
pub extern "C" fn talqor_intrinsic_buffer_i64_new(capacity: i64) -> i64 {
    alloc_intrinsic_typed_buffer(TAG_INT, capacity)
}

/// Safe ABI fallback for backends that do not implement the direct store.
#[no_mangle]
pub extern "C" fn talqor_intrinsic_buffer_i64_push_unchecked(ptr: i64, data: i64) {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&RESERVED_LIST_PUSHES);
    if ptr == 0 {
        return;
    }
    let list = unsafe { &mut *(ptr as *mut TalqorList) };
    let len = list.len.max(0) as usize;
    let cap = list.cap.max(0) as usize;
    debug_assert!(len < cap);
    if len < cap {
        unsafe {
            *list.data_ptr.add(len) = data;
        }
        list.len = (len + 1) as i64;
    }
}

/// Safe ABI fallback for backends that do not implement the raw slice load.
#[no_mangle]
pub extern "C" fn talqor_intrinsic_buffer_i64_load_unchecked(ptr: i64, idx: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&BORROWED_SLICE_HITS);
    if ptr == 0 || idx < 0 {
        return 0;
    }
    let list = unsafe { &*(ptr as *const TalqorList) };
    talqor_list_data_slice(list)
        .get(idx as usize)
        .copied()
        .unwrap_or(0)
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_buffer_i64_clear(ptr: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    if ptr != 0 {
        let list = unsafe { &mut *(ptr as *mut TalqorList) };
        list.len = 0;
    }
    ptr
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_buffer_f64_new(capacity: i64) -> i64 {
    alloc_intrinsic_typed_buffer(TAG_FLOAT, capacity)
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_buffer_f64_push_unchecked(ptr: i64, value: f64) {
    talqor_intrinsic_buffer_i64_push_unchecked(ptr, value.to_bits() as i64)
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_buffer_f64_load_unchecked(ptr: i64, idx: i64) -> f64 {
    f64::from_bits(talqor_intrinsic_buffer_i64_load_unchecked(ptr, idx) as u64)
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_buffer_bool_new(capacity: i64) -> i64 {
    alloc_intrinsic_typed_buffer(TAG_BOOL, capacity)
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_buffer_bool_push_unchecked(ptr: i64, value: i64) {
    talqor_intrinsic_buffer_i64_push_unchecked(ptr, i64::from(value != 0))
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_buffer_bool_load_unchecked(ptr: i64, idx: i64) -> i64 {
    i64::from(talqor_intrinsic_buffer_i64_load_unchecked(ptr, idx) != 0)
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_list_pipeline_fusion_hit(_marker: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&TYPED_CONTAINER_HITS);
    0
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_vector_len_known(ptr: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    talqor_vec_len(ptr)
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_vector_get_unchecked_guarded(ptr: i64, idx: i64) -> f64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    if ptr == 0 {
        return 0.0;
    }
    let v = unsafe { &*(ptr as *const TalqorVector) };
    let len = v.elements.len() as i64;
    let normalized = if idx < 0 { len + idx } else { idx };
    if normalized < 0 {
        return 0.0;
    }
    v.elements.get(normalized as usize).copied().unwrap_or(0.0)
}

/// Raw vector element load used only after MIR has proved `0 <= idx < len`
/// and that no operation in the loop can invalidate the vector data pointer.
/// Unlike the guarded compatibility intrinsic, this performs no per-element
/// null, sign, or bounds checks.
#[no_mangle]
pub extern "C" fn talqor_intrinsic_vector_load_unchecked(ptr: i64, idx: i64) -> f64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&FUSED_ELEMENT_LOADS);
    counter_inc(&TYPED_CONTAINER_HITS);
    unsafe {
        let vector = &*(ptr as *const TalqorVector);
        *vector.data_ptr.add(idx as usize)
    }
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_string_builder_new(capacity: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    let cap = capacity.max(0) as usize;
    let mut value = String::new();
    value.reserve(cap);
    note_string_allocation(cap);
    let raw = Box::into_raw(Box::new(TalqorString {
        value,
        ref_count: 1,
    })) as i64;
    maybe_flush_backstop_gc();
    raw
}

#[cfg(any(feature = "runtime-counters", test))]
#[inline(always)]
fn note_builder_growth(before_capacity: usize, after_capacity: usize) {
    if after_capacity > before_capacity {
        counter_inc(&STRING_BUILDER_GROWS);
    }
}

#[inline(always)]
fn note_builder_append(before_capacity: usize, after_capacity: usize, appended_bytes: usize) {
    if after_capacity > before_capacity {
        note_sscc_total_alloc_bytes(after_capacity - before_capacity);
    }
    #[cfg(any(feature = "runtime-counters", test))]
    {
        note_builder_growth(before_capacity, after_capacity);
        counter_inc(&TEXT_SINK_APPENDS);
        counter_add(&STRING_BYTES_COPIED, appended_bytes as u64);
    }
    #[cfg(not(any(feature = "runtime-counters", test)))]
    {
        let _ = appended_bytes;
    }
}

fn mutable_builder(builder: i64) -> i64 {
    if builder != 0
        && unsafe { (*(builder as *const TalqorString)).ref_count == IMMORTAL_STRING_REFCOUNT }
    {
        string_ptr(clone_string(builder))
    } else {
        builder
    }
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_string_builder_append_literal(
    builder: i64,
    ptr: *const u8,
    len: i64,
) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    if builder == 0 {
        return builder;
    }
    if ptr.is_null() {
        return builder;
    }
    let len = len.max(0) as usize;
    if len == 0 {
        return builder;
    }
    let builder = mutable_builder(builder);
    {
        let text = unsafe { std::str::from_utf8_unchecked(std::slice::from_raw_parts(ptr, len)) };
        let builder_ref = unsafe { &mut *(builder as *mut String) };
        let before_capacity = builder_ref.capacity();
        builder_ref.push_str(text);
        counter_inc(&STATIC_STRING_VIEW_HITS);
        note_builder_append(before_capacity, builder_ref.capacity(), len);
    }
    maybe_flush_backstop_gc();
    builder
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_string_builder_append_value(builder: i64, value: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    if builder == 0 || value == 0 {
        return builder;
    }
    let builder = mutable_builder(builder);
    {
        let value_ref = unsafe { &*(value as *const String) };
        let builder_ref = unsafe { &mut *(builder as *mut String) };
        let before_capacity = builder_ref.capacity();
        builder_ref.push_str(value_ref);
        note_builder_append(before_capacity, builder_ref.capacity(), value_ref.len());
    }
    maybe_flush_backstop_gc();
    builder
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_string_builder_append_int(builder: i64, value: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&DIRECT_NUMERIC_APPENDS);
    if builder == 0 {
        return builder;
    }
    let builder = mutable_builder(builder);
    {
        let builder_ref = unsafe { &mut *(builder as *mut String) };
        let before_capacity = builder_ref.capacity();
        let appended = append_i64_decimal(builder_ref, value);
        note_builder_append(before_capacity, builder_ref.capacity(), appended);
    }
    maybe_flush_backstop_gc();
    builder
}

fn append_i64_decimal(out: &mut String, value: i64) -> usize {
    let mut digits = [0_u8; 20];
    let mut cursor = digits.len();
    let mut magnitude = value.unsigned_abs();
    loop {
        cursor -= 1;
        digits[cursor] = b'0' + (magnitude % 10) as u8;
        magnitude /= 10;
        if magnitude == 0 {
            break;
        }
    }
    if value < 0 {
        out.push('-');
    }
    // The buffer contains decimal ASCII only, therefore it is valid UTF-8.
    unsafe { out.as_mut_vec().extend_from_slice(&digits[cursor..]) };
    digits.len() - cursor + usize::from(value < 0)
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_string_builder_append_decorated_int(
    builder: i64,
    prefix_ptr: *const u8,
    prefix_len: i64,
    value: i64,
    suffix_ptr: *const u8,
    suffix_len: i64,
) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&DIRECT_NUMERIC_APPENDS);
    if builder == 0 {
        return builder;
    }
    let builder = mutable_builder(builder);
    let prefix_len = prefix_len.max(0) as usize;
    let suffix_len = suffix_len.max(0) as usize;
    {
        let builder_ref = unsafe { &mut *(builder as *mut String) };
        let before_capacity = builder_ref.capacity();
        let before_len = builder_ref.len();
        if prefix_len != 0 && !prefix_ptr.is_null() {
            let prefix = unsafe { std::slice::from_raw_parts(prefix_ptr, prefix_len) };
            unsafe { builder_ref.as_mut_vec().extend_from_slice(prefix) };
            counter_inc(&STATIC_STRING_VIEW_HITS);
        }
        append_i64_decimal(builder_ref, value);
        if suffix_len != 0 && !suffix_ptr.is_null() {
            let suffix = unsafe { std::slice::from_raw_parts(suffix_ptr, suffix_len) };
            unsafe { builder_ref.as_mut_vec().extend_from_slice(suffix) };
            counter_inc(&STATIC_STRING_VIEW_HITS);
        }
        note_builder_append(
            before_capacity,
            builder_ref.capacity(),
            builder_ref.len().saturating_sub(before_len),
        );
    }
    maybe_flush_backstop_gc();
    builder
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_string_builder_append_float(builder: i64, value: f64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&DIRECT_NUMERIC_APPENDS);
    if builder == 0 {
        return builder;
    }
    let builder = mutable_builder(builder);
    {
        let builder_ref = unsafe { &mut *(builder as *mut String) };
        let before_capacity = builder_ref.capacity();
        let before_len = builder_ref.len();
        if value.fract() == 0.0 && value.is_finite() {
            let _ = write!(builder_ref, "{:.1}", value);
        } else {
            let _ = write!(builder_ref, "{}", value);
        }
        note_builder_append(
            before_capacity,
            builder_ref.capacity(),
            builder_ref.len().saturating_sub(before_len),
        );
    }
    maybe_flush_backstop_gc();
    builder
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_string_builder_append_bool(builder: i64, value: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&DIRECT_NUMERIC_APPENDS);
    if builder == 0 {
        return builder;
    }
    let builder = mutable_builder(builder);
    {
        let text = if value != 0 { "true" } else { "false" };
        let builder_ref = unsafe { &mut *(builder as *mut String) };
        let before_capacity = builder_ref.capacity();
        builder_ref.push_str(text);
        note_builder_append(before_capacity, builder_ref.capacity(), text.len());
    }
    maybe_flush_backstop_gc();
    builder
}

/// Read the current TextSink length without materializing a separate String.
#[no_mangle]
pub extern "C" fn talqor_intrinsic_string_builder_len(builder: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&TEXT_SINK_LEN_READS);
    if builder == 0 {
        return 0;
    }
    unsafe { (&*(builder as *const String)).len() as i64 }
}

/// Reset a TextSink while retaining its allocation for subsequent appends.
#[no_mangle]
pub extern "C" fn talqor_intrinsic_string_builder_clear(builder: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&TEXT_SINK_CLEARS);
    let builder = mutable_builder(builder);
    if builder != 0 {
        unsafe { (&mut *(builder as *mut String)).clear() };
    }
    builder
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_string_builder_finish(builder: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&TEXT_MATERIALIZATIONS);
    builder
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_task_elision_hit(_marker: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&SYNC_SHADOW_CLONE_HITS);
    counter_inc(&TASK_ELISIONS);
    0
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_json_literal_specialization_hit(_marker: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&JSON_LITERAL_SPECIALIZATION_HITS);
    0
}

#[no_mangle]
pub extern "C" fn talqor_task_note_await_ready() {
    counter_inc(&AWAIT_READY_RESULTS);
}

#[no_mangle]
pub extern "C" fn talqor_task_note_await_pending() {
    counter_inc(&AWAIT_PENDING_RESULTS);
}

#[no_mangle]
pub extern "C" fn talqor_task_note_await_error() {
    counter_inc(&AWAIT_ERROR_RESULTS);
}

/// Integer power
#[no_mangle]
pub extern "C" fn talqor_pow_int(base: i64, exp: i64) -> i64 {
    if exp < 0 {
        return 0;
    }
    let mut result: i64 = 1;
    let mut b = base;
    let mut e = exp;
    while e > 0 {
        if e & 1 == 1 {
            result = result.wrapping_mul(b);
        }
        b = b.wrapping_mul(b);
        e >>= 1;
    }
    result
}

#[no_mangle]
pub extern "C" fn talqor_int_decimal_len(value: i64) -> i64 {
    if value == i64::MIN {
        return 20;
    }
    let mut n = if value < 0 { -value } else { value };
    let mut digits = 1;
    while n >= 10 {
        digits += 1;
        n /= 10;
    }
    if value < 0 {
        digits + 1
    } else {
        digits
    }
}

/// Float power
#[no_mangle]
pub extern "C" fn talqor_pow_float(base: f64, exp: f64) -> f64 {
    base.powf(exp)
}

/// IEEE-754 / C `fmod` float remainder
#[no_mangle]
pub extern "C" fn talqor_fmod(a: f64, b: f64) -> f64 {
    a % b
}

/// Generic len() for any tagged type
#[no_mangle]
pub extern "C" fn talqor_len(tag: i64, ptr: i64) -> i64 {
    match tag {
        TAG_LIST => talqor_list_len(ptr),
        TAG_TUPLE => talqor_tuple_len(ptr),
        TAG_DICT => talqor_dict_len(ptr),
        TAG_VECTOR => talqor_vec_len(ptr),
        TAG_TENSOR => talqor_tensor_numel(ptr),
        TAG_STRING => talqor_str_len(ptr),
        _ => 0,
    }
}

/// type() — returns a string describing the type
#[no_mangle]
pub extern "C" fn talqor_type_of(tag: i64) -> i64 {
    let name = match tag {
        TAG_INT => "Number.int32",
        TAG_FLOAT => "Number.float64",
        TAG_BOOL => "Const.bool",
        TAG_STRING => "Character.string",
        TAG_NONE => "Const.none",
        TAG_OBJECT => "Extended.Class",
        TAG_LIST => "Dataset.list",
        TAG_TUPLE => "Dataset.tuple",
        TAG_DICT => "Dataset.dict",
        TAG_VECTOR => "Dataset.vector",
        TAG_CLOSURE => "Extended.Function",
        TAG_ITERATOR => "Extended.Iterator",
        TAG_TASK => "Extended.AsyncTask",
        TAG_PYOBJECT => "Extended.PyObject",
        TAG_TENSOR => "Dataset.tensor",
        TAG_WEAK => "weak",
        _ => "unknown",
    };
    string_ptr(name)
}

/// int(value) — convert to integer
/// Takes (tag, data) as the tagged value
#[no_mangle]
pub extern "C" fn talqor_int_cast(tag: i64, data: i64) -> i64 {
    match tag {
        TAG_INT => data,
        TAG_FLOAT => {
            let f = f64::from_bits(data as u64);
            f as i64
        }
        TAG_BOOL => data,
        TAG_STRING => {
            if data == 0 {
                return 0;
            }
            let s = unsafe { &*(data as *const String) };
            s.trim()
                .parse::<i64>()
                .unwrap_or_else(|_| s.trim().parse::<f64>().map(|f| f as i64).unwrap_or(0))
        }
        _ => 0,
    }
}

/// float(value) — convert to float
/// Takes (tag, data) as the tagged value
#[no_mangle]
pub extern "C" fn talqor_float_cast(tag: i64, data: i64) -> f64 {
    match tag {
        TAG_INT => data as f64,
        TAG_FLOAT => f64::from_bits(data as u64),
        TAG_BOOL => data as f64,
        TAG_STRING => {
            if data == 0 {
                return 0.0;
            }
            let s = unsafe { &*(data as *const String) };
            s.trim().parse::<f64>().unwrap_or(0.0)
        }
        _ => 0.0,
    }
}

/// append(list, value) — append a tagged value to a list
#[no_mangle]
pub extern "C" fn talqor_append(list_ptr: i64, tag: i64, data: i64) {
    if list_ptr == 0 || !is_live_list_ptr(list_ptr) {
        raise_runtime_error("append expects a list");
        return;
    }
    talqor_list_push(list_ptr, tag, data);
}

// ---------------------------------------------------------------------------
// Lazy WeakControlBlock & 3-Phase Trial-Deletion Cycle Collector (ADR 0013 §5)
// ---------------------------------------------------------------------------

#[repr(C)]
pub struct WeakControlBlock {
    pub target_ptr: i64,
    pub weak_count: i64,
}

pub const GC_PURPLE_THRESHOLD: usize = 4096;
const GC_ADAPTIVE_MAX_THRESHOLD: usize = 1 << 20;
const GC_MAX_CASCADE_ROUNDS: usize = 4;

#[cfg(not(feature = "legacy-gc-buffer"))]
#[inline(always)]
unsafe fn get_node_gc_buf_slot(tag: i64, ptr: usize) -> u32 {
    match tag {
        TAG_OBJECT => (*(ptr as *const TalqorObjectHeader)).gc_buf_slot,
        TAG_LIST => (*(ptr as *const TalqorList)).gc_buf_slot,
        TAG_TUPLE => (*(ptr as *const TalqorTuple)).gc_buf_slot,
        TAG_DICT => (*(ptr as *const TalqorDict)).gc_buf_slot,
        TAG_CLOSURE => (*(ptr as *const TalqorClosure)).gc_buf_slot,
        TAG_ITERATOR => (*(ptr as *const TalqorIterator)).gc_buf_slot,
        TAG_TASK => (*(ptr as *const TalqorTask)).gc_buf_slot,
        _ => 0,
    }
}

#[cfg(not(feature = "legacy-gc-buffer"))]
#[inline(always)]
unsafe fn set_node_gc_buf_slot(tag: i64, ptr: usize, slot: u32) {
    match tag {
        TAG_OBJECT => (*(ptr as *mut TalqorObjectHeader)).gc_buf_slot = slot,
        TAG_LIST => (*(ptr as *mut TalqorList)).gc_buf_slot = slot,
        TAG_TUPLE => (*(ptr as *mut TalqorTuple)).gc_buf_slot = slot,
        TAG_DICT => (*(ptr as *mut TalqorDict)).gc_buf_slot = slot,
        TAG_CLOSURE => (*(ptr as *mut TalqorClosure)).gc_buf_slot = slot,
        TAG_ITERATOR => (*(ptr as *mut TalqorIterator)).gc_buf_slot = slot,
        TAG_TASK => (*(ptr as *mut TalqorTask)).gc_buf_slot = slot,
        _ => {}
    }
}

#[cfg(not(feature = "legacy-gc-buffer"))]
#[derive(Default)]
struct IntrusiveHeaderSlots;

#[cfg(not(feature = "legacy-gc-buffer"))]
impl GcSlotStore for IntrusiveHeaderSlots {
    #[inline(always)]
    unsafe fn get_index(&self, key: (i64, usize), is_old: bool) -> Option<usize> {
        let raw = get_node_gc_buf_slot(key.0, key.1);
        let raw_idx = raw & GC_BUF_SLOT_INDEX_MASK;
        if raw_idx == 0 {
            return None;
        }
        let raw_old = (raw & GC_BUF_SLOT_OLD_BIT) != 0;
        if raw_old == is_old {
            Some((raw_idx - 1) as usize)
        } else {
            None
        }
    }

    #[inline(always)]
    unsafe fn set_index(&mut self, key: (i64, usize), is_old: bool, idx: usize) {
        debug_assert!(
            idx < (GC_BUF_SLOT_INDEX_MASK as usize) - 1,
            "gc_buf_slot index overflow: {idx}"
        );
        let encoded = ((idx as u32) + 1) | if is_old { GC_BUF_SLOT_OLD_BIT } else { 0 };
        set_node_gc_buf_slot(key.0, key.1, encoded);
    }

    #[inline(always)]
    unsafe fn clear_index(&mut self, key: (i64, usize), is_old: bool) -> Option<usize> {
        let prev = self.get_index(key, is_old);
        if prev.is_some() {
            set_node_gc_buf_slot(key.0, key.1, 0);
        }
        prev
    }

    #[inline(always)]
    unsafe fn clear_all(&mut self, drained: &[(i64, usize)], _is_old: bool) {
        for &(tag, ptr) in drained {
            set_node_gc_buf_slot(tag, ptr, 0);
        }
    }
}

#[cfg(feature = "legacy-gc-buffer")]
type ActiveGcSlotStore = MapSlotStore;
#[cfg(not(feature = "legacy-gc-buffer"))]
type ActiveGcSlotStore = IntrusiveHeaderSlots;

type ActivePurpleBuffer = GcNodeBuffer<ActiveGcSlotStore, false>;

thread_local! {
    static WEAK_TARGETS: RefCell<FastPtrMap<*mut WeakControlBlock>> =
        RefCell::new(FastPtrMap::default());
    static PURPLE_ROOTS: RefCell<ActivePurpleBuffer> = RefCell::new(ActivePurpleBuffer::default());
    static PURPLE_COUNT: Cell<usize> = const { Cell::new(0) };
    static SSCC_STATE: RefCell<GenerationalWitnessState<ActiveGcSlotStore>> =
        RefCell::new(GenerationalWitnessState::default());
    static SSCC_DIAG: RefCell<WitnessDiagRegistry> =
        RefCell::new(WitnessDiagRegistry::default());
    // Counter-only live-node set for slab-reuse-safe `repeated_node_visits` tracking.
    #[cfg(any(feature = "runtime-counters", test))]
    static GC_SEEN_NODES: RefCell<SsccKeySet> = RefCell::new(SsccKeySet::default());
    // Counter-only per-round pause duration samples (ns), split into all / mid-run / exit-cleanup.
    #[cfg(any(feature = "runtime-counters", test))]
    static GC_PAUSE_SAMPLES_NS: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) };
    #[cfg(any(feature = "runtime-counters", test))]
    static GC_MIDRUN_PAUSE_SAMPLES_NS: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) };
    #[cfg(any(feature = "runtime-counters", test))]
    static GC_EXIT_CLEANUP_PAUSE_SAMPLES_NS: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) };
    // Step 3d dirty-seed tracking for component-scoped Major GC cascades (zero cost outside Step 3d).
    static TRACKING_CASCADE_RELEASES: Cell<bool> = const { Cell::new(false) };
    static IN_STEP3D_NARROW_CASCADE: Cell<bool> = const { Cell::new(false) };
    static DIRTY_CASCADE_SEEDS: RefCell<SsccKeySet> = RefCell::new(SsccKeySet::default());
    // Opt-in Shadow Graph Oracle live registry (`TALQOR_SSCC_ORACLE_LOG`, Milestone 4.0c).
    static ORACLE_LIVE_NODES: RefCell<FastKeyMap<OracleNodeEntry>> =
        RefCell::new(FastKeyMap::default());
    static ORACLE_NEXT_EPOCH: Cell<u64> = const { Cell::new(0) };
    static ORACLE_SEQ: Cell<u64> = const { Cell::new(0) };
    static ORACLE_LAST_STEP_ID: Cell<i64> = const { Cell::new(0) };
    static ORACLE_LOG_SINK: RefCell<OracleLogSink> = const { RefCell::new(OracleLogSink::Disabled) };
    // Opt-in per-round GC telemetry log (`TALQOR_GC_ROUND_LOG=<path|stderr>`, Phase 5B-2).
    #[cfg(any(feature = "runtime-counters", test))]
    static GC_ROUND_LOG_SEQ: Cell<u64> = const { Cell::new(0) };
    #[cfg(any(feature = "runtime-counters", test))]
    static GC_ROUND_LOG_SINK: RefCell<OracleLogSink> = const { RefCell::new(OracleLogSink::Disabled) };
    static LIVE_CYCLE_CAPABLE_OBJECTS: Cell<usize> = const { Cell::new(0) };
    static TOTAL_CYCLE_CAPABLE_ALLOCS: Cell<u64> = const { Cell::new(0) };
    static BUDGET_CYCLE_ALLOCS_SINCE_GC: Cell<u64> = const { Cell::new(0) };
    static BUDGET_CYCLE_BYTES_SINCE_GC: Cell<u64> = const { Cell::new(0) };
    static SSCC_TOTAL_ALLOC_BYTES_SINCE_GC: Cell<u64> = const { Cell::new(0) };
    static CUMULATIVE_TOTAL_ALLOC_BYTES: Cell<u64> = const { Cell::new(0) };
    static ADAPTIVE_PURPLE_THRESHOLD: Cell<usize> = const { Cell::new(GC_PURPLE_THRESHOLD) };
    static ARC_RELEASE_DEPTH: Cell<u32> = const { Cell::new(0) };
    // Phase 5A Axiom A1 deferred GC gate: forbids GC entry during any composite heap write
    // (spanning mu_1..mu_5), container mutation, clone, or cascade release (`GC_DEFER_DEPTH > 0`
    // or `ARC_RELEASE_DEPTH > 0`), latching `PENDING_GC_KIND` (`Major` dominates `Minor`) and
    // flushing strictly at outermost safe points after `WF(sigma')` restoration.
    static GC_DEFER_DEPTH: Cell<u32> = const { Cell::new(0) };
    static PENDING_GC_KIND: Cell<PendingGcKind> = const { Cell::new(PendingGcKind::None) };
    // Live outer `TAG_OBJECT` roots currently executing an embedded-`InlineStruct` mutating call;
    // re-witnessed into `S_NEW` if a nested GC discards them before a later interior store.
    static INLINE_MUT_PINNED_ROOTS: RefCell<Vec<i64>> = const { RefCell::new(Vec::new()) };
    static IN_GC: Cell<bool> = const { Cell::new(false) };
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum PendingGcKind {
    None = 0,
    Minor = 1,
    Major = 2,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum GcTriggerKind {
    AutoMidRun,
    Explicit,
    ExitCleanup,
}

impl GcTriggerKind {
    #[inline(always)]
    const fn is_midrun(self) -> bool {
        matches!(self, Self::AutoMidRun)
    }

    #[cfg(any(feature = "runtime-counters", test))]
    #[inline(always)]
    const fn as_str(self) -> &'static str {
        match self {
            Self::AutoMidRun => "auto",
            Self::Explicit => "explicit",
            Self::ExitCleanup => "exit",
        }
    }
}

#[inline(always)]
fn record_pending_gc(kind: PendingGcKind) {
    if kind == PendingGcKind::None {
        return;
    }
    let _ = PENDING_GC_KIND.try_with(|p| {
        let cur = p.get();
        if (kind as u8) > (cur as u8) {
            p.set(kind);
        }
    });
}

#[inline(always)]
fn can_run_gc_now() -> bool {
    GC_DEFER_DEPTH.try_with(Cell::get).unwrap_or(1) == 0
        && ARC_RELEASE_DEPTH.try_with(Cell::get).unwrap_or(1) == 0
        && !IN_GC.try_with(Cell::get).unwrap_or(true)
}

#[inline(always)]
fn has_pending_gc() -> bool {
    PENDING_GC_KIND
        .try_with(Cell::get)
        .unwrap_or(PendingGcKind::None)
        != PendingGcKind::None
}

#[cold]
#[inline(never)]
fn flush_pending_gc_slow() -> i64 {
    if !can_run_gc_now() {
        return 0;
    }
    let pending = PENDING_GC_KIND
        .try_with(|p| p.replace(PendingGcKind::None))
        .unwrap_or(PendingGcKind::None);
    if pending == PendingGcKind::None {
        return 0;
    }
    if is_sscc_family_mode(runtime_cycle_collector_mode()) {
        run_sscc_collect_with_trigger(pending == PendingGcKind::Major, GcTriggerKind::AutoMidRun)
    } else {
        run_br_collect_with_trigger(GcTriggerKind::AutoMidRun)
    }
}

#[inline(always)]
fn flush_pending_gc() -> i64 {
    if has_pending_gc() {
        flush_pending_gc_slow()
    } else {
        0
    }
}

#[inline]
fn request_auto_gc(kind: PendingGcKind) {
    if kind == PendingGcKind::None || IN_GC.try_with(Cell::get).unwrap_or(true) {
        return;
    }
    record_pending_gc(kind);
    let _ = flush_pending_gc();
}

/// RAII Axiom A1 safe-point deferral guard for self-contained composite runtime macro-steps
/// (object/list clones, struct boxing/unboxing, multi-slot updates, iterator/task construction).
/// Strictly forbids GC entry while active and flushes `PENDING_GC_KIND` on outermost exit.
struct GcDeferGuard;

impl GcDeferGuard {
    #[inline(always)]
    fn enter() -> Self {
        let _ = GC_DEFER_DEPTH.try_with(|d| d.set(d.get().saturating_add(1)));
        Self
    }
}

impl Drop for GcDeferGuard {
    #[inline(always)]
    fn drop(&mut self) {
        let remaining = GC_DEFER_DEPTH
            .try_with(|d| {
                let next = d.get().saturating_sub(1);
                d.set(next);
                next
            })
            .unwrap_or(1);
        if remaining == 0 {
            let _ = flush_pending_gc();
        }
    }
}

/// RAII Axiom A1 deferral guard for runtime heap-store helpers whose mu_5 witness barrier
/// (`talqor_sscc_record_witness`) executes in compiled codegen *after* the helper returns.
/// When `flush_on_drop == false`, exits without flushing so GC cannot fire between mu_4 and mu_5.
struct GcStoreDeferGuard {
    flush_on_drop: bool,
}

impl GcStoreDeferGuard {
    #[inline(always)]
    fn enter(flush_on_drop: bool) -> Self {
        let _ = GC_DEFER_DEPTH.try_with(|d| d.set(d.get().saturating_add(1)));
        Self { flush_on_drop }
    }

    #[inline(always)]
    fn allow_flush(&mut self) {
        self.flush_on_drop = true;
    }
}

impl Drop for GcStoreDeferGuard {
    #[inline(always)]
    fn drop(&mut self) {
        let remaining = GC_DEFER_DEPTH
            .try_with(|d| {
                let next = d.get().saturating_sub(1);
                d.set(next);
                next
            })
            .unwrap_or(1);
        if remaining == 0 && self.flush_on_drop {
            let _ = flush_pending_gc();
        }
    }
}

#[derive(Clone, Copy)]
struct OracleNodeEntry {
    alloc_epoch: u64,
    oracle_id: Option<i64>,
}

enum OracleLogSink {
    Disabled,
    Stderr,
    File(std::fs::File),
}

#[inline(always)]
pub fn oracle_enabled() -> bool {
    #[cfg(test)]
    {
        TEST_RT_ORACLE_ENABLED.with(Cell::get)
    }
    #[cfg(not(test))]
    {
        RT_ORACLE_ENABLED.load(Ordering::Relaxed)
    }
}

fn oracle_set_enabled(enabled: bool) {
    #[cfg(not(test))]
    RT_ORACLE_ENABLED.store(enabled, Ordering::Relaxed);
    #[cfg(test)]
    TEST_RT_ORACLE_ENABLED.with(|c| c.set(enabled));
    sync_live_cyc_and_finalize_flags();
}

pub fn oracle_configure_log(target: &str) {
    let sink = if target == "stderr" {
        OracleLogSink::Stderr
    } else {
        match std::fs::OpenOptions::new()
            .create(true)
            .write(true)
            .truncate(true)
            .open(target)
        {
            Ok(f) => OracleLogSink::File(f),
            Err(err) => {
                eprintln!("warning: failed to open TALQOR_SSCC_ORACLE_LOG='{}': {}", target, err);
                return;
            }
        }
    };
    let _ = ORACLE_LOG_SINK.try_with(|s| *s.borrow_mut() = sink);
    oracle_set_enabled(true);
}

pub fn oracle_configure_log_from_env() {
    if let Ok(path) = std::env::var("TALQOR_SSCC_ORACLE_LOG") {
        let trimmed = path.trim();
        if !trimmed.is_empty() {
            oracle_configure_log(trimmed);
        }
    }
}

pub fn oracle_reset_and_disable() {
    oracle_set_enabled(false);
    runtime_set_sscc_verify_full_rescan(false);
    gc_round_log_disable();
    let _ = ORACLE_LOG_SINK.try_with(|s| *s.borrow_mut() = OracleLogSink::Disabled);
    let _ = ORACLE_LIVE_NODES.try_with(|m| m.borrow_mut().clear());
    let _ = ORACLE_NEXT_EPOCH.try_with(|c| c.set(0));
    let _ = ORACLE_SEQ.try_with(|c| c.set(0));
    let _ = ORACLE_LAST_STEP_ID.try_with(|c| c.set(0));
    sync_live_cyc_and_finalize_flags();
}

pub fn gc_round_log_configure(target: &str) {
    #[cfg(any(feature = "runtime-counters", test))]
    {
        let sink = if target == "stderr" {
            OracleLogSink::Stderr
        } else {
            match std::fs::OpenOptions::new()
                .create(true)
                .write(true)
                .truncate(true)
                .open(target)
            {
                Ok(f) => OracleLogSink::File(f),
                Err(err) => {
                    eprintln!(
                        "warning: failed to open TALQOR_GC_ROUND_LOG='{}': {}",
                        target, err
                    );
                    return;
                }
            }
        };
        let _ = GC_ROUND_LOG_SINK.try_with(|s| *s.borrow_mut() = sink);
        let _ = GC_ROUND_LOG_SEQ.try_with(|c| c.set(0));
        gc_round_log_set_enabled(true);
    }
    #[cfg(not(any(feature = "runtime-counters", test)))]
    {
        let _ = target;
    }
}

pub fn gc_round_log_configure_from_env() {
    #[cfg(any(feature = "runtime-counters", test))]
    if let Ok(path) = std::env::var("TALQOR_GC_ROUND_LOG") {
        let trimmed = path.trim();
        if !trimmed.is_empty() {
            gc_round_log_configure(trimmed);
        }
    }
}

pub fn gc_round_log_disable() {
    #[cfg(any(feature = "runtime-counters", test))]
    {
        gc_round_log_set_enabled(false);
        let _ = GC_ROUND_LOG_SINK.try_with(|s| *s.borrow_mut() = OracleLogSink::Disabled);
        let _ = GC_ROUND_LOG_SEQ.try_with(|c| c.set(0));
    }
}

#[derive(Clone, Copy, Default)]
struct GcCollectOutcome {
    reclaimed_nodes: i64,
    reclaimed_bytes: u64,
    total_visited: usize,
    nodes_visited: u64,
    edges_visited: u64,
    repeated_node_visits: u64,
    cascade_rounds: u32,
}

#[allow(clippy::too_many_arguments)]
#[inline(always)]
fn gc_round_log_emit(
    kind: &str,
    trigger: GcTriggerKind,
    alloc_idx: u64,
    live_before: usize,
    s_new_before: usize,
    s_old_before: usize,
    s_new_after: usize,
    s_old_after: usize,
    outcome: GcCollectOutcome,
    pause_ns: u64,
    minor_threshold_after: usize,
) {
    #[cfg(any(feature = "runtime-counters", test))]
    {
        if !gc_round_log_enabled() {
            return;
        }
        let seq = GC_ROUND_LOG_SEQ
            .try_with(|c| {
                let next = c.get().saturating_add(1);
                c.set(next);
                next
            })
            .unwrap_or(0);
        let total_alloc_bytes = CUMULATIVE_TOTAL_ALLOC_BYTES
            .try_with(Cell::get)
            .unwrap_or(0);
        let mut line = String::with_capacity(320);
        let _ = write!(
            line,
            "{{\"gc_seq\":{},\"kind\":\"{}\",\"trigger\":\"{}\",\"alloc_idx\":{},\"live_before\":{},\"s_new_before\":{},\"s_old_before\":{},\"s_new_after\":{},\"s_old_after\":{},\"nodes_visited\":{},\"edges_visited\":{},\"repeated_node_visits\":{},\"reclaimed_nodes\":{},\"reclaimed_bytes\":{},\"cascade_rounds\":{},\"pause_ns\":{},\"minor_threshold_after\":{},\"total_alloc_bytes\":{}}}",
            seq,
            kind,
            trigger.as_str(),
            alloc_idx,
            live_before,
            s_new_before,
            s_old_before,
            s_new_after,
            s_old_after,
            outcome.nodes_visited,
            outcome.edges_visited,
            outcome.repeated_node_visits,
            outcome.reclaimed_nodes,
            outcome.reclaimed_bytes,
            outcome.cascade_rounds,
            pause_ns,
            minor_threshold_after,
            total_alloc_bytes,
        );
        let _ = GC_ROUND_LOG_SINK.try_with(|s| {
            use std::io::Write as _;
            match &mut *s.borrow_mut() {
                OracleLogSink::Disabled => {}
                OracleLogSink::Stderr => {
                    eprintln!("{}", line);
                }
                OracleLogSink::File(f) => {
                    let _ = writeln!(f, "{}", line);
                    let _ = f.flush();
                }
            }
        });
    }
    #[cfg(not(any(feature = "runtime-counters", test)))]
    {
        let _ = (
            kind,
            trigger,
            alloc_idx,
            live_before,
            s_new_before,
            s_old_before,
            s_new_after,
            s_old_after,
            outcome,
            pause_ns,
            minor_threshold_after,
        );
    }
}

#[inline(always)]
fn oracle_note_node_alloc(tag: i64, ptr: usize) {
    if !oracle_enabled() || ptr == 0 {
        return;
    }
    let _ = ORACLE_NEXT_EPOCH.try_with(|ep_cell| {
        let ep = ep_cell.get().saturating_add(1);
        ep_cell.set(ep);
        let _ = ORACLE_LIVE_NODES.try_with(|map| {
            map.borrow_mut().insert(
                (tag, ptr),
                OracleNodeEntry {
                    alloc_epoch: ep,
                    oracle_id: None,
                },
            );
        });
    });
}

#[inline(always)]
fn oracle_note_node_freed(key: (i64, usize)) {
    if !oracle_enabled() {
        return;
    }
    let _ = ORACLE_LIVE_NODES.try_with(|map| {
        map.borrow_mut().remove(&key);
    });
}

#[inline(always)]
unsafe fn note_cascade_surviving_dec(tag: i64, ptr: i64) {
    if !TRACKING_CASCADE_RELEASES.try_with(Cell::get).unwrap_or(false) {
        return;
    }
    if is_cycle_capable_node(tag, ptr) {
        let _ = DIRTY_CASCADE_SEEDS.try_with(|s| {
            s.borrow_mut().insert((tag, ptr as usize));
        });
    }
}

#[inline(always)]
fn note_cascade_node_freed(key: (i64, usize)) {
    if !TRACKING_CASCADE_RELEASES.try_with(Cell::get).unwrap_or(false) {
        return;
    }
    let _ = DIRTY_CASCADE_SEEDS.try_with(|s| {
        s.borrow_mut().remove(&key);
    });
}

#[inline(always)]
unsafe fn is_node_in_old_fast(tag: i64, ptr: usize) -> bool {
    #[cfg(not(feature = "legacy-gc-buffer"))]
    {
        (get_node_gc_buf_slot(tag, ptr) & GC_BUF_SLOT_OLD_BIT) != 0
    }
    #[cfg(feature = "legacy-gc-buffer")]
    {
        SSCC_STATE
            .try_with(|s| s.borrow().s_old.contains((tag, ptr)))
            .unwrap_or(false)
    }
}

unsafe fn oracle_hdr_in_old(tag: i64, ptr: usize) -> bool {
    match tag {
        #[cfg(not(feature = "legacy-gc-buffer"))]
        TAG_OBJECT => {
            ((*(ptr as *const TalqorObjectHeader)).gc_buf_slot & GC_BUF_SLOT_OLD_BIT) != 0
        }
        TAG_LIST => ((*(ptr as *const TalqorList)).flags & LIST_FLAG_IN_OLD_WITNESS) != 0,
        TAG_TUPLE => ((*(ptr as *const TalqorTuple)).gc_flags & GC_FLAG_IN_OLD) != 0,
        TAG_DICT => ((*(ptr as *const TalqorDict)).gc_flags & GC_FLAG_IN_OLD) != 0,
        TAG_CLOSURE => ((*(ptr as *const TalqorClosure)).gc_flags & GC_FLAG_IN_OLD) != 0,
        TAG_ITERATOR => ((*(ptr as *const TalqorIterator)).gc_flags & GC_FLAG_IN_OLD) != 0,
        TAG_TASK => ((*(ptr as *const TalqorTask)).gc_flags & GC_FLAG_IN_OLD) != 0,
        _ => false,
    }
}

/// Build one JSONL snapshot of live cycle-capable nodes, strong multigraph edges, and `S_new`/`S_old`.
pub fn oracle_snapshot_json(event: &str, step_id: i64) -> String {
    let seq = ORACLE_SEQ
        .try_with(|c| {
            let next = c.get().saturating_add(1);
            c.set(next);
            next
        })
        .unwrap_or(0);
    let (s_new_vec, s_old_vec): (Vec<(i64, usize)>, Vec<(i64, usize)>) = SSCC_STATE
        .try_with(|s| {
            let st = s.borrow();
            (st.s_new.as_slice().to_vec(), st.s_old.as_slice().to_vec())
        })
        .unwrap_or_default();
    let s_new_set: SsccKeySet = s_new_vec.iter().copied().collect();
    let s_old_set: SsccKeySet = s_old_vec.iter().copied().collect();

    let mut nodes: Vec<((i64, usize), OracleNodeEntry)> = ORACLE_LIVE_NODES
        .try_with(|m| m.borrow().iter().map(|(&k, &v)| (k, v)).collect())
        .unwrap_or_default();
    nodes.sort_unstable_by_key(|&((t, p), _)| (t, p));

    let mut out = String::with_capacity(256 + nodes.len() * 128);
    let _ = write!(
        out,
        "{{\"seq\":{},\"event\":\"{}\",\"step_id\":{},\"nodes\":[",
        seq, event, step_id
    );
    let mut edges_buf: Vec<(i64, usize)> = Vec::new();
    for (idx, ((tag, ptr), entry)) in nodes.into_iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        let (rc, cyc, hdr_buf, hdr_old_raw, hdr_comp, type_id) = unsafe {
            let rc = current_strong_ref_count(tag, ptr);
            let cyc = is_cycle_capable_node(tag, ptr as i64);
            let hb = is_node_gc_buffered(tag, ptr as i64);
            let ho = oracle_hdr_in_old(tag, ptr);
            let hc = is_node_in_compressed_scc(tag, ptr as i64);
            let tid = if tag == TAG_OBJECT {
                i64::from((*(ptr as *const TalqorObjectHeader)).type_id)
            } else {
                -tag
            };
            edges_buf.clear();
            for_each_strong_cycle_edge(tag, ptr, |dt, dp| edges_buf.push((dt, dp)));
            (rc, cyc, hb, ho, hc, tid)
        };
        let in_new = s_new_set.contains(&(tag, ptr));
        let in_old = s_old_set.contains(&(tag, ptr));
        #[cfg(not(feature = "legacy-gc-buffer"))]
        let hdr_old = hdr_old_raw;
        #[cfg(feature = "legacy-gc-buffer")]
        let hdr_old = if tag == TAG_OBJECT { in_old } else { hdr_old_raw };
        let _ = write!(
            out,
            "{{\"tag\":{},\"ptr\":{},\"epoch\":{},\"oid\":",
            tag, ptr, entry.alloc_epoch
        );
        match entry.oracle_id {
            Some(oid) => {
                let _ = write!(out, "{}", oid);
            }
            None => out.push_str("null"),
        }
        let _ = write!(
            out,
            ",\"type_id\":{},\"cycle_capable\":{},\"rc\":{},\"in_new\":{},\"in_old\":{},\"in_comp\":{},\"hdr_buf\":{},\"hdr_old\":{},\"hdr_comp\":{},\"edges\":[",
            type_id, cyc, rc, in_new, in_old, hdr_comp, hdr_buf, hdr_old, hdr_comp
        );
        for (ei, &(dt, dp)) in edges_buf.iter().enumerate() {
            if ei > 0 {
                out.push(',');
            }
            let _ = write!(out, "[{},{}]", dt, dp);
        }
        out.push_str("]}");
    }
    out.push_str("],\"s_new\":[");
    for (i, &(t, p)) in s_new_vec.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "[{},{}]", t, p);
    }
    out.push_str("],\"s_old\":[");
    for (i, &(t, p)) in s_old_vec.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "[{},{}]", t, p);
    }
    out.push_str("]}");
    out
}

fn oracle_emit_snapshot(event: &str, step_id: i64) {
    if !oracle_enabled() {
        return;
    }
    let line = oracle_snapshot_json(event, step_id);
    let _ = ORACLE_LOG_SINK.try_with(|s| {
        use std::io::Write as _;
        match &mut *s.borrow_mut() {
            OracleLogSink::Disabled => {}
            OracleLogSink::Stderr => {
                eprintln!("{}", line);
            }
            OracleLogSink::File(f) => {
                let _ = writeln!(f, "{}", line);
                let _ = f.flush();
            }
        }
    });
}

/// Bind a user-level abstract `oracle_id` to a live heap `TAG_OBJECT` pointer (no-op unless enabled).
#[no_mangle]
pub extern "C" fn talqor_sscc_oracle_bind(obj_ptr: i64, oracle_id: i64) {
    if !oracle_enabled() || obj_ptr == 0 {
        return;
    }
    let _ = ORACLE_LIVE_NODES.try_with(|m| {
        let mut guard = m.borrow_mut();
        if let Some(entry) = guard.get_mut(&(TAG_OBJECT, obj_ptr as usize)) {
            entry.oracle_id = Some(oracle_id);
        }
    });
}

/// Emit a synchronous Shadow Graph Oracle JSONL snapshot tagged with `step_id` (no-op unless enabled).
#[no_mangle]
pub extern "C" fn talqor_sscc_oracle_snapshot(step_id: i64) {
    if !oracle_enabled() {
        return;
    }
    let _ = ORACLE_LAST_STEP_ID.try_with(|c| c.set(step_id));
    oracle_emit_snapshot("step", step_id);
}

// ---------------------------------------------------------------------------
// Phase Fix-5A: Live Cycle-Capable Registry, Pause Logs (Exp 3),
// Same-Snapshot Decomposition (Exp 1), Two-Hazard Shadow Accounting (Exp 4),
// and Non-Aborting Full-Rescan Report JSON.
// ---------------------------------------------------------------------------

struct PauseLogState {
    output_path: Option<String>,
    proc_start: Option<Instant>,
    collection_pauses_ns: Vec<u64>,
    minor_pauses_ns: Vec<u64>,
    major_pauses_ns: Vec<u64>,
    exit_cleanup_pauses_ns: Vec<u64>,
    mutator_cascade_pauses_ns: Vec<u64>,
    gc_internal_cascade_ns: Vec<u64>,
    narrow_outdeg_candidates_checked: u64,
    narrow_outdeg_edges_inspected: u64,
    narrow_outdeg_kept: u64,
    narrow_outdeg_filter_ns: u64,
}

impl Default for PauseLogState {
    fn default() -> Self {
        Self {
            output_path: None,
            proc_start: None,
            collection_pauses_ns: Vec::new(),
            minor_pauses_ns: Vec::new(),
            major_pauses_ns: Vec::new(),
            exit_cleanup_pauses_ns: Vec::new(),
            mutator_cascade_pauses_ns: Vec::new(),
            gc_internal_cascade_ns: Vec::new(),
            narrow_outdeg_candidates_checked: 0,
            narrow_outdeg_edges_inspected: 0,
            narrow_outdeg_kept: 0,
            narrow_outdeg_filter_ns: 0,
        }
    }
}

struct SnapshotDecompRecord {
    snapshot_idx: u64,
    c_count: usize,
    z_count: usize,
    q_count: usize,
    u_unreach_count: usize,
    m_min_count: usize,
    reclaimed_sets_identical: bool,
    base: OfflinePolicySimResult,
    dfs_fvs: OfflinePolicySimResult,
    dfs_fvs_offline: OfflinePolicySimResult,
    alloc_reg_wc: OfflinePolicySimResult,
}

#[derive(Default)]
struct SnapshotDecompState {
    output_path: Option<String>,
    fvs_s_new: SsccKeySet,
    fvs_s_old: SsccKeySet,
    snapshots: Vec<SnapshotDecompRecord>,
}

#[derive(Default)]
struct HazardShadowState {
    output_path: Option<String>,
    site_flags: Vec<u64>,
    w_shadow_rc1: SsccKeySet,
    w_shadow_noself: SsccKeySet,
    rc1_newly_hit_sites: HashSet<u32>,
    rc1_newly_hit_dyn: u64,
    rc1_closes_cycle_sites: HashSet<u32>,
    rc1_closes_cycle_dyn: u64,
    rc1_site_closed_nodes: FastKeyMap<Vec<u32>>,
    rc1_seen_missed_cycles: HashSet<Vec<(i64, usize, u64)>>,
    rc1_missed_witness_cycles: u64,
    rc1_missed_witness_sites: HashSet<u32>,
    noself_newly_hit_sites: HashSet<u32>,
    noself_newly_hit_dyn: u64,
    noself_closes_cycle_sites: HashSet<u32>,
    noself_closes_cycle_dyn: u64,
    noself_site_closed_nodes: FastKeyMap<Vec<u32>>,
    noself_seen_missed_cycles: HashSet<Vec<(i64, usize, u64)>>,
    noself_missed_witness_cycles: u64,
    noself_missed_witness_sites: HashSet<u32>,
}

#[derive(Default)]
struct VerifyRescanCheckRecord {
    check_idx: u64,
    leaked_unreachable_cyc_objects: usize,
    dangling_witnesses: usize,
    underflow_nodes: usize,
    nodes_visited: usize,
    live_count: usize,
    s_new_len: usize,
    s_old_len: usize,
    alloc_reg_missing_from_w: usize,
    alloc_reg_extra_in_w: usize,
    alloc_reg_overlap: usize,
}

#[derive(Default)]
struct VerifyRescanReportState {
    output_path: Option<String>,
    checks: Vec<VerifyRescanCheckRecord>,
    max_leaked_unreachable_cyc_objects: usize,
    final_leaked_unreachable_cyc_objects: usize,
    total_dangling_witnesses: usize,
    total_underflow_nodes: usize,
    total_alloc_reg_missing_from_w: usize,
    total_alloc_reg_extra_in_w: usize,
    total_alloc_reg_overlap: usize,
}

thread_local! {
    static LIVE_CYC_NODES: RefCell<FastKeyMap<u64>> = RefCell::new(FastKeyMap::default());
    static LIVE_CYC_NEXT_EPOCH: Cell<u64> = const { Cell::new(0) };
    static PAUSE_LOG_STATE: RefCell<PauseLogState> = RefCell::new(PauseLogState::default());
    static SNAPSHOT_DECOMP_STATE: RefCell<SnapshotDecompState> =
        RefCell::new(SnapshotDecompState::default());
    static HAZARD_SHADOW_STATE: RefCell<HazardShadowState> =
        RefCell::new(HazardShadowState::default());
    static VERIFY_RESCAN_REPORT_STATE: RefCell<VerifyRescanReportState> =
        RefCell::new(VerifyRescanReportState::default());
    static RT_FINALIZED: Cell<bool> = const { Cell::new(false) };
}

#[inline(always)]
fn live_cyc_note_node_alloc(tag: i64, ptr: usize) {
    if !live_cyc_tracking_enabled() || ptr == 0 {
        return;
    }
    let _ = LIVE_CYC_NODES.try_with(|map| {
        let mut guard = map.borrow_mut();
        guard.entry((tag, ptr)).or_insert_with(|| {
            LIVE_CYC_NEXT_EPOCH
                .try_with(|ep| {
                    let next = ep.get().saturating_add(1);
                    ep.set(next);
                    next
                })
                .unwrap_or(1)
        });
    });
}

#[inline(always)]
fn live_cyc_note_node_freed(key: (i64, usize)) {
    if !live_cyc_tracking_enabled() {
        return;
    }
    let _ = LIVE_CYC_NODES.try_with(|map| {
        map.borrow_mut().remove(&key);
    });
    if snapshot_decomp_enabled() {
        let _ = SNAPSHOT_DECOMP_STATE.try_with(|st| {
            let mut guard = st.borrow_mut();
            guard.fvs_s_new.remove(&key);
            guard.fvs_s_old.remove(&key);
        });
    }
    if hazard_shadow_enabled() {
        let _ = HAZARD_SHADOW_STATE.try_with(|st| {
            let mut guard = st.borrow_mut();
            guard.w_shadow_rc1.remove(&key);
            guard.w_shadow_noself.remove(&key);
            guard.rc1_site_closed_nodes.remove(&key);
            guard.noself_site_closed_nodes.remove(&key);
        });
    }
}

/// Visit every strong outgoing ARC edge `(child_tag, child_ptr)` of a live heap node
/// (including non-`C` acyclic `TAG_OBJECT` bridges needed for exact multi-round cascade simulation).
unsafe fn for_each_strong_arc_edge(tag: i64, ptr: usize, mut visit: impl FnMut(i64, usize)) {
    match tag {
        TAG_OBJECT => {
            let header = &*(ptr as *const TalqorObjectHeader);
            let meta_ptr = header_meta_ptr(header.vtable_ptr);
            if meta_ptr.is_null() {
                return;
            }
            let meta = &*meta_ptr;
            let num_slots = meta.num_slots.max(0) as usize;
            let flags = meta.flags;
            if (flags & META_HAS_DYNAMIC_TAGS) != 0 {
                let vals = obj_slots_ptr(ptr as i64);
                let tags = vals.add(num_slots);
                for i in 0..num_slots {
                    let v = *vals.add(i);
                    if v != 0 {
                        let t = *tags.add(i);
                        if t != TAG_WEAK && is_arc_tag(t) {
                            visit(t, v as usize);
                        }
                    }
                }
            } else if (flags & META_NO_ARC_SLOTS) == 0 {
                let vals = obj_slots_ptr(ptr as i64);
                let static_tags = meta_static_tags_ptr(meta_ptr);
                let mut i = 0;
                while i < num_slots {
                    let st = *static_tags.add(i);
                    let v = *vals.add(i);
                    if st == SLOT_TAG_DYNAMIC_PAYLOAD {
                        if v != 0 && i + 1 < num_slots {
                            let rt_tag = *vals.add(i + 1);
                            if rt_tag != TAG_WEAK && is_arc_tag(rt_tag) {
                                visit(rt_tag, v as usize);
                            }
                        }
                        i += 2;
                        continue;
                    } else if st != TAG_WEAK && v != 0 && is_arc_tag(st) {
                        visit(st, v as usize);
                    }
                    i += 1;
                }
            }
        }
        TAG_LIST => {
            let list = &*(ptr as *const TalqorList);
            let len = (list.len.max(0) as usize).min(list.cap.max(0) as usize);
            if list.has_tags() {
                for i in 0..len {
                    let ev = *list.data_ptr.add(i);
                    let et = *list_tags_ptr(list).add(i) as i64;
                    if ev != 0 && et != TAG_WEAK && is_arc_tag(et) {
                        visit(et, ev as usize);
                    }
                }
            } else if is_arc_tag(list.elem_tag) && list.elem_tag != TAG_WEAK {
                let et = list.elem_tag;
                for i in 0..len {
                    let ev = *list.data_ptr.add(i);
                    if ev != 0 {
                        visit(et, ev as usize);
                    }
                }
            }
        }
        TAG_TUPLE => {
            let tup = &*(ptr as *const TalqorTuple);
            for (&et, &ev) in tup.tags.iter().zip(&tup.data) {
                if ev != 0 && et != TAG_WEAK && is_arc_tag(et) {
                    visit(et, ev as usize);
                }
            }
        }
        TAG_DICT => {
            let dict = &*(ptr as *const TalqorDict);
            for (&vt, &vv) in dict.value_tags.iter().zip(&dict.value_data) {
                if vv != 0 && vt != TAG_WEAK && is_arc_tag(vt) {
                    visit(vt, vv as usize);
                }
            }
        }
        TAG_CLOSURE => {
            let closure = &*(ptr as *const TalqorClosure);
            for (&ct, &cv) in closure.capture_tags.iter().zip(&closure.captures) {
                if cv != 0 && ct != TAG_WEAK && is_arc_tag(ct) {
                    visit(ct, cv as usize);
                }
            }
        }
        TAG_ITERATOR => {
            let iter = &*(ptr as *const TalqorIterator);
            if iter.list_ptr != 0 {
                visit(TAG_LIST, iter.list_ptr as usize);
            }
        }
        TAG_TASK => {
            let task = &*(ptr as *const TalqorTask);
            if task.result_val != 0 && task.result_tag != TAG_WEAK && is_arc_tag(task.result_tag) {
                visit(task.result_tag, task.result_val as usize);
            }
            if task.error_val != 0 && task.error_tag != TAG_WEAK && is_arc_tag(task.error_tag) {
                visit(task.error_tag, task.error_val as usize);
            }
            for (&st, &sv) in task.local_ptr_tags.iter().zip(&task.local_ptr_values) {
                if sv != 0 && st != TAG_WEAK && is_arc_tag(st) {
                    visit(st, sv as usize);
                }
            }
            if task.awaiting != 0 {
                visit(TAG_TASK, task.awaiting as usize);
            }
        }
        _ => {}
    }
}

/// Snapshot the entire live cycle-capable subgraph `G[C]` plus reachable acyclic bridge objects
/// without modifying any heap object, refcount, or witness buffer.
fn build_frozen_cycle_graph_from_live_heap() -> FrozenCycleGraph {
    let mut raw_nodes: Vec<(i64, usize)> = LIVE_CYC_NODES
        .try_with(|m| m.borrow().keys().copied().collect())
        .unwrap_or_default();
    raw_nodes.sort_unstable();

    let mut nodes: Vec<(i64, usize)> = Vec::with_capacity(raw_nodes.len());
    let mut node_to_id: SsccKeyMap<u32> =
        SsccKeyMap::with_capacity_and_hasher(raw_nodes.len(), BuildHasherDefault::default());
    let mut rc: Vec<i64> = Vec::with_capacity(raw_nodes.len());

    for k in raw_nodes {
        let cur_rc = unsafe { current_strong_ref_count(k.0, k.1) };
        if cur_rc > 0 && unsafe { is_cycle_capable_node(k.0, k.1 as i64) } {
            let id = nodes.len() as u32;
            nodes.push(k);
            node_to_id.insert(k, id);
            rc.push(cur_rc);
        }
    }

    let n = nodes.len();
    let mut offsets: Vec<u32> = Vec::with_capacity(n + 1);
    let mut edges: Vec<u32> = Vec::with_capacity(n * 2);
    let mut ext_nodes: Vec<(i64, usize)> = Vec::new();
    let mut ext_rc: Vec<i64> = Vec::new();
    let mut ext_node_to_id: SsccKeyMap<u32> = SsccKeyMap::default();
    let mut ext_offsets_from_c: Vec<u32> = Vec::with_capacity(n + 1);
    let mut ext_edges_from_c: Vec<u32> = Vec::new();

    for &(tag, ptr) in &nodes {
        offsets.push(edges.len() as u32);
        ext_offsets_from_c.push(ext_edges_from_c.len() as u32);
        unsafe {
            for_each_strong_arc_edge(tag, ptr, |wt, wp| {
                let target_key = (wt, wp);
                if let Some(&vid) = node_to_id.get(&target_key) {
                    edges.push(vid);
                } else if wt == TAG_OBJECT && !is_cycle_capable_node(wt, wp as i64) {
                    let erc = current_strong_ref_count(wt, wp);
                    if erc > 0 {
                        let eid = *ext_node_to_id.entry(target_key).or_insert_with(|| {
                            let id = ext_nodes.len() as u32;
                            ext_nodes.push(target_key);
                            ext_rc.push(erc);
                            id
                        });
                        ext_edges_from_c.push(eid);
                    }
                }
            });
        }
    }
    offsets.push(edges.len() as u32);
    ext_offsets_from_c.push(ext_edges_from_c.len() as u32);

    let mut ext_out_offsets: Vec<u32> = Vec::new();
    let mut ext_out_targets: Vec<(bool, u32)> = Vec::new();
    let mut ext_cursor = 0usize;
    while ext_cursor < ext_nodes.len() {
        ext_out_offsets.push(ext_out_targets.len() as u32);
        let (et, ep) = ext_nodes[ext_cursor];
        unsafe {
            for_each_strong_arc_edge(et, ep, |wt, wp| {
                let target_key = (wt, wp);
                if let Some(&vid) = node_to_id.get(&target_key) {
                    ext_out_targets.push((true, vid));
                } else if wt == TAG_OBJECT && !is_cycle_capable_node(wt, wp as i64) {
                    let erc = current_strong_ref_count(wt, wp);
                    if erc > 0 {
                        let eid = *ext_node_to_id.entry(target_key).or_insert_with(|| {
                            let id = ext_nodes.len() as u32;
                            ext_nodes.push(target_key);
                            ext_rc.push(erc);
                            id
                        });
                        ext_out_targets.push((false, eid));
                    }
                }
            });
        }
        ext_cursor += 1;
    }
    ext_out_offsets.push(ext_out_targets.len() as u32);

    FrozenCycleGraph {
        nodes,
        node_to_id,
        rc,
        offsets,
        edges,
        ext_nodes,
        ext_rc,
        ext_offsets_from_c,
        ext_edges_from_c,
        ext_out_offsets,
        ext_out_targets,
    }
}

fn write_json_file_atomic(path: &str, content: &str, label: &str) {
    let p = Path::new(path);
    if let Some(parent) = p.parent() {
        if !parent.as_os_str().is_empty() {
            let _ = std::fs::create_dir_all(parent);
        }
    }
    if let Err(err) = std::fs::write(p, content.as_bytes()) {
        eprintln!("warning: failed to write {} '{}': {}", label, path, err);
    }
}

fn write_u64_slice_json(out: &mut String, vals: &[u64]) {
    out.push('[');
    for (i, &v) in vals.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "{}", v);
    }
    out.push(']');
}

fn write_pause_stats_json(out: &mut String, stats: PauseDistributionStats) {
    let _ = write!(
        out,
        "{{\"count\":{},\"total_ns\":{},\"min_ns\":{},\"median_ns\":{},\"p95_ns\":{},\"p99_ns\":{},\"max_ns\":{}}}",
        stats.count,
        stats.total_ns,
        stats.min_ns,
        stats.median_ns,
        stats.p95_ns,
        stats.p99_ns,
        stats.max_ns,
    );
}

#[inline]
fn pause_log_record_collection(ns: u64, is_major: bool, is_exit_cleanup: bool) {
    let _ = PAUSE_LOG_STATE.try_with(|st| {
        let mut guard = st.borrow_mut();
        if is_exit_cleanup {
            guard.exit_cleanup_pauses_ns.push(ns);
        } else {
            guard.collection_pauses_ns.push(ns);
            if is_major {
                guard.major_pauses_ns.push(ns);
            } else {
                guard.minor_pauses_ns.push(ns);
            }
        }
    });
}

#[inline]
fn pause_log_record_cascade_release(ns: u64, in_gc: bool) {
    let _ = PAUSE_LOG_STATE.try_with(|st| {
        let mut guard = st.borrow_mut();
        if in_gc {
            guard.gc_internal_cascade_ns.push(ns);
        } else {
            guard.mutator_cascade_pauses_ns.push(ns);
        }
    });
}

#[inline]
fn record_narrow_outdeg_filter_stats(
    checked: u64,
    edges_inspected: u64,
    kept: u64,
    filter_ns: u64,
) {
    if runtime_counters_enabled() {
        counter_add(&NARROW_OUTDEG_CANDIDATES_CHECKED, checked);
        counter_add(&NARROW_OUTDEG_EDGES_INSPECTED, edges_inspected);
        counter_add(&NARROW_OUTDEG_KEPT, kept);
        counter_add(&NARROW_OUTDEG_FILTER_NS, filter_ns);
    }
    if pause_log_enabled() {
        let _ = PAUSE_LOG_STATE.try_with(|st| {
            let mut guard = st.borrow_mut();
            guard.narrow_outdeg_candidates_checked = guard
                .narrow_outdeg_candidates_checked
                .saturating_add(checked);
            guard.narrow_outdeg_edges_inspected = guard
                .narrow_outdeg_edges_inspected
                .saturating_add(edges_inspected);
            guard.narrow_outdeg_kept = guard.narrow_outdeg_kept.saturating_add(kept);
            guard.narrow_outdeg_filter_ns =
                guard.narrow_outdeg_filter_ns.saturating_add(filter_ns);
        });
    }
}

fn pause_log_write_json() {
    let _ = PAUSE_LOG_STATE.try_with(|st| {
        let guard = st.borrow();
        let Some(ref path) = guard.output_path else {
            return;
        };
        let collection_stats = compute_pause_distribution_stats(&guard.collection_pauses_ns);
        let minor_stats = compute_pause_distribution_stats(&guard.minor_pauses_ns);
        let major_stats = compute_pause_distribution_stats(&guard.major_pauses_ns);
        let exit_stats = compute_pause_distribution_stats(&guard.exit_cleanup_pauses_ns);
        let mutator_cascade_stats =
            compute_pause_distribution_stats(&guard.mutator_cascade_pauses_ns);
        let gc_internal_stats = compute_pause_distribution_stats(&guard.gc_internal_cascade_ns);
        let total_non_overlapping_pause_ns = collection_stats
            .total_ns
            .saturating_add(mutator_cascade_stats.total_ns);
        let total_all_non_overlapping_incl_exit_ns = total_non_overlapping_pause_ns
            .saturating_add(exit_stats.total_ns);
        let raw_wall = guard
            .proc_start
            .map(elapsed_ns_u64)
            .unwrap_or(total_all_non_overlapping_incl_exit_ns);
        let total_proc_wall_ns = raw_wall.max(total_all_non_overlapping_incl_exit_ns);

        let mut out = String::with_capacity(2048);
        out.push_str("{\"schema_version\":\"talqor-pause-log-v1\"");
        let _ = write!(
            out,
            ",\"cycle_collector_mode\":{},\"total_proc_wall_ns\":{},\"total_non_overlapping_pause_ns\":{},\"total_all_non_overlapping_incl_exit_ns\":{},\"gc_internal_cascade_is_subphase_of_collection\":true",
            runtime_cycle_collector_mode(),
            total_proc_wall_ns,
            total_non_overlapping_pause_ns,
            total_all_non_overlapping_incl_exit_ns,
        );
        out.push_str(",\"collection_pauses_ns\":");
        write_u64_slice_json(&mut out, &guard.collection_pauses_ns);
        out.push_str(",\"minor_pauses_ns\":");
        write_u64_slice_json(&mut out, &guard.minor_pauses_ns);
        out.push_str(",\"major_pauses_ns\":");
        write_u64_slice_json(&mut out, &guard.major_pauses_ns);
        out.push_str(",\"exit_cleanup_pauses_ns\":");
        write_u64_slice_json(&mut out, &guard.exit_cleanup_pauses_ns);
        out.push_str(",\"mutator_cascade_pauses_ns\":");
        write_u64_slice_json(&mut out, &guard.mutator_cascade_pauses_ns);
        out.push_str(",\"gc_internal_cascade_ns\":");
        write_u64_slice_json(&mut out, &guard.gc_internal_cascade_ns);
        out.push_str(",\"stats\":{\"collection\":");
        write_pause_stats_json(&mut out, collection_stats);
        out.push_str(",\"minor\":");
        write_pause_stats_json(&mut out, minor_stats);
        out.push_str(",\"major\":");
        write_pause_stats_json(&mut out, major_stats);
        out.push_str(",\"exit_cleanup\":");
        write_pause_stats_json(&mut out, exit_stats);
        out.push_str(",\"mutator_cascade\":");
        write_pause_stats_json(&mut out, mutator_cascade_stats);
        out.push_str(",\"gc_internal_cascade\":");
        write_pause_stats_json(&mut out, gc_internal_stats);
        let _ = write!(
            out,
            "}},\"narrow_outdeg_candidates_checked\":{},\"narrow_outdeg_edges_inspected\":{},\"narrow_outdeg_kept\":{},\"narrow_outdeg_filter_ns\":{}}}\n",
            guard.narrow_outdeg_candidates_checked,
            guard.narrow_outdeg_edges_inspected,
            guard.narrow_outdeg_kept,
            guard.narrow_outdeg_filter_ns,
        );
        write_json_file_atomic(path, &out, "TALQOR_PAUSE_LOG_JSON");
    });
}

#[inline]
fn snapshot_decomp_note_barrier_witness(key: (i64, usize)) {
    let _ = SNAPSHOT_DECOMP_STATE.try_with(|st| {
        let mut guard = st.borrow_mut();
        if !guard.fvs_s_old.contains(&key) {
            guard.fvs_s_new.insert(key);
        }
    });
}

fn snapshot_decomp_simulate_minor_step() {
    let seeds: Vec<(i64, usize)> = SNAPSHOT_DECOMP_STATE
        .try_with(|st| st.borrow_mut().fvs_s_new.drain().collect())
        .unwrap_or_default();
    if seeds.is_empty() {
        return;
    }
    let mut csr = build_gc_subgraph_csr(&seeds, &[], false);
    if csr.is_empty() {
        return;
    }
    let (live_count, _, _) = rescue_black_csr(&mut csr, false);
    if live_count > 0 {
        let cls = classify_live_sccs_csr(&csr, false, false, false, None);
        let _ = SNAPSHOT_DECOMP_STATE.try_with(|st| {
            let mut guard = st.borrow_mut();
            for &w in &cls.promote_to_old {
                guard.fvs_s_old.insert(w);
            }
        });
    }
}

fn run_snapshot_decomp_at_major_safepoint() {
    let g = build_frozen_cycle_graph_from_live_heap();
    let core = analyze_frozen_cycle_graph(&g);

    let mut base_seeds: Vec<u32> = Vec::new();
    let _ = SSCC_STATE.try_with(|s| {
        let st = s.borrow();
        for &k in st.s_new.as_slice().iter().chain(st.s_old.as_slice().iter()) {
            if let Some(&id) = g.node_to_id.get(&k) {
                base_seeds.push(id);
            }
        }
    });
    let mut fvs_seeds: Vec<u32> = Vec::new();
    let _ = SNAPSHOT_DECOMP_STATE.try_with(|st| {
        let guard = st.borrow();
        for &k in guard.fvs_s_new.iter().chain(guard.fvs_s_old.iter()) {
            if let Some(&id) = g.node_to_id.get(&k) {
                fvs_seeds.push(id);
            }
        }
    });
    let wc_seeds: Vec<u32> = (0..g.len() as u32).collect();

    let sim_base = simulate_offline_major_gc(&g, &core, &base_seeds, OfflinePolicyKind::Base);
    let sim_fvs = simulate_offline_major_gc(&g, &core, &fvs_seeds, OfflinePolicyKind::DfsFvs);
    let sim_fvs_off = simulate_offline_major_gc(
        &g,
        &core,
        &core.dfs_fvs_offline_ids,
        OfflinePolicyKind::DfsFvs,
    );
    let sim_wc = simulate_offline_major_gc(&g, &core, &wc_seeds, OfflinePolicyKind::AllocRegWc);

    // Empirically assert the First-Round Scan Lower-Bound Lemma on every valid DFVS policy.
    for (name, sim) in [
        ("base", &sim_base),
        ("dfs_fvs", &sim_fvs),
        ("dfs_fvs_offline", &sim_fvs_off),
        ("alloc_reg_wc", &sim_wc),
    ] {
        if sim.is_valid_dfvs {
            assert_eq!(
                sim.m_in_q, core.q_count,
                "First-Round Scan Lower-Bound Lemma violated for policy={} (|M_in_Q|={} != |Q|={})",
                name, sim.m_in_q, core.q_count
            );
        }
        assert_eq!(
            sim.m_out_q == 0,
            sim.w_out_q == 0,
            "Off-Q equivalence violated for policy={} (|M_out_Q|={}, |W_out_Q|={})",
            name,
            sim.m_out_q,
            sim.w_out_q
        );
    }

    let reclaimed_sets_identical = sim_base.reclaimed_ids == sim_fvs.reclaimed_ids
        && sim_base.reclaimed_ids == sim_fvs_off.reclaimed_ids
        && sim_base.reclaimed_ids == sim_wc.reclaimed_ids;

    let _ = SNAPSHOT_DECOMP_STATE.try_with(|st| {
        let mut guard = st.borrow_mut();
        guard.fvs_s_new.clear();
        guard.fvs_s_old = sim_fvs.surviving_witness_keys.iter().copied().collect();
        let idx = guard.snapshots.len() as u64;
        guard.snapshots.push(SnapshotDecompRecord {
            snapshot_idx: idx,
            c_count: g.len(),
            z_count: core.z_count,
            q_count: core.q_count,
            u_unreach_count: core.u_unreach_count,
            m_min_count: core.m_min_count,
            reclaimed_sets_identical,
            base: sim_base,
            dfs_fvs: sim_fvs,
            dfs_fvs_offline: sim_fvs_off,
            alloc_reg_wc: sim_wc,
        });
    });
}

fn write_offline_policy_json(out: &mut String, sim: &OfflinePolicySimResult) {
    let _ = write!(
        out,
        "{{\"w_total\":{},\"w_in_q\":{},\"w_out_q\":{},\"is_valid_dfvs\":{},\"m_total\":{},\"m_in_q\":{},\"m_out_q\":{},\"edges_total\":{},\"edges_in_q\":{},\"edges_out_q\":{},\"phase1_bfs_trial_ns\":{},\"phase2_rescue_ns\":{},\"phase3_reclaim_cascade_ns\":{},\"phase4_survivor_ns\":{},\"total_rounds\":{},\"productive_rounds\":{},\"reclaimed_count\":{}}}",
        sim.w_total,
        sim.w_in_q,
        sim.w_out_q,
        sim.is_valid_dfvs,
        sim.m_total,
        sim.m_in_q,
        sim.m_out_q,
        sim.edges_total,
        sim.edges_in_q,
        sim.edges_out_q,
        sim.phase1_bfs_trial_ns,
        sim.phase2_rescue_ns,
        sim.phase3_reclaim_cascade_ns,
        sim.phase4_survivor_ns,
        sim.total_rounds,
        sim.productive_rounds,
        sim.reclaimed_ids.len(),
    );
}

#[derive(Default)]
struct OfflinePolicyAggregate {
    w_total: u64,
    w_in_q: u64,
    w_out_q: u64,
    m_total: u64,
    m_in_q: u64,
    m_out_q: u64,
    edges_total: u64,
    edges_in_q: u64,
    edges_out_q: u64,
    phase1_bfs_trial_ns: u64,
    phase2_rescue_ns: u64,
    phase3_reclaim_cascade_ns: u64,
    phase4_survivor_ns: u64,
    total_rounds: u64,
    productive_rounds: u64,
    reclaimed_count: u64,
}

impl OfflinePolicyAggregate {
    fn add(&mut self, sim: &OfflinePolicySimResult) {
        self.w_total += sim.w_total as u64;
        self.w_in_q += sim.w_in_q as u64;
        self.w_out_q += sim.w_out_q as u64;
        self.m_total += sim.m_total as u64;
        self.m_in_q += sim.m_in_q as u64;
        self.m_out_q += sim.m_out_q as u64;
        self.edges_total += sim.edges_total;
        self.edges_in_q += sim.edges_in_q;
        self.edges_out_q += sim.edges_out_q;
        self.phase1_bfs_trial_ns += sim.phase1_bfs_trial_ns;
        self.phase2_rescue_ns += sim.phase2_rescue_ns;
        self.phase3_reclaim_cascade_ns += sim.phase3_reclaim_cascade_ns;
        self.phase4_survivor_ns += sim.phase4_survivor_ns;
        self.total_rounds += sim.total_rounds as u64;
        self.productive_rounds += sim.productive_rounds as u64;
        self.reclaimed_count += sim.reclaimed_ids.len() as u64;
    }

    fn write_json(&self, out: &mut String) {
        let _ = write!(
            out,
            "{{\"w_total\":{},\"w_in_q\":{},\"w_out_q\":{},\"m_total\":{},\"m_in_q\":{},\"m_out_q\":{},\"edges_total\":{},\"edges_in_q\":{},\"edges_out_q\":{},\"phase1_bfs_trial_ns\":{},\"phase2_rescue_ns\":{},\"phase3_reclaim_cascade_ns\":{},\"phase4_survivor_ns\":{},\"total_rounds\":{},\"productive_rounds\":{},\"reclaimed_count\":{}}}",
            self.w_total,
            self.w_in_q,
            self.w_out_q,
            self.m_total,
            self.m_in_q,
            self.m_out_q,
            self.edges_total,
            self.edges_in_q,
            self.edges_out_q,
            self.phase1_bfs_trial_ns,
            self.phase2_rescue_ns,
            self.phase3_reclaim_cascade_ns,
            self.phase4_survivor_ns,
            self.total_rounds,
            self.productive_rounds,
            self.reclaimed_count,
        );
    }
}

fn snapshot_decomp_write_json() {
    let _ = SNAPSHOT_DECOMP_STATE.try_with(|st| {
        let guard = st.borrow();
        let Some(ref path) = guard.output_path else {
            return;
        };
        let mut sum_c = 0u64;
        let mut sum_z = 0u64;
        let mut sum_q = 0u64;
        let mut sum_u_unreach = 0u64;
        let mut sum_m_min = 0u64;
        let mut all_identical = true;
        let mut agg_base = OfflinePolicyAggregate::default();
        let mut agg_fvs = OfflinePolicyAggregate::default();
        let mut agg_fvs_off = OfflinePolicyAggregate::default();
        let mut agg_wc = OfflinePolicyAggregate::default();

        for snap in &guard.snapshots {
            sum_c += snap.c_count as u64;
            sum_z += snap.z_count as u64;
            sum_q += snap.q_count as u64;
            sum_u_unreach += snap.u_unreach_count as u64;
            sum_m_min += snap.m_min_count as u64;
            all_identical &= snap.reclaimed_sets_identical;
            agg_base.add(&snap.base);
            agg_fvs.add(&snap.dfs_fvs);
            agg_fvs_off.add(&snap.dfs_fvs_offline);
            agg_wc.add(&snap.alloc_reg_wc);
        }

        let mut out = String::with_capacity(1024 + guard.snapshots.len() * 512);
        let _ = write!(
            out,
            "{{\"schema_version\":\"talqor-snapshot-decomp-v1\",\"snapshot_count\":{},\"all_reclaimed_sets_identical\":{},\"aggregate\":{{\"c_sum\":{},\"z_sum\":{},\"q_sum\":{},\"u_unreach_sum\":{},\"m_min_sum\":{},\"base\":",
            guard.snapshots.len(),
            all_identical,
            sum_c,
            sum_z,
            sum_q,
            sum_u_unreach,
            sum_m_min,
        );
        agg_base.write_json(&mut out);
        out.push_str(",\"dfs_fvs\":");
        agg_fvs.write_json(&mut out);
        out.push_str(",\"dfs_fvs_offline\":");
        agg_fvs_off.write_json(&mut out);
        out.push_str(",\"alloc_reg_wc\":");
        agg_wc.write_json(&mut out);
        out.push_str("},\"snapshots\":[");
        for (i, snap) in guard.snapshots.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(
                out,
                "{{\"snapshot_idx\":{},\"c_count\":{},\"z_count\":{},\"q_count\":{},\"u_unreach_count\":{},\"m_min_count\":{},\"reclaimed_sets_identical\":{},\"base\":",
                snap.snapshot_idx,
                snap.c_count,
                snap.z_count,
                snap.q_count,
                snap.u_unreach_count,
                snap.m_min_count,
                snap.reclaimed_sets_identical,
            );
            write_offline_policy_json(&mut out, &snap.base);
            out.push_str(",\"dfs_fvs\":");
            write_offline_policy_json(&mut out, &snap.dfs_fvs);
            out.push_str(",\"dfs_fvs_offline\":");
            write_offline_policy_json(&mut out, &snap.dfs_fvs_offline);
            out.push_str(",\"alloc_reg_wc\":");
            write_offline_policy_json(&mut out, &snap.alloc_reg_wc);
            out.push('}');
        }
        out.push_str("]}\n");
        write_json_file_atomic(path, &out, "TALQOR_SNAPSHOT_DECOMP_JSON");
    });
}

/// Register module-emitted static hazard site flags (`--sscc-hazard-shadow`).
#[no_mangle]
pub extern "C" fn talqor_sscc_register_hazard_sites(ptr: i64, count: i64) {
    let n = count.max(0) as usize;
    let _ = HAZARD_SHADOW_STATE.try_with(|st| {
        let mut guard = st.borrow_mut();
        guard.site_flags.clear();
        if ptr != 0 && n > 0 {
            let slice = unsafe { std::slice::from_raw_parts(ptr as *const u64, n) };
            guard.site_flags.extend_from_slice(slice);
        }
    });
}

/// Bounded reachability query `start ->* target` in live `G[C]`.
unsafe fn live_heap_can_reach(start: (i64, usize), target: (i64, usize)) -> bool {
    if start == target {
        return true;
    }
    let mut visited: SsccKeySet = SsccKeySet::default();
    let mut queue: VecDeque<(i64, usize)> = VecDeque::new();
    visited.insert(start);
    queue.push_back(start);
    while let Some((ut, up)) = queue.pop_front() {
        let mut found = false;
        for_each_strong_cycle_edge(ut, up, |wt, wp| {
            let next = (wt, wp);
            if next == target {
                found = true;
            } else if visited.insert(next) {
                queue.push_back(next);
            }
        });
        if found {
            return true;
        }
    }
    false
}

/// Experiment 4 dynamic shadow probe emitted after store sites when `--sscc-hazard-shadow` is active.
#[no_mangle]
pub extern "C" fn talqor_sscc_hazard_shadow_probe(
    rx_tag: i64,
    rx_ptr: i64,
    val_tag: i64,
    val_ptr_or_slot: i64,
    site_id: i64,
    flags: i64,
) {
    if !hazard_shadow_enabled() || rx_ptr == 0 {
        return;
    }
    let flags_u64 = flags as u64;
    if rx_tag == TAG_LIST && !is_live_list_ptr(rx_ptr) {
        return;
    }
    let val_ptr = if (flags_u64 & HAZARD_PROBE_VAL_IS_SLOT_IDX) != 0 {
        let slot = val_ptr_or_slot;
        if slot < 0 {
            return;
        }
        let slot_idx = slot as usize;
        match rx_tag {
            TAG_OBJECT => unsafe {
                let header = &*(rx_ptr as *const TalqorObjectHeader);
                let meta_ptr = header_meta_ptr(header.vtable_ptr);
                if meta_ptr.is_null() {
                    return;
                }
                let num_slots = (*meta_ptr).num_slots.max(0) as usize;
                if slot_idx >= num_slots {
                    return;
                }
                *obj_slots_ptr(rx_ptr).add(slot_idx)
            },
            TAG_CLOSURE => unsafe {
                let c = &*(rx_ptr as *const TalqorClosure);
                match c.captures.get(slot_idx) {
                    Some(&v) => v,
                    None => return,
                }
            },
            _ => return,
        }
    } else {
        val_ptr_or_slot
    };

    if val_ptr == 0 || val_tag == TAG_WEAK {
        return;
    }
    if val_tag == TAG_LIST && !is_live_list_ptr(val_ptr) {
        return;
    }
    let (rx_cyc, val_cyc) = unsafe {
        (
            is_cycle_capable_node(rx_tag, rx_ptr),
            is_cycle_capable_node(val_tag, val_ptr),
        )
    };
    if !rx_cyc || !val_cyc {
        return;
    }

    let rx_key = (rx_tag, rx_ptr as usize);
    let val_key = (val_tag, val_ptr as usize);
    let rx_rc = unsafe { current_strong_ref_count(rx_tag, rx_ptr as usize) };
    let sid = site_id.max(0) as u32;

    let _ = HAZARD_SHADOW_STATE.try_with(|st| {
        let mut guard = st.borrow_mut();
        let reg_flags = guard.site_flags.get(sid as usize).copied().unwrap_or(0);
        let eff_flags = flags_u64 | reg_flags;
        let was_elided_checked = (eff_flags & HAZARD_SITE_ELIDED) != 0;
        if was_elided_checked {
            return;
        }
        let is_noself_candidate = (eff_flags & HAZARD_SITE_WOULD_ELIDE_NOSELF) != 0;
        let is_rc1 = rx_rc == 1;
        let closes_cycle = if is_rc1 || is_noself_candidate {
            unsafe { rx_key == val_key || live_heap_can_reach(val_key, rx_key) }
        } else {
            false
        };

        // Hazard A (`rc1`): skip shadow witness when runtime `rc(u) == 1`.
        if is_rc1 {
            guard.rc1_newly_hit_dyn = guard.rc1_newly_hit_dyn.saturating_add(1);
            guard.rc1_newly_hit_sites.insert(sid);
            if closes_cycle {
                guard.rc1_closes_cycle_dyn = guard.rc1_closes_cycle_dyn.saturating_add(1);
                guard.rc1_closes_cycle_sites.insert(sid);
                let sites = guard.rc1_site_closed_nodes.entry(rx_key).or_default();
                if !sites.contains(&sid) {
                    sites.push(sid);
                }
            }
        } else {
            guard.w_shadow_rc1.insert(rx_key);
        }

        // Hazard B (`no-self-check`): skip shadow witness on sites elided if Guardrail B omitted.
        if is_noself_candidate {
            guard.noself_newly_hit_dyn = guard.noself_newly_hit_dyn.saturating_add(1);
            guard.noself_newly_hit_sites.insert(sid);
            if closes_cycle {
                guard.noself_closes_cycle_dyn = guard.noself_closes_cycle_dyn.saturating_add(1);
                guard.noself_closes_cycle_sites.insert(sid);
                let sites = guard.noself_site_closed_nodes.entry(rx_key).or_default();
                if !sites.contains(&sid) {
                    sites.push(sid);
                }
            }
        } else {
            guard.w_shadow_noself.insert(rx_key);
        }
    });
}

#[inline]
fn hazard_shadow_note_inline_mut_root(key: (i64, usize)) {
    let _ = HAZARD_SHADOW_STATE.try_with(|st| {
        let mut guard = st.borrow_mut();
        guard.w_shadow_rc1.insert(key);
        guard.w_shadow_noself.insert(key);
    });
}

#[inline]
fn hazard_shadow_note_runtime_witness(tag: i64, ptr: i64) {
    if ptr == 0 || !unsafe { is_cycle_capable_node(tag, ptr) } {
        return;
    }
    let key = (tag, ptr as usize);
    let rc = unsafe { current_strong_ref_count(tag, ptr as usize) };
    let _ = HAZARD_SHADOW_STATE.try_with(|st| {
        let mut guard = st.borrow_mut();
        if rc != 1 {
            guard.w_shadow_rc1.insert(key);
        }
        guard.w_shadow_noself.insert(key);
    });
}

#[inline]
fn hazard_shadow_note_acyclic_discard(nodes: &[(i64, usize)]) {
    let _ = HAZARD_SHADOW_STATE.try_with(|st| {
        let mut guard = st.borrow_mut();
        for &k in nodes {
            guard.w_shadow_rc1.remove(&k);
            guard.w_shadow_noself.remove(&k);
        }
    });
}

fn hazard_shadow_check_cycles_on_live_heap() {
    let g = build_frozen_cycle_graph_from_live_heap();
    if g.is_empty() {
        return;
    }
    let epochs: FastKeyMap<u64> = LIVE_CYC_NODES
        .try_with(|m| m.borrow().clone())
        .unwrap_or_default();
    let _ = HAZARD_SHADOW_STATE.try_with(|st| {
        let mut guard = st.borrow_mut();
        let rc1_missed = find_unwitnessed_cycles_on_frozen(&g, &guard.w_shadow_rc1);
        for scc in rc1_missed {
            let mut sig: Vec<(i64, usize, u64)> = scc
                .iter()
                .map(|&k| (k.0, k.1, epochs.get(&k).copied().unwrap_or(0)))
                .collect();
            sig.sort_unstable();
            if guard.rc1_seen_missed_cycles.insert(sig) {
                guard.rc1_missed_witness_cycles =
                    guard.rc1_missed_witness_cycles.saturating_add(1);
            }
            for &k in &scc {
                if let Some(sites) = guard.rc1_site_closed_nodes.get(&k).cloned() {
                    for sid in sites {
                        guard.rc1_missed_witness_sites.insert(sid);
                    }
                }
            }
        }
        let noself_missed = find_unwitnessed_cycles_on_frozen(&g, &guard.w_shadow_noself);
        for scc in noself_missed {
            let mut sig: Vec<(i64, usize, u64)> = scc
                .iter()
                .map(|&k| (k.0, k.1, epochs.get(&k).copied().unwrap_or(0)))
                .collect();
            sig.sort_unstable();
            if guard.noself_seen_missed_cycles.insert(sig) {
                guard.noself_missed_witness_cycles =
                    guard.noself_missed_witness_cycles.saturating_add(1);
            }
            for &k in &scc {
                if let Some(sites) = guard.noself_site_closed_nodes.get(&k).cloned() {
                    for sid in sites {
                        guard.noself_missed_witness_sites.insert(sid);
                    }
                }
            }
        }
    });
}

fn hazard_shadow_write_json() {
    let _ = HAZARD_SHADOW_STATE.try_with(|st| {
        let guard = st.borrow();
        let Some(ref path) = guard.output_path else {
            return;
        };
        let static_total_sites = guard.site_flags.len();
        let mut static_checked_elided_sites = 0usize;
        let mut static_guardrail_a_borrowed_sites = 0usize;
        let mut static_guardrail_a_unowned_sites = 0usize;
        let mut static_guardrail_a_would_elide_borrowed_sites = 0usize;
        let mut static_guardrail_b_noself_sites = 0usize;
        for &fl in &guard.site_flags {
            if (fl & HAZARD_SITE_ELIDED) != 0 {
                static_checked_elided_sites += 1;
            }
            if (fl & HAZARD_SITE_BORROWED_RECV) != 0 {
                static_guardrail_a_borrowed_sites += 1;
            }
            if (fl & HAZARD_SITE_UNOWNED_RECV) != 0 {
                static_guardrail_a_unowned_sites += 1;
            }
            if (fl & HAZARD_SITE_WOULD_ELIDE_BORROWED) != 0 {
                static_guardrail_a_would_elide_borrowed_sites += 1;
            }
            if (fl & HAZARD_SITE_WOULD_ELIDE_NOSELF) != 0 {
                static_guardrail_b_noself_sites += 1;
            }
        }

        let mut out = String::with_capacity(512);
        let _ = write!(
            out,
            "{{\"schema_version\":\"talqor-hazard-shadow-v1\",\"static_total_sites\":{},\"static_checked_elided_sites\":{},\"static_guardrail_a_borrowed_sites\":{},\"static_guardrail_a_unowned_sites\":{},\"static_guardrail_a_would_elide_borrowed_sites\":{},\"static_guardrail_b_noself_sites\":{},\"rc1_newly_hit_sites\":{},\"rc1_newly_hit_dyn\":{},\"rc1_closes_cycle_sites\":{},\"rc1_closes_cycle_dyn\":{},\"rc1_missed_witness_cycles\":{},\"rc1_missed_witness_sites\":{},\"noself_newly_hit_sites\":{},\"noself_newly_hit_dyn\":{},\"noself_closes_cycle_sites\":{},\"noself_closes_cycle_dyn\":{},\"noself_missed_witness_cycles\":{},\"noself_missed_witness_sites\":{}}}\n",
            static_total_sites,
            static_checked_elided_sites,
            static_guardrail_a_borrowed_sites,
            static_guardrail_a_unowned_sites,
            static_guardrail_a_would_elide_borrowed_sites,
            static_guardrail_b_noself_sites,
            guard.rc1_newly_hit_sites.len(),
            guard.rc1_newly_hit_dyn,
            guard.rc1_closes_cycle_sites.len(),
            guard.rc1_closes_cycle_dyn,
            guard.rc1_missed_witness_cycles,
            guard.rc1_missed_witness_sites.len(),
            guard.noself_newly_hit_sites.len(),
            guard.noself_newly_hit_dyn,
            guard.noself_closes_cycle_sites.len(),
            guard.noself_closes_cycle_dyn,
            guard.noself_missed_witness_cycles,
            guard.noself_missed_witness_sites.len(),
        );
        write_json_file_atomic(path, &out, "TALQOR_HAZARD_SHADOW_JSON");
    });
}

#[allow(clippy::too_many_arguments)]
fn verify_rescan_report_record(
    leaked_unreachable_cyc_objects: usize,
    dangling_witnesses: usize,
    underflow_nodes: usize,
    nodes_visited: usize,
    live_count: usize,
    s_new_len: usize,
    s_old_len: usize,
    alloc_reg_missing_from_w: usize,
    alloc_reg_extra_in_w: usize,
    alloc_reg_overlap: usize,
) {
    let _ = VERIFY_RESCAN_REPORT_STATE.try_with(|st| {
        let mut guard = st.borrow_mut();
        let idx = guard.checks.len() as u64;
        guard.checks.push(VerifyRescanCheckRecord {
            check_idx: idx,
            leaked_unreachable_cyc_objects,
            dangling_witnesses,
            underflow_nodes,
            nodes_visited,
            live_count,
            s_new_len,
            s_old_len,
            alloc_reg_missing_from_w,
            alloc_reg_extra_in_w,
            alloc_reg_overlap,
        });
        guard.max_leaked_unreachable_cyc_objects = guard
            .max_leaked_unreachable_cyc_objects
            .max(leaked_unreachable_cyc_objects);
        guard.final_leaked_unreachable_cyc_objects = leaked_unreachable_cyc_objects;
        guard.total_dangling_witnesses = guard
            .total_dangling_witnesses
            .saturating_add(dangling_witnesses);
        guard.total_underflow_nodes = guard.total_underflow_nodes.saturating_add(underflow_nodes);
        guard.total_alloc_reg_missing_from_w = guard
            .total_alloc_reg_missing_from_w
            .saturating_add(alloc_reg_missing_from_w);
        guard.total_alloc_reg_extra_in_w = guard
            .total_alloc_reg_extra_in_w
            .saturating_add(alloc_reg_extra_in_w);
        guard.total_alloc_reg_overlap = guard
            .total_alloc_reg_overlap
            .saturating_add(alloc_reg_overlap);
    });
}

fn verify_rescan_report_write_json() {
    let _ = VERIFY_RESCAN_REPORT_STATE.try_with(|st| {
        let guard = st.borrow();
        let Some(ref path) = guard.output_path else {
            return;
        };
        let mut out = String::with_capacity(512 + guard.checks.len() * 160);
        let _ = write!(
            out,
            "{{\"schema_version\":\"talqor-verify-rescan-v1\",\"cycle_collector_mode\":{},\"unsafe_hazard_mode\":{},\"check_count\":{},\"leaked_unreachable_cyc_objects\":{},\"max_leaked_unreachable_cyc_objects\":{},\"total_dangling_witnesses\":{},\"total_underflow_nodes\":{},\"total_alloc_reg_missing_from_w\":{},\"total_alloc_reg_extra_in_w\":{},\"total_alloc_reg_overlap\":{},\"checks\":[",
            runtime_cycle_collector_mode(),
            runtime_sscc_unsafe_hazard(),
            guard.checks.len(),
            guard.final_leaked_unreachable_cyc_objects,
            guard.max_leaked_unreachable_cyc_objects,
            guard.total_dangling_witnesses,
            guard.total_underflow_nodes,
            guard.total_alloc_reg_missing_from_w,
            guard.total_alloc_reg_extra_in_w,
            guard.total_alloc_reg_overlap,
        );
        for (i, c) in guard.checks.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(
                out,
                "{{\"check_idx\":{},\"leaked_unreachable_cyc_objects\":{},\"dangling_witnesses\":{},\"underflow_nodes\":{},\"nodes_visited\":{},\"live_count\":{},\"s_new_len\":{},\"s_old_len\":{},\"alloc_reg_missing_from_w\":{},\"alloc_reg_extra_in_w\":{},\"alloc_reg_overlap\":{}}}",
                c.check_idx,
                c.leaked_unreachable_cyc_objects,
                c.dangling_witnesses,
                c.underflow_nodes,
                c.nodes_visited,
                c.live_count,
                c.s_new_len,
                c.s_old_len,
                c.alloc_reg_missing_from_w,
                c.alloc_reg_extra_in_w,
                c.alloc_reg_overlap,
            );
        }
        out.push_str("]}\n");
        write_json_file_atomic(path, &out, "TALQOR_VERIFY_RESCAN_REPORT_JSON");
    });
}

fn fix5a_configure_diagnostics_from_env() {
    let _ = RT_FINALIZED.try_with(|c| c.set(false));

    let pause_path = std::env::var("TALQOR_PAUSE_LOG_JSON")
        .ok()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty());
    let pause_on = pause_path.is_some();
    let _ = PAUSE_LOG_STATE.try_with(|st| {
        let mut guard = st.borrow_mut();
        *guard = PauseLogState::default();
        if let Some(p) = pause_path {
            guard.output_path = Some(p);
            guard.proc_start = Some(Instant::now());
        }
    });
    #[cfg(not(test))]
    RT_PAUSE_LOG_ENABLED.store(pause_on, Ordering::Relaxed);
    #[cfg(test)]
    TEST_RT_PAUSE_LOG_ENABLED.with(|c| c.set(pause_on));

    let snap_path = std::env::var("TALQOR_SNAPSHOT_DECOMP_JSON")
        .ok()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty());
    let snap_on = snap_path.is_some();
    let _ = SNAPSHOT_DECOMP_STATE.try_with(|st| {
        let mut guard = st.borrow_mut();
        *guard = SnapshotDecompState::default();
        guard.output_path = snap_path;
    });
    #[cfg(not(test))]
    RT_SNAPSHOT_DECOMP_ENABLED.store(snap_on, Ordering::Relaxed);
    #[cfg(test)]
    TEST_RT_SNAPSHOT_DECOMP_ENABLED.with(|c| c.set(snap_on));

    let hazard_path = std::env::var("TALQOR_HAZARD_SHADOW_JSON")
        .ok()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty());
    let hazard_on = hazard_path.is_some();
    let _ = HAZARD_SHADOW_STATE.try_with(|st| {
        let mut guard = st.borrow_mut();
        let prev_sites = std::mem::take(&mut guard.site_flags);
        *guard = HazardShadowState::default();
        guard.site_flags = prev_sites;
        guard.output_path = hazard_path;
    });
    #[cfg(not(test))]
    RT_HAZARD_SHADOW_ENABLED.store(hazard_on, Ordering::Relaxed);
    #[cfg(test)]
    TEST_RT_HAZARD_SHADOW_ENABLED.with(|c| c.set(hazard_on));

    let rescan_report_path = std::env::var("TALQOR_VERIFY_RESCAN_REPORT_JSON")
        .ok()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty());
    let rescan_report_on = rescan_report_path.is_some();
    let _ = VERIFY_RESCAN_REPORT_STATE.try_with(|st| {
        let mut guard = st.borrow_mut();
        *guard = VerifyRescanReportState::default();
        guard.output_path = rescan_report_path;
    });
    #[cfg(not(test))]
    RT_VERIFY_RESCAN_REPORT_ENABLED.store(rescan_report_on, Ordering::Relaxed);
    #[cfg(test)]
    TEST_RT_VERIFY_RESCAN_REPORT_ENABLED.with(|c| c.set(rescan_report_on));

    sync_live_cyc_and_finalize_flags();
}

/// Process/JIT finalizer called after `__talqor_main()` returns.
/// Zero-cost (1 relaxed atomic load) when no Fix-5A diagnostic or rescan verifier is enabled.
#[no_mangle]
pub extern "C" fn talqor_rt_finalize() {
    if !finalize_needed() {
        return;
    }
    let already_done = RT_FINALIZED
        .try_with(|c| c.replace(true))
        .unwrap_or(true);
    if already_done {
        return;
    }
    if hazard_shadow_enabled() {
        hazard_shadow_check_cycles_on_live_heap();
    }
    let _ = talqor_gc_collect_exit_cleanup();
    if pause_log_enabled() {
        pause_log_write_json();
    }
    if snapshot_decomp_enabled() {
        snapshot_decomp_write_json();
    }
    if hazard_shadow_enabled() {
        hazard_shadow_write_json();
    }
    if verify_rescan_report_enabled() {
        verify_rescan_report_write_json();
    }
}

/// Clear all Fix-5A diagnostic TLS state and atomic flags (for JIT test teardown).
pub fn rt_reset_fix5a_diagnostics() {
    #[cfg(not(test))]
    {
        RT_PAUSE_LOG_ENABLED.store(false, Ordering::Relaxed);
        RT_SNAPSHOT_DECOMP_ENABLED.store(false, Ordering::Relaxed);
        RT_HAZARD_SHADOW_ENABLED.store(false, Ordering::Relaxed);
        RT_VERIFY_RESCAN_REPORT_ENABLED.store(false, Ordering::Relaxed);
    }
    #[cfg(test)]
    {
        TEST_RT_PAUSE_LOG_ENABLED.with(|c| c.set(false));
        TEST_RT_SNAPSHOT_DECOMP_ENABLED.with(|c| c.set(false));
        TEST_RT_HAZARD_SHADOW_ENABLED.with(|c| c.set(false));
        TEST_RT_VERIFY_RESCAN_REPORT_ENABLED.with(|c| c.set(false));
    }
    let _ = LIVE_CYC_NODES.try_with(|m| m.borrow_mut().clear());
    let _ = LIVE_CYC_NEXT_EPOCH.try_with(|c| c.set(0));
    let _ = PAUSE_LOG_STATE.try_with(|st| *st.borrow_mut() = PauseLogState::default());
    let _ = SNAPSHOT_DECOMP_STATE.try_with(|st| *st.borrow_mut() = SnapshotDecompState::default());
    let _ = HAZARD_SHADOW_STATE.try_with(|st| *st.borrow_mut() = HazardShadowState::default());
    let _ = VERIFY_RESCAN_REPORT_STATE
        .try_with(|st| *st.borrow_mut() = VerifyRescanReportState::default());
    let _ = RT_FINALIZED.try_with(|c| c.set(false));
    sync_live_cyc_and_finalize_flags();
}

#[inline(always)]
fn inc_live_cycle_capable_no_gc() -> usize {
    let next = LIVE_CYCLE_CAPABLE_OBJECTS
        .try_with(|c| {
            let next = c.get().saturating_add(1);
            c.set(next);
            next
        })
        .unwrap_or(0);
    counter_max(&LIVE_CYCLE_CAPABLE_PEAK, next as u64);
    next
}

/// Register a newly allocated (or newly widened) cycle-capable heap entity directly into `S_NEW`
/// under `--cycle-collector=sscc-alloc-reg` (`W = C`), without synchronously running GC.
/// Latches `PendingGcKind::Minor` when `S_NEW` reaches `T_minor` under adaptive scheduling.
#[inline]
unsafe fn alloc_reg_register_node_no_gc(tag: i64, ptr: usize, live: usize) {
    if ptr == 0 || is_node_gc_buffered(tag, ptr as i64) {
        return;
    }
    counter_inc(&WITNESS_CHECKS);
    set_node_gc_buffered(tag, ptr as i64, true);
    let key = (tag, ptr);
    let minor_backoff = runtime_sscc_minor_backoff();
    let (inserted, s_new_peak, needs_minor) = SSCC_STATE
        .try_with(|s| {
            let mut st = s.borrow_mut();
            let ins = st.insert_new(key);
            (
                ins,
                st.s_new_peak as u64,
                st.needs_minor_with_backoff(live, minor_backoff),
            )
        })
        .unwrap_or((false, 0, false));
    if inserted {
        counter_inc(&SSCC_WITNESSES_INSERTED);
        counter_inc(&WITNESS_INSERTIONS);
        counter_max(&SSCC_S_NEW_PEAK, s_new_peak);
    }
    if !unified_gc_budget_active() && needs_minor && !IN_GC.try_with(Cell::get).unwrap_or(true) {
        record_pending_gc(PendingGcKind::Minor);
    }
}

#[inline(always)]
fn note_cycle_capable_alloc(tag: i64, ptr: usize, alloc_bytes: usize) {
    oracle_note_node_alloc(tag, ptr);
    let is_cyc = unsafe { is_cycle_capable_node(tag, ptr as i64) };
    if is_cyc {
        live_cyc_note_node_alloc(tag, ptr);
    }
    let live = inc_live_cycle_capable_no_gc();
    if is_cyc && is_sscc_alloc_reg_mode(runtime_cycle_collector_mode()) {
        unsafe {
            alloc_reg_register_node_no_gc(tag, ptr, live);
        }
    }
    inc_live_cycle_capable_budget_and_flush(live, alloc_bytes);
}

#[inline(always)]
fn inc_live_cycle_capable_budget_and_flush(live: usize, alloc_bytes: usize) {
    let _ = TOTAL_CYCLE_CAPABLE_ALLOCS.try_with(|c| c.set(c.get().saturating_add(1)));
    let cc_mode = runtime_cycle_collector_mode();
    let is_sscc = is_sscc_family_mode(cc_mode);
    let budget_objs = runtime_gc_budget_objects();
    let budget_bytes = runtime_gc_budget_bytes();
    if budget_objs > 0 || budget_bytes > 0 {
        let hit_objs = if budget_objs > 0 {
            BUDGET_CYCLE_ALLOCS_SINCE_GC
                .try_with(|c| {
                    let next = c.get().saturating_add(1);
                    c.set(next);
                    next >= budget_objs
                })
                .unwrap_or(false)
        } else {
            false
        };
        let hit_bytes = if budget_bytes > 0 {
            BUDGET_CYCLE_BYTES_SINCE_GC
                .try_with(|c| {
                    let next = c.get().saturating_add(alloc_bytes as u64);
                    c.set(next);
                    next >= budget_bytes
                })
                .unwrap_or(false)
        } else {
            false
        };
        if is_sscc {
            let _ = SSCC_STATE.try_with(|s| {
                let mut st = s.borrow_mut();
                st.total_cycle_allocs = st.total_cycle_allocs.saturating_add(1);
            });
        }
        if (hit_objs || hit_bytes) && !IN_GC.try_with(Cell::get).unwrap_or(true) {
            let _ = BUDGET_CYCLE_ALLOCS_SINCE_GC.try_with(|c| c.set(0));
            let _ = BUDGET_CYCLE_BYTES_SINCE_GC.try_with(|c| c.set(0));
            let has_candidates = if is_sscc {
                SSCC_STATE
                    .try_with(|s| s.borrow().total_len() > 0)
                    .unwrap_or(false)
            } else {
                PURPLE_COUNT.try_with(Cell::get).unwrap_or(0) > 0
            };
            if has_candidates {
                record_pending_gc(PendingGcKind::Major);
            }
        }
        let _ = flush_pending_gc();
        return;
    }
    if is_sscc {
        let sched_mode = runtime_sscc_major_budget_mode();
        let fixed_interval = runtime_sscc_major_fixed_alloc_interval();
        let needs_major = SSCC_STATE
            .try_with(|s| {
                s.borrow_mut().note_cycle_alloc_needs_major_with_policy(
                    live,
                    sched_mode,
                    fixed_interval,
                )
            })
            .unwrap_or(false);
        if needs_major && !IN_GC.try_with(Cell::get).unwrap_or(true) {
            record_pending_gc(PendingGcKind::Major);
        }
        let _ = flush_pending_gc();
    }
}

#[inline(always)]
fn dec_live_cycle_capable() {
    let _ = LIVE_CYCLE_CAPABLE_OBJECTS.try_with(|c| c.set(c.get().saturating_sub(1)));
}

#[inline]
fn effective_gc_purple_threshold() -> usize {
    match runtime_cycle_collector_mode() {
        CYCLE_COLLECTOR_BR_ADAPTIVE => {
            let cur = ADAPTIVE_PURPLE_THRESHOLD
                .try_with(Cell::get)
                .unwrap_or(GC_PURPLE_THRESHOLD);
            let live = LIVE_CYCLE_CAPABLE_OBJECTS.try_with(Cell::get).unwrap_or(0);
            cur.max(live / 2)
                .max(GC_PURPLE_THRESHOLD)
                .min(GC_ADAPTIVE_MAX_THRESHOLD)
        }
        _ => GC_PURPLE_THRESHOLD,
    }
}

#[inline]
unsafe fn record_witness_no_gc(tag: i64, ptr: i64) {
    if ptr == 0 || !is_cycle_capable_elem_tag(tag) {
        return;
    }
    if tag == TAG_LIST && !is_live_list_ptr(ptr) {
        return;
    }
    if snapshot_decomp_enabled() && is_cycle_capable_node(tag, ptr) {
        snapshot_decomp_note_barrier_witness((tag, ptr as usize));
    }
    counter_inc(&WITNESS_CHECKS);
    if is_node_gc_buffered(tag, ptr) || !is_cycle_capable_node(tag, ptr) {
        return;
    }
    set_node_gc_buffered(tag, ptr, true);
    let (inserted, s_new_peak) = SSCC_STATE
        .try_with(|s| {
            let mut st = s.borrow_mut();
            let ins = st.insert_new((tag, ptr as usize));
            (ins, st.s_new_peak as u64)
        })
        .unwrap_or((false, 0));
    if inserted {
        counter_inc(&SSCC_WITNESSES_INSERTED);
        counter_inc(&WITNESS_INSERTIONS);
        counter_max(&SSCC_S_NEW_PEAK, s_new_peak);
    }
}

#[inline]
unsafe fn record_witness_inner(tag: i64, ptr: i64, site_id: Option<u32>, allow_flush: bool) {
    if runtime_cycle_collector_mode() != CYCLE_COLLECTOR_SSCC {
        return;
    }
    if ptr == 0 || !is_cycle_capable_elem_tag(tag) {
        if allow_flush {
            let _ = flush_pending_gc();
        }
        return;
    }
    if tag == TAG_LIST && !is_live_list_ptr(ptr) {
        if allow_flush {
            let _ = flush_pending_gc();
        }
        return;
    }
    if snapshot_decomp_enabled() && is_cycle_capable_node(tag, ptr) {
        snapshot_decomp_note_barrier_witness((tag, ptr as usize));
    }
    counter_inc(&SSCC_DYN_BARRIERS_EXECUTED);
    counter_inc(&WITNESS_CHECKS);
    if is_node_gc_buffered(tag, ptr) {
        counter_inc(&SSCC_WITNESS_ALREADY_SET);
        if allow_flush {
            let _ = flush_pending_gc();
        }
        return;
    }
    if !is_cycle_capable_node(tag, ptr) {
        counter_inc(&SSCC_WITNESS_ACYCLIC_SKIPPED);
        if allow_flush {
            let _ = flush_pending_gc();
        }
        return;
    }
    // Experiment 4 Hazard A deliberately unsafe ablation (`--sscc-unsafe-hazard=rc1`):
    // skip witness registration at residual store barriers when runtime `rc(u) == 1`.
    if runtime_sscc_unsafe_hazard() == SSCC_UNSAFE_HAZARD_RC1
        && current_strong_ref_count(tag, ptr as usize) == 1
    {
        if allow_flush {
            let _ = flush_pending_gc();
        }
        return;
    }
    set_node_gc_buffered(tag, ptr, true);
    let key = (tag, ptr as usize);
    let minor_backoff = runtime_sscc_minor_backoff();
    let (inserted, s_new_peak, needs_minor) = SSCC_STATE
        .try_with(|s| {
            let mut st = s.borrow_mut();
            let ins = st.insert_new(key);
            let live = LIVE_CYCLE_CAPABLE_OBJECTS.try_with(Cell::get).unwrap_or(0);
            (
                ins,
                st.s_new_peak as u64,
                st.needs_minor_with_backoff(live, minor_backoff),
            )
        })
        .unwrap_or((false, 0, false));
    if inserted {
        counter_inc(&SSCC_WITNESSES_INSERTED);
        counter_inc(&WITNESS_INSERTIONS);
        counter_max(&SSCC_S_NEW_PEAK, s_new_peak);
        if let Some(sid) = site_id {
            if runtime_sscc_diag_cycles() {
                let _ = SSCC_DIAG.try_with(|d| d.borrow_mut().record_witness_site(key, sid));
            }
        }
    } else {
        counter_inc(&SSCC_WITNESS_ALREADY_SET);
    }
    if !unified_gc_budget_active() && needs_minor && !IN_GC.try_with(Cell::get).unwrap_or(true) {
        record_pending_gc(PendingGcKind::Minor);
    }
    if allow_flush {
        let _ = flush_pending_gc();
    }
}

/// Register module-emitted diagnostic witness site descriptors (`--sscc-diag-cycles`).
#[no_mangle]
pub extern "C" fn talqor_sscc_register_witness_sites(ptr: i64, count: i64) {
    let n = count.max(0) as usize;
    let _ = SSCC_DIAG.try_with(|d| unsafe {
        d.borrow_mut()
            .register_c_sites(ptr as *const TalqorWitnessSiteDesc, n);
    });
}

static SSCC_SITE_PROFILE_PTR: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);
static SSCC_SITE_PROFILE_LEN: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);

/// Register module-emitted per-site `u64` execution counter buffer (`--sscc-site-profile`).
/// Instrumentation-only; never called in wall-time binaries.
#[no_mangle]
pub extern "C" fn talqor_sscc_register_site_profile(counts_ptr: i64, site_count: i64) {
    let ptr = counts_ptr.max(0) as usize;
    let len = site_count.max(0) as usize;
    SSCC_SITE_PROFILE_PTR.store(ptr, Ordering::Release);
    SSCC_SITE_PROFILE_LEN.store(len, Ordering::Release);
}

/// Dump the registered per-site `u64` execution counter buffer as JSON (`--sscc-site-profile`).
/// Honors `TALQOR_SSCC_SITE_PROFILE` environment override; falls back to `default_path`.
/// If path is empty, `"-"`, or `"stderr"`, emits `SSCC_SITE_PROFILE_JSON <json>` on stderr.
#[no_mangle]
pub extern "C" fn talqor_sscc_site_profile_dump(default_path_ptr: i64, default_path_len: i64) {
    let ptr = SSCC_SITE_PROFILE_PTR.load(Ordering::Acquire);
    let len = SSCC_SITE_PROFILE_LEN.load(Ordering::Acquire);
    let counts: Vec<u64> = if ptr != 0 && len > 0 {
        unsafe { std::slice::from_raw_parts(ptr as *const u64, len).to_vec() }
    } else {
        Vec::new()
    };
    let total_hits: u64 = counts.iter().copied().sum();
    let mut json = String::with_capacity(64 + counts.len() * 6);
    use std::fmt::Write as _;
    let _ = write!(
        json,
        "{{\"schema_version\":1,\"site_count\":{},\"total_hits\":{},\"site_counts\":",
        counts.len(),
        total_hits
    );
    push_u64_json_array(&mut json, &counts);
    json.push('}');

    let env_path = std::env::var("TALQOR_SSCC_SITE_PROFILE")
        .ok()
        .filter(|s| !s.trim().is_empty());
    let default_path = if default_path_ptr > 0 && default_path_len > 0 {
        let slice = unsafe {
            std::slice::from_raw_parts(default_path_ptr as *const u8, default_path_len as usize)
        };
        std::str::from_utf8(slice).ok().map(str::to_string)
    } else {
        None
    };
    let target = env_path.or(default_path).unwrap_or_default();
    if target.is_empty() || target == "-" || target == "stderr" {
        eprintln!("SSCC_SITE_PROFILE_JSON {}", json);
    } else {
        let out_path = std::path::Path::new(&target);
        if let Some(parent) = out_path.parent() {
            if !parent.as_os_str().is_empty() {
                let _ = std::fs::create_dir_all(parent);
            }
        }
        let mut payload = json;
        payload.push('\n');
        if let Err(err) = std::fs::write(out_path, payload.as_bytes()) {
            eprintln!(
                "error: failed to write --sscc-site-profile '{}': {}",
                out_path.display(),
                err
            );
        }
    }
}

/// SSCC store-barrier witness hook (`S_NEW` insertion + amortized safe-point flush after mu_5).
#[no_mangle]
pub extern "C" fn talqor_sscc_record_witness(tag: i64, ptr: i64) {
    unsafe {
        record_witness_inner(tag, ptr, None, true);
    }
}

/// SSCC store-barrier witness hook with compile-time source site attribution (`--sscc-diag-cycles`).
#[no_mangle]
pub extern "C" fn talqor_sscc_record_witness_site(tag: i64, ptr: i64, site_id: i64) {
    let sid = if site_id >= 0 && site_id < u32::MAX as i64 {
        Some(site_id as u32)
    } else {
        None
    };
    unsafe {
        record_witness_inner(tag, ptr, sid, true);
    }
}

/// Deferred SSCC witness insertion for mid-store mu_4 compressed-SCC old-value guards
/// (`SKIP_RELEASE_OLD` / `release_and_guard_compressed`): records into `S_NEW` and latches
/// `PendingGcKind::Minor` if needed, NEVER triggering GC before codegen executes mu_5.
#[no_mangle]
pub extern "C" fn talqor_sscc_record_witness_deferred(tag: i64, ptr: i64) {
    unsafe {
        record_witness_inner(tag, ptr, None, false);
    }
}

/// Survival-ordered Guardrail C old-value release + witness guard under `--sscc-compress-scc`.
/// Reads `rc_before` before `talqor_arc_release` so a freed `1 -> 0` target is never dereferenced.
/// Defers any triggered GC until after mu_5 (`talqor_sscc_record_witness` on the receiver).
#[no_mangle]
pub extern "C" fn talqor_sscc_release_and_guard_compressed(
    _rx_tag: i64,
    _rx_val: i64,
    old_tag: i64,
    old_val: i64,
) {
    let _defer = GcStoreDeferGuard::enter(false);
    if old_val == 0 || !is_arc_tag(old_tag) {
        return;
    }
    if !is_cycle_capable_elem_tag(old_tag) {
        talqor_arc_release(old_tag, old_val);
        return;
    }
    let rc_before = unsafe { current_strong_ref_count(old_tag, old_val as usize) };
    talqor_arc_release(old_tag, old_val);
    if rc_before > 1 {
        talqor_sscc_record_witness_deferred(old_tag, old_val);
    }
}

/// Fast-path helper used by runtime mutators & `destroy_released_*` for `--sscc-compress-scc`.
#[inline(always)]
unsafe fn sscc_release_old_from_container(was_compressed: bool, old_tag: i64, old_val: i64) {
    if !was_compressed {
        talqor_arc_release(old_tag, old_val);
        return;
    }
    talqor_sscc_release_and_guard_compressed(0, 0, old_tag, old_val);
}

/// Pre-call guard for mutating methods on an embedded `InlineStruct` inside a heap `class`
/// (`#120` item 4, `#126` A3, `#134` L2, Phase 5A Axiom A1).
/// Always pre-witnesses and pins `root` into `S_NEW` (zero GC triggered) across Base SSCC,
/// DFS-FVS, and `--sscc-compress-scc` so any cycle-closing interior store maintains (I5) DFVS
/// even if a GC executes inside the callee before returning to the caller.
#[no_mangle]
pub extern "C" fn talqor_sscc_enter_inline_mut(root: i64, slot_offset: i64, num_slots: i64) {
    if runtime_cycle_collector_mode() != CYCLE_COLLECTOR_SSCC {
        return;
    }
    let _ = SSCC_STATE.try_with(|s| s.borrow_mut().enter_inline_mut());
    let _ = INLINE_MUT_PINNED_ROOTS.try_with(|v| v.borrow_mut().push(root));
    if root == 0 {
        return;
    }
    unsafe {
        record_witness_no_gc(TAG_OBJECT, root);
        if hazard_shadow_enabled() && is_cycle_capable_node(TAG_OBJECT, root) {
            hazard_shadow_note_inline_mut_root((TAG_OBJECT, root as usize));
        }
        if !is_node_in_compressed_scc(TAG_OBJECT, root) {
            return;
        }
        let header = &*(root as *const TalqorObjectHeader);
        let meta_ptr = header_meta_ptr(header.vtable_ptr);
        if meta_ptr.is_null() {
            return;
        }
        let meta = &*meta_ptr;
        let total_slots = meta.num_slots.max(0) as usize;
        if total_slots == 0 {
            return;
        }
        let whole_obj = slot_offset < 0 || num_slots < 0 || num_slots >= u32::MAX as i64;
        let start = if whole_obj {
            0
        } else {
            (slot_offset.max(0) as usize).min(total_slots)
        };
        let end = if whole_obj {
            total_slots
        } else {
            start.saturating_add(num_slots as usize).min(total_slots)
        };
        let vals = obj_slots_ptr(root);
        let has_dyn = (meta.flags & META_HAS_DYNAMIC_TAGS) != 0;
        let static_tags = if has_dyn {
            std::ptr::null()
        } else {
            meta_static_tags_ptr(meta_ptr)
        };
        let mut i = start;
        while i < end {
            if !has_dyn && *static_tags.add(i) == SLOT_TAG_DYNAMIC_PAYLOAD {
                let v = *vals.add(i);
                if v != 0 && i + 1 < total_slots {
                    let rt_tag = *vals.add(i + 1);
                    if rt_tag != TAG_WEAK && is_cycle_capable_elem_tag(rt_tag) {
                        record_witness_no_gc(rt_tag, v);
                    }
                }
                i += 2;
                continue;
            }
            let v = *vals.add(i);
            if v != 0 {
                let t = obj_slot_effective_tag(vals, meta, total_slots, i);
                if t != TAG_WEAK && is_cycle_capable_elem_tag(t) {
                    record_witness_no_gc(t, v);
                }
            }
            i += 1;
        }
    }
}

/// Post-call companion to `talqor_sscc_enter_inline_mut` (unpins root & re-enables `--sscc-compress-scc`).
#[no_mangle]
pub extern "C" fn talqor_sscc_exit_inline_mut() {
    if runtime_cycle_collector_mode() != CYCLE_COLLECTOR_SSCC {
        return;
    }
    let _ = INLINE_MUT_PINNED_ROOTS.try_with(|v| {
        let _ = v.borrow_mut().pop();
    });
    let _ = SSCC_STATE.try_with(|s| s.borrow_mut().exit_inline_mut());
}

#[inline]
fn remove_purple_key(key: (i64, usize)) {
    let removed = PURPLE_ROOTS
        .try_with(|buf| {
            let (new_len, rem) = buf.borrow_mut().remove(key);
            let _ = PURPLE_COUNT.try_with(|c| c.set(new_len));
            rem
        })
        .unwrap_or(false);
    if removed {
        counter_inc(&PURPLE_UNBUFFERED_ON_FREE);
    }
}

#[inline]
fn remove_gc_root_key_on_drop(key: (i64, usize)) {
    if is_sscc_family_mode(runtime_cycle_collector_mode()) {
        let (removed, w_empty) = SSCC_STATE
            .try_with(|s| {
                let mut st = s.borrow_mut();
                let rem = st.remove_any(key);
                (rem, st.total_len() == 0)
            })
            .unwrap_or((false, false));
        if removed {
            counter_inc(&SSCC_WITNESS_UNBUFFERED_ON_ARC_FREE);
            if w_empty {
                let _ = SSCC_TOTAL_ALLOC_BYTES_SINCE_GC.try_with(|c| c.set(0));
            }
        }
        if runtime_sscc_diag_cycles() {
            let _ = SSCC_DIAG.try_with(|d| d.borrow_mut().remove_witness(key));
        }
    } else {
        remove_purple_key(key);
    }
}

#[inline]
unsafe fn invalidate_weak_target(target_ptr: i64) {
    if target_ptr == 0 {
        return;
    }
    let header = &mut *(target_ptr as *mut TalqorObjectHeader);
    if (header.vtable_ptr & HDR_VTABLE_FLAG_HAS_WEAK) == 0 {
        return;
    }
    header.vtable_ptr &= !HDR_VTABLE_FLAG_HAS_WEAK;
    let maybe_cb = WEAK_TARGETS
        .try_with(|map| map.borrow_mut().remove(&(target_ptr as usize)))
        .ok()
        .flatten();
    if let Some(cb_ptr) = maybe_cb {
        (*cb_ptr).target_ptr = 0;
        if (*cb_ptr).weak_count <= 0 {
            note_arc_deallocation();
            drop(Box::from_raw(cb_ptr));
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_weak_downgrade(target_ptr: i64) -> i64 {
    if target_ptr == 0 {
        return 0;
    }
    WEAK_TARGETS.with(|map| {
        let mut guard = map.borrow_mut();
        if let Some(&cb_ptr) = guard.get(&(target_ptr as usize)) {
            unsafe {
                (*cb_ptr).weak_count += 1;
            }
            counter_inc(&ARC_RETAIN_CALLS);
            return cb_ptr as i64;
        }
        note_allocation(size_of::<WeakControlBlock>());
        let cb_ptr = Box::into_raw(Box::new(WeakControlBlock {
            target_ptr,
            weak_count: 1,
        }));
        guard.insert(target_ptr as usize, cb_ptr);
        unsafe {
            (*(target_ptr as *mut TalqorObjectHeader)).vtable_ptr |= HDR_VTABLE_FLAG_HAS_WEAK;
        }
        cb_ptr as i64
    })
}

#[no_mangle]
pub extern "C" fn talqor_weak_load(cb_ptr: i64) -> i64 {
    if cb_ptr == 0 {
        return 0;
    }
    unsafe {
        let target_ptr = (*(cb_ptr as *const WeakControlBlock)).target_ptr;
        if target_ptr == 0 {
            return 0;
        }
        let header = &mut *(target_ptr as *mut TalqorObjectHeader);
        if header.ref_count <= 0 {
            return 0;
        }
        header.ref_count += 1;
        counter_inc(&ARC_RETAIN_CALLS);
        target_ptr
    }
}

#[no_mangle]
pub extern "C" fn talqor_obj_load_weak(obj_ptr: i64, byte_offset: i64, check_null: i64) -> i64 {
    if obj_ptr == 0 {
        if check_null != 0 {
            talqor_null_obj_error();
        }
        return 0;
    }
    let cb_ptr = unsafe {
        let slot = (obj_ptr as *const u8).offset(byte_offset as isize) as *const i64;
        *slot
    };
    talqor_weak_load(cb_ptr)
}

#[no_mangle]
pub extern "C" fn talqor_obj_store_weak(
    obj_ptr: i64,
    byte_offset: i64,
    target_ptr: i64,
    check_null: i64,
) {
    let _defer = GcDeferGuard::enter();
    if obj_ptr == 0 {
        if check_null != 0 {
            talqor_null_obj_error();
        }
        return;
    }
    let new_cb = talqor_weak_downgrade(target_ptr);
    unsafe {
        let slot = (obj_ptr as *mut u8).offset(byte_offset as isize) as *mut i64;
        let old_cb = *slot;
        *slot = new_cb;
        if old_cb != 0 {
            talqor_arc_release(TAG_WEAK, old_cb);
        }
    }
}

#[inline(always)]
unsafe fn is_node_gc_buffered(tag: i64, ptr: i64) -> bool {
    match tag {
        TAG_OBJECT => {
            ((*(ptr as *const TalqorObjectHeader)).vtable_ptr & HDR_VTABLE_FLAG_PURPLE) != 0
        }
        TAG_LIST => (*(ptr as *const TalqorList)).is_gc_buffered(),
        TAG_TUPLE => ((*(ptr as *const TalqorTuple)).gc_flags & GC_FLAG_BUFFERED) != 0,
        TAG_DICT => ((*(ptr as *const TalqorDict)).gc_flags & GC_FLAG_BUFFERED) != 0,
        TAG_CLOSURE => ((*(ptr as *const TalqorClosure)).gc_flags & GC_FLAG_BUFFERED) != 0,
        TAG_ITERATOR => ((*(ptr as *const TalqorIterator)).gc_flags & GC_FLAG_BUFFERED) != 0,
        TAG_TASK => ((*(ptr as *const TalqorTask)).gc_flags & GC_FLAG_BUFFERED) != 0,
        _ => false,
    }
}

#[inline(always)]
unsafe fn set_node_gc_buffered(tag: i64, ptr: i64, buffered: bool) {
    match tag {
        TAG_OBJECT => {
            let hdr = &mut *(ptr as *mut TalqorObjectHeader);
            if buffered {
                hdr.vtable_ptr |= HDR_VTABLE_FLAG_PURPLE;
            } else {
                hdr.vtable_ptr &= !HDR_VTABLE_FLAG_PURPLE;
            }
        }
        TAG_LIST => (*(ptr as *mut TalqorList)).set_gc_buffered(buffered),
        TAG_TUPLE => {
            let f = &mut (*(ptr as *mut TalqorTuple)).gc_flags;
            if buffered {
                *f |= GC_FLAG_BUFFERED;
            } else {
                *f &= !GC_FLAG_BUFFERED;
            }
        }
        TAG_DICT => {
            let f = &mut (*(ptr as *mut TalqorDict)).gc_flags;
            if buffered {
                *f |= GC_FLAG_BUFFERED;
            } else {
                *f &= !GC_FLAG_BUFFERED;
            }
        }
        TAG_CLOSURE => {
            let f = &mut (*(ptr as *mut TalqorClosure)).gc_flags;
            if buffered {
                *f |= GC_FLAG_BUFFERED;
            } else {
                *f &= !GC_FLAG_BUFFERED;
            }
        }
        TAG_ITERATOR => {
            let f = &mut (*(ptr as *mut TalqorIterator)).gc_flags;
            if buffered {
                *f |= GC_FLAG_BUFFERED;
            } else {
                *f &= !GC_FLAG_BUFFERED;
            }
        }
        TAG_TASK => {
            let f = &mut (*(ptr as *mut TalqorTask)).gc_flags;
            if buffered {
                *f |= GC_FLAG_BUFFERED;
            } else {
                *f &= !GC_FLAG_BUFFERED;
            }
        }
        _ => {}
    }
}

#[inline(always)]
unsafe fn set_node_in_old(tag: i64, ptr: i64, in_old: bool) {
    match tag {
        TAG_LIST => {
            let f = &mut (*(ptr as *mut TalqorList)).flags;
            if in_old {
                *f |= LIST_FLAG_IN_OLD_WITNESS;
            } else {
                *f &= !LIST_FLAG_IN_OLD_WITNESS;
            }
        }
        TAG_TUPLE => {
            let f = &mut (*(ptr as *mut TalqorTuple)).gc_flags;
            if in_old {
                *f |= GC_FLAG_IN_OLD;
            } else {
                *f &= !GC_FLAG_IN_OLD;
            }
        }
        TAG_DICT => {
            let f = &mut (*(ptr as *mut TalqorDict)).gc_flags;
            if in_old {
                *f |= GC_FLAG_IN_OLD;
            } else {
                *f &= !GC_FLAG_IN_OLD;
            }
        }
        TAG_CLOSURE => {
            let f = &mut (*(ptr as *mut TalqorClosure)).gc_flags;
            if in_old {
                *f |= GC_FLAG_IN_OLD;
            } else {
                *f &= !GC_FLAG_IN_OLD;
            }
        }
        TAG_ITERATOR => {
            let f = &mut (*(ptr as *mut TalqorIterator)).gc_flags;
            if in_old {
                *f |= GC_FLAG_IN_OLD;
            } else {
                *f &= !GC_FLAG_IN_OLD;
            }
        }
        TAG_TASK => {
            let f = &mut (*(ptr as *mut TalqorTask)).gc_flags;
            if in_old {
                *f |= GC_FLAG_IN_OLD;
            } else {
                *f &= !GC_FLAG_IN_OLD;
            }
        }
        _ => {}
    }
}

#[inline(always)]
unsafe fn is_node_in_compressed_scc(tag: i64, ptr: i64) -> bool {
    if ptr == 0
        || runtime_cycle_collector_mode() != CYCLE_COLLECTOR_SSCC
        || !runtime_sscc_compress_scc()
    {
        return false;
    }
    match tag {
        TAG_OBJECT => {
            ((*(ptr as *const TalqorObjectHeader)).vtable_ptr & HDR_VTABLE_FLAG_IN_COMPRESSED_SCC)
                != 0
        }
        TAG_LIST => ((*(ptr as *const TalqorList)).flags & LIST_FLAG_IN_COMPRESSED_SCC) != 0,
        TAG_TUPLE => ((*(ptr as *const TalqorTuple)).gc_flags & GC_FLAG_IN_COMPRESSED_SCC) != 0,
        TAG_DICT => ((*(ptr as *const TalqorDict)).gc_flags & GC_FLAG_IN_COMPRESSED_SCC) != 0,
        TAG_CLOSURE => ((*(ptr as *const TalqorClosure)).gc_flags & GC_FLAG_IN_COMPRESSED_SCC) != 0,
        TAG_ITERATOR => {
            ((*(ptr as *const TalqorIterator)).gc_flags & GC_FLAG_IN_COMPRESSED_SCC) != 0
        }
        TAG_TASK => ((*(ptr as *const TalqorTask)).gc_flags & GC_FLAG_IN_COMPRESSED_SCC) != 0,
        _ => false,
    }
}

#[inline(always)]
unsafe fn set_node_in_compressed_scc(tag: i64, ptr: i64, compressed: bool) {
    match tag {
        TAG_OBJECT => {
            let hdr = &mut *(ptr as *mut TalqorObjectHeader);
            if compressed {
                hdr.vtable_ptr |= HDR_VTABLE_FLAG_IN_COMPRESSED_SCC;
            } else {
                hdr.vtable_ptr &= !HDR_VTABLE_FLAG_IN_COMPRESSED_SCC;
            }
        }
        TAG_LIST => {
            let f = &mut (*(ptr as *mut TalqorList)).flags;
            if compressed {
                *f |= LIST_FLAG_IN_COMPRESSED_SCC;
            } else {
                *f &= !LIST_FLAG_IN_COMPRESSED_SCC;
            }
        }
        TAG_TUPLE => {
            let f = &mut (*(ptr as *mut TalqorTuple)).gc_flags;
            if compressed {
                *f |= GC_FLAG_IN_COMPRESSED_SCC;
            } else {
                *f &= !GC_FLAG_IN_COMPRESSED_SCC;
            }
        }
        TAG_DICT => {
            let f = &mut (*(ptr as *mut TalqorDict)).gc_flags;
            if compressed {
                *f |= GC_FLAG_IN_COMPRESSED_SCC;
            } else {
                *f &= !GC_FLAG_IN_COMPRESSED_SCC;
            }
        }
        TAG_CLOSURE => {
            let f = &mut (*(ptr as *mut TalqorClosure)).gc_flags;
            if compressed {
                *f |= GC_FLAG_IN_COMPRESSED_SCC;
            } else {
                *f &= !GC_FLAG_IN_COMPRESSED_SCC;
            }
        }
        TAG_ITERATOR => {
            let f = &mut (*(ptr as *mut TalqorIterator)).gc_flags;
            if compressed {
                *f |= GC_FLAG_IN_COMPRESSED_SCC;
            } else {
                *f &= !GC_FLAG_IN_COMPRESSED_SCC;
            }
        }
        TAG_TASK => {
            let f = &mut (*(ptr as *mut TalqorTask)).gc_flags;
            if compressed {
                *f |= GC_FLAG_IN_COMPRESSED_SCC;
            } else {
                *f &= !GC_FLAG_IN_COMPRESSED_SCC;
            }
        }
        _ => {}
    }
}

#[inline]
unsafe fn is_cycle_capable_node(tag: i64, ptr: i64) -> bool {
    if ptr == 0 {
        return false;
    }
    match tag {
        TAG_OBJECT => {
            let header = &*(ptr as *const TalqorObjectHeader);
            let meta_ptr = header_meta_ptr(header.vtable_ptr);
            if meta_ptr.is_null() {
                return false;
            }
            let flags = (*meta_ptr).flags;
            (flags & (META_MAY_CYCLE | META_HAS_DYNAMIC_TAGS)) != 0
        }
        TAG_LIST => {
            let list = &*(ptr as *const TalqorList);
            list.has_tags() || is_cycle_capable_elem_tag(list.elem_tag)
        }
        TAG_DICT | TAG_TUPLE | TAG_TASK => true,
        TAG_CLOSURE => {
            let c = &*(ptr as *const TalqorClosure);
            !c.captures.is_empty()
        }
        TAG_ITERATOR => (*(ptr as *const TalqorIterator)).list_ptr != 0,
        _ => false,
    }
}

#[inline]
fn insert_purple_root_and_maybe_collect(key: (i64, usize)) {
    let (new_len, inserted) = PURPLE_ROOTS
        .try_with(|buf| {
            let (len, ins) = buf.borrow_mut().insert(key);
            let _ = PURPLE_COUNT.try_with(|c| c.set(len));
            (len, ins)
        })
        .unwrap_or((0, false));
    if inserted {
        counter_inc(&PURPLE_ENQUEUED);
        counter_inc(&WITNESS_INSERTIONS);
    }
    if !unified_gc_budget_active() && new_len >= effective_gc_purple_threshold() {
        request_auto_gc(PendingGcKind::Major);
    }
}

#[inline]
unsafe fn maybe_buffer_purple_candidate(tag: i64, ptr: i64) {
    counter_inc(&WITNESS_CHECKS);
    if is_node_gc_buffered(tag, ptr) {
        counter_inc(&PURPLE_ALREADY_BUFFERED);
        return;
    }
    if !is_cycle_capable_node(tag, ptr) {
        return;
    }
    set_node_gc_buffered(tag, ptr, true);
    insert_purple_root_and_maybe_collect((tag, ptr as usize));
}

#[inline(always)]
unsafe fn unbuffer_gc_root_on_drop(tag: i64, ptr: i64) {
    let key = (tag, ptr as usize);
    gc_counters_note_node_freed(key);
    oracle_note_node_freed(key);
    live_cyc_note_node_freed(key);
    note_cascade_node_freed(key);
    if is_node_gc_buffered(tag, ptr) {
        set_node_gc_buffered(tag, ptr, false);
        set_node_in_old(tag, ptr, false);
        remove_gc_root_key_on_drop(key);
    } else if runtime_cycle_collector_mode() == CYCLE_COLLECTOR_SSCC && runtime_sscc_diag_cycles() {
        let _ = SSCC_DIAG.try_with(|d| d.borrow_mut().remove_witness(key));
    }
}

#[inline]
unsafe fn current_strong_ref_count(tag: i64, ptr: usize) -> i64 {
    match tag {
        TAG_OBJECT => (*(ptr as *const TalqorObjectHeader)).ref_count,
        TAG_LIST => (*(ptr as *const TalqorList)).ref_count,
        TAG_TUPLE => (*(ptr as *const TalqorTuple)).ref_count,
        TAG_DICT => (*(ptr as *const TalqorDict)).ref_count,
        TAG_CLOSURE => (*(ptr as *const TalqorClosure)).ref_count,
        TAG_ITERATOR => (*(ptr as *const TalqorIterator)).ref_count,
        TAG_TASK => (*(ptr as *const TalqorTask)).ref_count,
        _ => 0,
    }
}

unsafe fn for_each_strong_cycle_edge(tag: i64, ptr: usize, mut visit: impl FnMut(i64, usize)) {
    match tag {
        TAG_OBJECT => {
            let header = &*(ptr as *const TalqorObjectHeader);
            let meta_ptr = header_meta_ptr(header.vtable_ptr);
            if meta_ptr.is_null() {
                return;
            }
            let meta = &*meta_ptr;
            let num_slots = meta.num_slots.max(0) as usize;
            let flags = meta.flags;
            if (flags & META_HAS_DYNAMIC_TAGS) != 0 {
                let vals = obj_slots_ptr(ptr as i64);
                let tags = vals.add(num_slots);
                for i in 0..num_slots {
                    let v = *vals.add(i);
                    if v != 0 {
                        let t = *tags.add(i);
                        if t != TAG_WEAK && is_cycle_capable_node(t, v) {
                            visit(t, v as usize);
                        }
                    }
                }
            } else if (flags & META_NO_ARC_SLOTS) == 0 {
                let vals = obj_slots_ptr(ptr as i64);
                let static_tags = meta_static_tags_ptr(meta_ptr);
                let mut i = 0;
                while i < num_slots {
                    let st = *static_tags.add(i);
                    let v = *vals.add(i);
                    if st == SLOT_TAG_DYNAMIC_PAYLOAD {
                        if v != 0 && i + 1 < num_slots {
                            let rt_tag = *vals.add(i + 1);
                            if rt_tag != TAG_WEAK && is_cycle_capable_node(rt_tag, v) {
                                visit(rt_tag, v as usize);
                            }
                        }
                        i += 2;
                        continue;
                    } else if st != TAG_WEAK && v != 0 && is_cycle_capable_node(st, v) {
                        visit(st, v as usize);
                    }
                    i += 1;
                }
            }
        }
        TAG_LIST => {
            let list = &*(ptr as *const TalqorList);
            let len = (list.len.max(0) as usize).min(list.cap.max(0) as usize);
            if list.has_tags() {
                for i in 0..len {
                    let ev = *list.data_ptr.add(i);
                    let et = *list_tags_ptr(list).add(i) as i64;
                    if ev != 0 && et != TAG_WEAK && is_cycle_capable_node(et, ev) {
                        visit(et, ev as usize);
                    }
                }
            } else if is_cycle_capable_elem_tag(list.elem_tag) {
                let et = list.elem_tag;
                for i in 0..len {
                    let ev = *list.data_ptr.add(i);
                    if ev != 0 && is_cycle_capable_node(et, ev) {
                        visit(et, ev as usize);
                    }
                }
            }
        }
        TAG_TUPLE => {
            let tup = &*(ptr as *const TalqorTuple);
            for (&et, &ev) in tup.tags.iter().zip(&tup.data) {
                if ev != 0 && et != TAG_WEAK && is_cycle_capable_node(et, ev) {
                    visit(et, ev as usize);
                }
            }
        }
        TAG_DICT => {
            let dict = &*(ptr as *const TalqorDict);
            for (&vt, &vv) in dict.value_tags.iter().zip(&dict.value_data) {
                if vv != 0 && vt != TAG_WEAK && is_cycle_capable_node(vt, vv) {
                    visit(vt, vv as usize);
                }
            }
        }
        TAG_CLOSURE => {
            let closure = &*(ptr as *const TalqorClosure);
            for (&ct, &cv) in closure.capture_tags.iter().zip(&closure.captures) {
                if cv != 0 && ct != TAG_WEAK && is_cycle_capable_node(ct, cv) {
                    visit(ct, cv as usize);
                }
            }
        }
        TAG_ITERATOR => {
            let iter = &*(ptr as *const TalqorIterator);
            if iter.list_ptr != 0 && is_cycle_capable_node(TAG_LIST, iter.list_ptr) {
                visit(TAG_LIST, iter.list_ptr as usize);
            }
        }
        TAG_TASK => {
            let task = &*(ptr as *const TalqorTask);
            if task.result_val != 0
                && task.result_tag != TAG_WEAK
                && is_cycle_capable_node(task.result_tag, task.result_val)
            {
                visit(task.result_tag, task.result_val as usize);
            }
            if task.error_val != 0
                && task.error_tag != TAG_WEAK
                && is_cycle_capable_node(task.error_tag, task.error_val)
            {
                visit(task.error_tag, task.error_val as usize);
            }
            for (&st, &sv) in task.local_ptr_tags.iter().zip(&task.local_ptr_values) {
                if sv != 0 && st != TAG_WEAK && is_cycle_capable_node(st, sv) {
                    visit(st, sv as usize);
                }
            }
            if task.awaiting != 0 {
                visit(TAG_TASK, task.awaiting as usize);
            }
        }
        _ => {}
    }
}

/// Returns `(has_out_edge, slots_or_edges_inspected)` implementing the `P_r^{casc+}` out-degree
/// filter (`deg^+_{G_cyc}(u) >= 1`, SPEC.md Theorem 4B) with immediate short-circuit on the first
/// outgoing strong edge into `V_cyc` and exact inspection accounting for Experiment 3.
#[inline]
unsafe fn has_strong_cycle_out_edge_counted(tag: i64, ptr: usize) -> (bool, u64) {
    let mut inspected: u64 = 0;
    match tag {
        TAG_OBJECT => {
            let header = &*(ptr as *const TalqorObjectHeader);
            let meta_ptr = header_meta_ptr(header.vtable_ptr);
            if meta_ptr.is_null() {
                return (false, 0);
            }
            let meta = &*meta_ptr;
            let num_slots = meta.num_slots.max(0) as usize;
            let flags = meta.flags;
            if (flags & META_HAS_DYNAMIC_TAGS) != 0 {
                let vals = obj_slots_ptr(ptr as i64);
                let tags = vals.add(num_slots);
                for i in 0..num_slots {
                    inspected = inspected.saturating_add(1);
                    let v = *vals.add(i);
                    if v != 0 {
                        let t = *tags.add(i);
                        if t != TAG_WEAK && is_cycle_capable_node(t, v) {
                            return (true, inspected);
                        }
                    }
                }
            } else if (flags & META_NO_ARC_SLOTS) == 0 {
                let vals = obj_slots_ptr(ptr as i64);
                let static_tags = meta_static_tags_ptr(meta_ptr);
                let mut i = 0;
                while i < num_slots {
                    let st = *static_tags.add(i);
                    let v = *vals.add(i);
                    if st == SLOT_TAG_DYNAMIC_PAYLOAD {
                        inspected = inspected.saturating_add(1);
                        if v != 0 && i + 1 < num_slots {
                            let rt_tag = *vals.add(i + 1);
                            if rt_tag != TAG_WEAK && is_cycle_capable_node(rt_tag, v) {
                                return (true, inspected);
                            }
                        }
                        i += 2;
                        continue;
                    } else if is_arc_tag(st) && st != TAG_WEAK {
                        inspected = inspected.saturating_add(1);
                        if v != 0 && is_cycle_capable_node(st, v) {
                            return (true, inspected);
                        }
                    }
                    i += 1;
                }
            }
            (false, inspected)
        }
        TAG_LIST => {
            let list = &*(ptr as *const TalqorList);
            let len = (list.len.max(0) as usize).min(list.cap.max(0) as usize);
            if list.has_tags() {
                for i in 0..len {
                    inspected = inspected.saturating_add(1);
                    let ev = *list.data_ptr.add(i);
                    let et = *list_tags_ptr(list).add(i) as i64;
                    if ev != 0 && et != TAG_WEAK && is_cycle_capable_node(et, ev) {
                        return (true, inspected);
                    }
                }
            } else if is_cycle_capable_elem_tag(list.elem_tag) {
                let et = list.elem_tag;
                for i in 0..len {
                    inspected = inspected.saturating_add(1);
                    let ev = *list.data_ptr.add(i);
                    if ev != 0 && is_cycle_capable_node(et, ev) {
                        return (true, inspected);
                    }
                }
            }
            (false, inspected)
        }
        TAG_TUPLE => {
            let tup = &*(ptr as *const TalqorTuple);
            for (&et, &ev) in tup.tags.iter().zip(&tup.data) {
                inspected = inspected.saturating_add(1);
                if ev != 0 && et != TAG_WEAK && is_cycle_capable_node(et, ev) {
                    return (true, inspected);
                }
            }
            (false, inspected)
        }
        TAG_DICT => {
            let dict = &*(ptr as *const TalqorDict);
            for (&vt, &vv) in dict.value_tags.iter().zip(&dict.value_data) {
                inspected = inspected.saturating_add(1);
                if vv != 0 && vt != TAG_WEAK && is_cycle_capable_node(vt, vv) {
                    return (true, inspected);
                }
            }
            (false, inspected)
        }
        TAG_CLOSURE => {
            let closure = &*(ptr as *const TalqorClosure);
            for (&ct, &cv) in closure.capture_tags.iter().zip(&closure.captures) {
                inspected = inspected.saturating_add(1);
                if cv != 0 && ct != TAG_WEAK && is_cycle_capable_node(ct, cv) {
                    return (true, inspected);
                }
            }
            (false, inspected)
        }
        TAG_ITERATOR => {
            let iter = &*(ptr as *const TalqorIterator);
            inspected = 1;
            if iter.list_ptr != 0 && is_cycle_capable_node(TAG_LIST, iter.list_ptr) {
                (true, inspected)
            } else {
                (false, inspected)
            }
        }
        TAG_TASK => {
            let task = &*(ptr as *const TalqorTask);
            inspected = inspected.saturating_add(1);
            if task.result_val != 0
                && task.result_tag != TAG_WEAK
                && is_cycle_capable_node(task.result_tag, task.result_val)
            {
                return (true, inspected);
            }
            inspected = inspected.saturating_add(1);
            if task.error_val != 0
                && task.error_tag != TAG_WEAK
                && is_cycle_capable_node(task.error_tag, task.error_val)
            {
                return (true, inspected);
            }
            for (&st, &sv) in task.local_ptr_tags.iter().zip(&task.local_ptr_values) {
                inspected = inspected.saturating_add(1);
                if sv != 0 && st != TAG_WEAK && is_cycle_capable_node(st, sv) {
                    return (true, inspected);
                }
            }
            inspected = inspected.saturating_add(1);
            if task.awaiting != 0 {
                return (true, inspected);
            }
            (false, inspected)
        }
        _ => (false, 0),
    }
}

/// Returns `true` iff node `(tag, ptr)` has at least one outgoing strong edge into `V_cyc`
/// (`deg^+_{G_cyc}(u) >= 1`), implementing the `P_r^{casc+}` filter of SPEC.md Theorem 4B.
#[inline]
unsafe fn has_strong_cycle_out_edge(tag: i64, ptr: usize) -> bool {
    has_strong_cycle_out_edge_counted(tag, ptr).0
}

unsafe fn unlink_white_node_slots(
    tag: i64,
    ptr: usize,
    mut is_white: impl FnMut((i64, usize)) -> bool,
    external_releases: &mut Vec<(i64, i64)>,
) {
    match tag {
        TAG_OBJECT => {
            let header = &*(ptr as *const TalqorObjectHeader);
            let meta_ptr = header_meta_ptr(header.vtable_ptr);
            if meta_ptr.is_null() {
                return;
            }
            let meta = &*meta_ptr;
            let num_slots = meta.num_slots.max(0) as usize;
            let flags = meta.flags;
            if (flags & META_HAS_DYNAMIC_TAGS) != 0 {
                let vals = obj_slots_mut_ptr(ptr as i64);
                let tags = vals.add(num_slots);
                for i in 0..num_slots {
                    let v = *vals.add(i);
                    let t = *tags.add(i);
                    *vals.add(i) = 0;
                    *tags.add(i) = TAG_NONE;
                    if v != 0 && is_arc_tag(t) && !is_white((t, v as usize)) {
                        external_releases.push((t, v));
                    }
                }
            } else if (flags & META_NO_ARC_SLOTS) == 0 {
                let vals = obj_slots_mut_ptr(ptr as i64);
                let static_tags = meta_static_tags_ptr(meta_ptr);
                let mut i = 0;
                while i < num_slots {
                    let st = *static_tags.add(i);
                    let v = *vals.add(i);
                    if st == SLOT_TAG_DYNAMIC_PAYLOAD {
                        let rt_tag = if i + 1 < num_slots {
                            *vals.add(i + 1)
                        } else {
                            TAG_NONE
                        };
                        *vals.add(i) = 0;
                        if i + 1 < num_slots {
                            *vals.add(i + 1) = TAG_NONE;
                        }
                        if v != 0 && is_arc_tag(rt_tag) && !is_white((rt_tag, v as usize)) {
                            external_releases.push((rt_tag, v));
                        }
                        i += 2;
                        continue;
                    } else if is_arc_tag(st) {
                        *vals.add(i) = 0;
                        if v != 0 && !is_white((st, v as usize)) {
                            external_releases.push((st, v));
                        }
                    }
                    i += 1;
                }
            }
        }
        TAG_LIST => {
            let list = &mut *(ptr as *mut TalqorList);
            let len = (list.len.max(0) as usize).min(list.cap.max(0) as usize);
            if list.has_tags() {
                for i in 0..len {
                    let ev = *list.data_ptr.add(i);
                    let et = *list_tags_ptr(list).add(i) as i64;
                    if ev != 0 && is_arc_tag(et) && !is_white((et, ev as usize)) {
                        external_releases.push((et, ev));
                    }
                }
            } else if is_arc_tag(list.elem_tag) {
                let et = list.elem_tag;
                for i in 0..len {
                    let ev = *list.data_ptr.add(i);
                    if ev != 0 && !is_white((et, ev as usize)) {
                        external_releases.push((et, ev));
                    }
                }
            }
            list.len = 0;
        }
        TAG_TUPLE => {
            let tup = &mut *(ptr as *mut TalqorTuple);
            for (&et, &ev) in tup.tags.iter().zip(&tup.data) {
                if ev != 0 && is_arc_tag(et) && !is_white((et, ev as usize)) {
                    external_releases.push((et, ev));
                }
            }
            tup.data.clear();
            tup.tags.clear();
        }
        TAG_DICT => {
            let dict = &mut *(ptr as *mut TalqorDict);
            for (&vt, &vv) in dict.value_tags.iter().zip(&dict.value_data) {
                if vv != 0 && is_arc_tag(vt) && !is_white((vt, vv as usize)) {
                    external_releases.push((vt, vv));
                }
            }
            dict.keys.clear();
            dict.value_tags.clear();
            dict.value_data.clear();
        }
        TAG_CLOSURE => {
            let closure = &mut *(ptr as *mut TalqorClosure);
            for (&ct, &cv) in closure.capture_tags.iter().zip(&closure.captures) {
                if cv != 0 && is_arc_tag(ct) && !is_white((ct, cv as usize)) {
                    external_releases.push((ct, cv));
                }
            }
            closure.captures.clear();
            closure.capture_tags.clear();
        }
        TAG_ITERATOR => {
            let iter = &mut *(ptr as *mut TalqorIterator);
            let lp = iter.list_ptr;
            iter.list_ptr = 0;
            if lp != 0 && !is_white((TAG_LIST, lp as usize)) {
                external_releases.push((TAG_LIST, lp));
            }
        }
        TAG_TASK => {
            let task = &mut *(ptr as *mut TalqorTask);
            let rt = task.result_tag;
            let rv = task.result_val;
            task.result_tag = TAG_NONE;
            task.result_val = 0;
            if rv != 0 && is_arc_tag(rt) && !is_white((rt, rv as usize)) {
                external_releases.push((rt, rv));
            }
            let et = task.error_tag;
            let ev = task.error_val;
            task.error_tag = TAG_NONE;
            task.error_val = 0;
            if ev != 0 && is_arc_tag(et) && !is_white((et, ev as usize)) {
                external_releases.push((et, ev));
            }
            for (&st, &sv) in task.local_ptr_tags.iter().zip(&task.local_ptr_values) {
                if sv != 0 && is_arc_tag(st) && !is_white((st, sv as usize)) {
                    external_releases.push((st, sv));
                }
            }
            task.local_ptr_tags.clear();
            task.local_ptr_values.clear();
            let child = task.awaiting;
            task.awaiting = 0;
            if child != 0 && !is_white((TAG_TASK, child as usize)) {
                external_releases.push((TAG_TASK, child));
            }
            if task.io_state != 0 {
                let io = task.io_state;
                task.io_state = 0;
                drop(Box::from_raw(
                    io as *mut std::sync::Arc<std::sync::Mutex<TalqorIoReadLineState>>,
                ));
            }
        }
        _ => {}
    }
}

unsafe fn dealloc_white_node_shell(tag: i64, ptr: usize) -> usize {
    gc_counters_note_node_freed((tag, ptr));
    oracle_note_node_freed((tag, ptr));
    live_cyc_note_node_freed((tag, ptr));
    note_arc_deallocation();
    match tag {
        TAG_OBJECT => {
            let header = &*(ptr as *const TalqorObjectHeader);
            let meta_ptr = header_meta_ptr(header.vtable_ptr);
            let num_slots = (*meta_ptr).num_slots.max(0) as usize;
            let flags = (*meta_ptr).flags;
            if (flags & (META_MAY_CYCLE | META_HAS_DYNAMIC_TAGS)) != 0 {
                dec_live_cycle_capable();
            }
            if (flags & META_HAS_DYNAMIC_TAGS) != 0 {
                let (layout, _) = dynamic_object_layout(num_slots);
                let sz = layout.size();
                object_free(ptr as *mut u8, layout);
                sz
            } else {
                let layout = fixed_object_layout(num_slots);
                let sz = layout.size();
                object_free(ptr as *mut u8, layout);
                sz
            }
        }
        TAG_LIST => {
            unregister_live_list(ptr as i64);
            free_talqor_list_shell(ptr as *mut TalqorList)
        }
        TAG_TUPLE => {
            dec_live_cycle_capable();
            let tup = Box::from_raw(ptr as *mut TalqorTuple);
            let sz = size_of::<TalqorTuple>()
                .saturating_add(tup.data.capacity().saturating_mul(size_of::<i64>() * 2));
            drop(tup);
            sz
        }
        TAG_DICT => {
            dec_live_cycle_capable();
            let dict = Box::from_raw(ptr as *mut TalqorDict);
            let sz = size_of::<TalqorDict>()
                .saturating_add(dict.keys.capacity().saturating_mul(size_of::<String>()))
                .saturating_add(
                    dict.value_data
                        .capacity()
                        .saturating_mul(size_of::<i64>() * 2),
                );
            drop(dict);
            sz
        }
        TAG_CLOSURE => {
            dec_live_cycle_capable();
            let clo = Box::from_raw(ptr as *mut TalqorClosure);
            let sz = size_of::<TalqorClosure>()
                .saturating_add(clo.captures.capacity().saturating_mul(size_of::<i64>() * 2));
            drop(clo);
            sz
        }
        TAG_ITERATOR => {
            dec_live_cycle_capable();
            drop(Box::from_raw(ptr as *mut TalqorIterator));
            size_of::<TalqorIterator>()
        }
        TAG_TASK => {
            dec_live_cycle_capable();
            let task = Box::from_raw(ptr as *mut TalqorTask);
            let sz = task_allocation_bytes(task.local_i64_len, task.local_f64_len)
                .saturating_add(
                    task.local_ptr_values
                        .capacity()
                        .saturating_mul(size_of::<i64>() * 2),
                );
            drop(task);
            sz
        }
        _ => 0,
    }
}

/// Build a single-pass BFS-order contiguous CSR subgraph over all cycle-capable nodes
/// reachable from `drained_seeds` (marked `CSR_FLAG_DRAINED`) and optional `extra_seeds`
/// (dirty cascade seeds, not marked `CSR_FLAG_DRAINED`), symmetrically shared by `sscc` and `br-*`.
fn build_gc_subgraph_csr(
    drained_seeds: &[(i64, usize)],
    extra_seeds: &[(i64, usize)],
    check_old: bool,
) -> GcSubgraphCsr {
    let seed_cap = drained_seeds
        .len()
        .saturating_add(extra_seeds.len())
        .saturating_mul(2);
    let mut csr = GcSubgraphCsr::with_capacity(seed_cap);

    for &(tag, ptr) in drained_seeds {
        if let Some(&id) = csr.node_to_id.get(&(tag, ptr)) {
            csr.flags[id as usize] |= CSR_FLAG_DRAINED;
            continue;
        }
        let rc = unsafe { current_strong_ref_count(tag, ptr) };
        if rc > 0 && unsafe { is_cycle_capable_node(tag, ptr as i64) } {
            let id = csr.nodes.len() as u32;
            let mut f = CSR_FLAG_DRAINED;
            if check_old && unsafe { is_node_in_old_fast(tag, ptr) } {
                f |= CSR_FLAG_IN_OLD;
            }
            csr.nodes.push((tag, ptr));
            csr.trial_rc.push(rc);
            csr.flags.push(f);
            csr.node_to_id.insert((tag, ptr), id);
        }
    }

    for &(tag, ptr) in extra_seeds {
        if csr.node_to_id.contains_key(&(tag, ptr)) {
            continue;
        }
        let rc = unsafe { current_strong_ref_count(tag, ptr) };
        if rc > 0 && unsafe { is_cycle_capable_node(tag, ptr as i64) } {
            let id = csr.nodes.len() as u32;
            let f = if check_old && unsafe { is_node_in_old_fast(tag, ptr) } {
                CSR_FLAG_IN_OLD
            } else {
                0
            };
            csr.nodes.push((tag, ptr));
            csr.trial_rc.push(rc);
            csr.flags.push(f);
            csr.node_to_id.insert((tag, ptr), id);
        }
    }

    let mut cursor: usize = 0;
    while cursor < csr.nodes.len() {
        csr.offsets.push(csr.edges.len() as u32);
        let (utag, uptr) = csr.nodes[cursor];
        let u_id = cursor as u32;
        unsafe {
            for_each_strong_cycle_edge(utag, uptr, |wtag, wptr| {
                let key = (wtag, wptr);
                let v_id = match csr.node_to_id.entry(key) {
                    std::collections::hash_map::Entry::Occupied(occ) => *occ.get(),
                    std::collections::hash_map::Entry::Vacant(vac) => {
                        let vid = csr.nodes.len() as u32;
                        csr.nodes.push(key);
                        csr.trial_rc.push(current_strong_ref_count(wtag, wptr));
                        let f = if check_old && is_node_in_old_fast(wtag, wptr) {
                            CSR_FLAG_IN_OLD
                        } else {
                            0
                        };
                        csr.flags.push(f);
                        vac.insert(vid);
                        vid
                    }
                };
                csr.trial_rc[v_id as usize] -= 1;
                if v_id == u_id {
                    csr.flags[cursor] |= CSR_FLAG_SELF_LOOP;
                }
                csr.edges.push(v_id);
            });
        }
        cursor += 1;
    }
    csr.offsets.push(csr.edges.len() as u32);
    csr
}

/// Phase 2 Rescue Black directly over contiguous `GcSubgraphCsr` (zero hash lookups, zero edge callbacks).
/// Returns `(live_count, edges_traversed, rescue_queue)`.
fn rescue_black_csr(csr: &mut GcSubgraphCsr, profiling: bool) -> (usize, u64, Vec<u32>) {
    #[cfg(not(any(feature = "runtime-counters", test)))]
    let _ = profiling;
    #[cfg(not(any(feature = "runtime-counters", test)))]
    let profiling = false;
    let n = csr.nodes.len();
    let mut rescue_queue: Vec<u32> = Vec::new();
    let mut live_count: usize = 0;
    for id in 0..n {
        let trial_rc = csr.trial_rc[id];
        debug_assert!(
            trial_rc >= 0,
            "GC trial_rc underflow for node={:?} trial_rc={}",
            csr.nodes[id],
            trial_rc
        );
        if trial_rc > 0 {
            csr.flags[id] |= CSR_FLAG_LIVE;
            rescue_queue.push(id as u32);
            live_count += 1;
        }
    }
    let mut rescue_edges: u64 = 0;
    let mut head: usize = 0;
    while head < rescue_queue.len() {
        let u = rescue_queue[head] as usize;
        head += 1;
        let start = csr.offsets[u] as usize;
        let end = csr.offsets[u + 1] as usize;
        if profiling {
            rescue_edges = rescue_edges.saturating_add((end - start) as u64);
        }
        for &v in &csr.edges[start..end] {
            let vi = v as usize;
            if (csr.flags[vi] & CSR_FLAG_LIVE) == 0 {
                csr.flags[vi] |= CSR_FLAG_LIVE;
                rescue_queue.push(v);
                live_count += 1;
            }
        }
    }
    (live_count, rescue_edges, rescue_queue)
}

/// Verify the `W = C` invariant (`S_new ∪ S_old == LIVE_CYC_NODES`, `S_new ∩ S_old == ∅`, and
/// `IN_WITNESS` header bits set on all members) for `--cycle-collector=sscc-alloc-reg`.
/// Returns `(missing_from_w, extra_in_w, overlap_count)`.
pub fn debug_verify_alloc_reg_w_equals_c() -> (usize, usize, usize) {
    if !is_sscc_alloc_reg_mode(runtime_cycle_collector_mode()) || !live_cyc_tracking_enabled() {
        return (0, 0, 0);
    }
    let (s_new_vec, s_old_vec): (Vec<(i64, usize)>, Vec<(i64, usize)>) = SSCC_STATE
        .try_with(|s| {
            let st = s.borrow();
            (st.s_new.as_slice().to_vec(), st.s_old.as_slice().to_vec())
        })
        .unwrap_or_default();
    let s_new_set: SsccKeySet = s_new_vec.iter().copied().collect();
    let s_old_set: SsccKeySet = s_old_vec.iter().copied().collect();
    let overlap_count = s_new_set.iter().filter(|k| s_old_set.contains(*k)).count();

    let live_nodes: Vec<(i64, usize)> = LIVE_CYC_NODES
        .try_with(|m| m.borrow().keys().copied().collect())
        .unwrap_or_default();
    let mut live_set: SsccKeySet = SsccKeySet::default();
    let mut missing_from_w = 0usize;
    let mut missing_sample: Vec<(i64, usize)> = Vec::new();
    for k in live_nodes {
        let rc = unsafe { current_strong_ref_count(k.0, k.1) };
        let cyc = unsafe { is_cycle_capable_node(k.0, k.1 as i64) };
        if rc > 0 && cyc {
            live_set.insert(k);
            let in_w = s_new_set.contains(&k) || s_old_set.contains(&k);
            let hdr_buf = unsafe { is_node_gc_buffered(k.0, k.1 as i64) };
            if !in_w || !hdr_buf {
                missing_from_w += 1;
                if missing_sample.len() < 8 {
                    missing_sample.push(k);
                }
            }
        }
    }
    let mut extra_in_w = 0usize;
    let mut extra_sample: Vec<(i64, usize)> = Vec::new();
    for &k in s_new_vec.iter().chain(s_old_vec.iter()) {
        if !live_set.contains(&k) {
            extra_in_w += 1;
            if extra_sample.len() < 8 {
                extra_sample.push(k);
            }
        }
    }
    if !verify_rescan_report_enabled() {
        assert_eq!(
            overlap_count, 0,
            "sscc-alloc-reg W=C invariant failed: S_new ∩ S_old has {} overlapping node(s)",
            overlap_count
        );
        assert_eq!(
            missing_from_w, 0,
            "sscc-alloc-reg W=C invariant failed: {} live cycle-capable object(s) missing from W (s_new={}, s_old={}, live_c={}, sample={:?})",
            missing_from_w,
            s_new_vec.len(),
            s_old_vec.len(),
            live_set.len(),
            missing_sample,
        );
        assert_eq!(
            extra_in_w, 0,
            "sscc-alloc-reg W=C invariant failed: {} stale/extra witness(es) in W not in live C (s_new={}, s_old={}, live_c={}, sample={:?})",
            extra_in_w,
            s_new_vec.len(),
            s_old_vec.len(),
            live_set.len(),
            extra_sample,
        );
    }
    (missing_from_w, extra_in_w, overlap_count)
}

/// Independent non-mutating full-rescan postcondition verifier for Major GC
/// (`TALQOR_SSCC_VERIFY_FULL_RESCAN` / `TALQOR_VERIFY_RESCAN_REPORT_JSON`).
/// Seeds from ALL surviving witnesses `S_new ∪ S_old` PLUS all tracked live cycle-capable objects
/// `LIVE_CYC_NODES` (catching both dirty-seed omissions and missing-witness leaks under unsafe
/// hazard modes), executes independent Phases 1 + 2 (trial-RC & rescue) without mutating any
/// witness buffer or header bit, and verifies `reclaimed_extra == 0`.
fn verify_sscc_major_full_rescan() {
    let (mut all_seeds, s_new_len, s_old_len) = SSCC_STATE
        .try_with(|s| {
            let st = s.borrow();
            let sn = st.s_new.as_slice();
            let so = st.s_old.as_slice();
            let mut combined = Vec::with_capacity(sn.len() + so.len());
            combined.extend_from_slice(sn);
            combined.extend_from_slice(so);
            (combined, sn.len(), so.len())
        })
        .unwrap_or_default();
    if live_cyc_tracking_enabled() {
        let mut seen: SsccKeySet = all_seeds.iter().copied().collect();
        let _ = LIVE_CYC_NODES.try_with(|m| {
            for &k in m.borrow().keys() {
                if seen.insert(k) {
                    all_seeds.push(k);
                }
            }
        });
    }
    let (alloc_reg_missing, alloc_reg_extra, alloc_reg_overlap) =
        if is_sscc_alloc_reg_mode(runtime_cycle_collector_mode()) {
            debug_verify_alloc_reg_w_equals_c()
        } else {
            (0, 0, 0)
        };
    let res = verify_full_rescan_independent(
        &all_seeds,
        |(tag, ptr)| unsafe { current_strong_ref_count(tag, ptr) },
        |(tag, ptr)| unsafe { is_cycle_capable_node(tag, ptr as i64) },
        |(tag, ptr), visit| unsafe {
            for_each_strong_cycle_edge(tag, ptr, |wt, wp| visit((wt, wp)));
        },
    );
    note_sscc_verify_full_rescan_run();
    let reclaimed_extra = res.white_nodes.len();
    if verify_rescan_report_enabled() {
        verify_rescan_report_record(
            reclaimed_extra,
            res.dangling_witnesses.len(),
            res.underflow_nodes.len(),
            res.nodes_visited,
            res.live_count,
            s_new_len,
            s_old_len,
            alloc_reg_missing,
            alloc_reg_extra,
            alloc_reg_overlap,
        );
        return;
    }
    assert!(
        res.dangling_witnesses.is_empty(),
        "TALQOR_SSCC_VERIFY_FULL_RESCAN failed: {} dangling witness(es) with rc <= 0 after Major GC (sample={:?}, s_new={}, s_old={})",
        res.dangling_witnesses.len(),
        &res.dangling_witnesses[..res.dangling_witnesses.len().min(8)],
        s_new_len,
        s_old_len,
    );
    assert!(
        res.underflow_nodes.is_empty(),
        "TALQOR_SSCC_VERIFY_FULL_RESCAN failed: {} node(s) had trial_rc < 0 after Major GC (sample={:?}, s_new={}, s_old={})",
        res.underflow_nodes.len(),
        &res.underflow_nodes[..res.underflow_nodes.len().min(8)],
        s_new_len,
        s_old_len,
    );
    assert_eq!(
        reclaimed_extra,
        0,
        "TALQOR_SSCC_VERIFY_FULL_RESCAN failed: {} unreachable white cyclic node(s) remained after Major GC (visited={}, live={}, s_new={}, s_old={}, sample={:?})",
        reclaimed_extra,
        res.nodes_visited,
        res.live_count,
        s_new_len,
        s_old_len,
        &res.white_nodes[..res.white_nodes.len().min(8)],
    );
}

#[cfg(test)]
fn run_sscc_collect(is_major: bool) -> i64 {
    run_sscc_collect_with_trigger(is_major, GcTriggerKind::AutoMidRun)
}

fn run_sscc_collect_with_trigger(is_major: bool, trigger: GcTriggerKind) -> i64 {
    let already_in_gc = IN_GC.try_with(Cell::get).unwrap_or(true);
    if already_in_gc {
        return 0;
    }
    if GC_DEFER_DEPTH.try_with(Cell::get).unwrap_or(1) > 0
        || ARC_RELEASE_DEPTH.try_with(Cell::get).unwrap_or(1) > 0
    {
        record_pending_gc(if is_major {
            PendingGcKind::Major
        } else {
            PendingGcKind::Minor
        });
        return 0;
    }
    let _ = PENDING_GC_KIND.try_with(|p| {
        if is_major || p.get() == PendingGcKind::Minor {
            p.set(PendingGcKind::None);
        }
    });
    if is_major {
        let _ = SSCC_TOTAL_ALLOC_BYTES_SINCE_GC.try_with(|c| c.set(0));
    }
    let has_work = SSCC_STATE
        .try_with(|s| {
            let st = s.borrow();
            if is_major {
                st.total_len() > 0
            } else {
                !st.s_new.is_empty()
            }
        })
        .unwrap_or(false);
    if !has_work {
        if hazard_shadow_enabled() {
            hazard_shadow_check_cycles_on_live_heap();
        }
        if is_major && trigger != GcTriggerKind::ExitCleanup && snapshot_decomp_enabled() {
            run_snapshot_decomp_at_major_safepoint();
        }
        if is_major && (runtime_sscc_verify_full_rescan() || verify_rescan_report_enabled()) {
            verify_sscc_major_full_rescan();
        }
        return 0;
    }

    struct InGcGuard;
    impl Drop for InGcGuard {
        fn drop(&mut self) {
            let _ = IN_GC.try_with(|g| g.set(false));
        }
    }
    IN_GC.with(|g| g.set(true));
    let _gc_guard = InGcGuard;

    // Pre-GC non-destructive Fix-5A diagnostics execute strictly BEFORE starting `gc_start`
    // so offline simulation / shadow checks never inflate `collection_pauses_ns`.
    if hazard_shadow_enabled() {
        hazard_shadow_check_cycles_on_live_heap();
    }
    if snapshot_decomp_enabled() {
        if is_major && trigger != GcTriggerKind::ExitCleanup {
            run_snapshot_decomp_at_major_safepoint();
        } else if !is_major {
            snapshot_decomp_simulate_minor_step();
        }
    }

    let profiling = runtime_counters_enabled();
    let round_log = gc_round_log_enabled();
    let pause_log = pause_log_enabled();
    let track_stats = profiling || round_log;
    let gc_start = if track_stats || pause_log {
        Some(Instant::now())
    } else {
        None
    };
    let (alloc_idx_before, live_before, s_new_before, s_old_before) = if track_stats {
        let live = if round_log {
            LIVE_CYCLE_CAPABLE_OBJECTS.try_with(Cell::get).unwrap_or(0)
        } else {
            0
        };
        let (ai, sn, so) = SSCC_STATE
            .try_with(|s| {
                let st = s.borrow();
                (st.total_cycle_allocs, st.s_new.len(), st.s_old.len())
            })
            .unwrap_or((0, 0, 0));
        (ai, live, sn, so)
    } else {
        (0, 0, 0, 0)
    };
    if profiling {
        GC_COLLECTS.fetch_add(1, Ordering::Relaxed);
        if is_major {
            SSCC_MAJOR_COLLECTS.fetch_add(1, Ordering::Relaxed);
        } else {
            SSCC_MINOR_COLLECTS.fetch_add(1, Ordering::Relaxed);
        }
        SSCC_S_NEW_ENTRY_SUM.fetch_add(s_new_before as u64, Ordering::Relaxed);
        SSCC_S_OLD_ENTRY_SUM.fetch_add(s_old_before as u64, Ordering::Relaxed);
        if trigger.is_midrun() {
            GC_MIDRUN_COLLECTS.fetch_add(1, Ordering::Relaxed);
            if is_major {
                GC_MIDRUN_MAJOR_COLLECTS.fetch_add(1, Ordering::Relaxed);
            } else {
                GC_MIDRUN_MINOR_COLLECTS.fetch_add(1, Ordering::Relaxed);
            }
        } else {
            GC_EXIT_CLEANUP_COLLECTS.fetch_add(1, Ordering::Relaxed);
            if is_major {
                GC_EXIT_CLEANUP_MAJOR_COLLECTS.fetch_add(1, Ordering::Relaxed);
            } else {
                GC_EXIT_CLEANUP_MINOR_COLLECTS.fetch_add(1, Ordering::Relaxed);
            }
        }
    }

    if oracle_enabled() {
        let step_id = ORACLE_LAST_STEP_ID.try_with(Cell::get).unwrap_or(0);
        oracle_emit_snapshot(
            if is_major {
                "major_gc_enter"
            } else {
                "minor_gc_enter"
            },
            step_id,
        );
    }

    let s_old_was_empty = SSCC_STATE
        .try_with(|s| s.borrow().s_old.is_empty())
        .unwrap_or(true);
    let use_csr = runtime_gc_adj_csr() || runtime_sscc_compress_fvs();
    let outcome = if use_csr {
        run_sscc_collect_csr_rounds(is_major, profiling, round_log)
    } else {
        run_sscc_collect_legacy_rounds(is_major, profiling, round_log)
    };
    let total_collected = outcome.reclaimed_nodes;

    // Re-pin any active embedded-InlineStruct mutation host roots in `S_NEW` so subsequent
    // interior writes inside the callee continue to uphold (I5) DFVS without triggering GC.
    let _ = INLINE_MUT_PINNED_ROOTS.try_with(|roots| {
        let guard = roots.borrow();
        if !guard.is_empty() {
            for &root_ptr in guard.iter() {
                if root_ptr != 0 {
                    unsafe {
                        record_witness_no_gc(TAG_OBJECT, root_ptr);
                    }
                }
            }
        }
    });

    let live_after_collect = LIVE_CYCLE_CAPABLE_OBJECTS.try_with(Cell::get).unwrap_or(0);
    if is_major {
        if runtime_sscc_major_budget_mode() == SSCC_MAJOR_BUDGET_ANTI_INVERSION {
            let _ = SSCC_STATE.try_with(|s| {
                s.borrow_mut().update_major_backoff_after_collect(
                    live_after_collect,
                    total_collected.max(0) as usize,
                    outcome.total_visited,
                )
            });
        }
    } else {
        let _ = SSCC_STATE.try_with(|s| {
            s.borrow_mut()
                .on_minor_collect_completed(live_after_collect, s_old_was_empty);
        });
        if runtime_sscc_minor_backoff() {
            let (next_thr, doubled) = SSCC_STATE
                .try_with(|s| {
                    s.borrow_mut().update_minor_backoff_after_collect(
                        live_after_collect,
                        total_collected.max(0) as usize,
                        outcome.total_visited,
                    )
                })
                .unwrap_or((SSCC_MIN_THRESHOLD, false));
            if doubled {
                counter_inc(&SSCC_MINOR_BACKOFF_DOUBLINGS);
            }
            counter_max(&SSCC_MINOR_THRESHOLD_PEAK, next_thr as u64);
        }
    }

    if total_collected > 0 {
        counter_add(&GC_CYCLES_RECLAIMED, total_collected as u64);
    }
    if outcome.reclaimed_bytes > 0 {
        counter_add(&GC_RECLAIMED_BYTES, outcome.reclaimed_bytes);
    }
    let elapsed_ns = if let Some(start) = gc_start {
        let ns = start.elapsed().as_nanos().min(u64::MAX as u128) as u64;
        if profiling {
            GC_TIME_NS.fetch_add(ns, Ordering::Relaxed);
            GC_MAX_PAUSE_NS.fetch_max(ns, Ordering::Relaxed);
            record_gc_pause_ns(ns, trigger.is_midrun());
        }
        if pause_log {
            pause_log_record_collection(ns, is_major, trigger == GcTriggerKind::ExitCleanup);
        }
        ns
    } else {
        0
    };
    let (s_new_after, s_old_after, minor_thr_after) = if track_stats {
        let live_after = if round_log {
            LIVE_CYCLE_CAPABLE_OBJECTS.try_with(Cell::get).unwrap_or(0)
        } else {
            0
        };
        let minor_backoff = runtime_sscc_minor_backoff();
        SSCC_STATE
            .try_with(|s| {
                let st = s.borrow();
                (
                    st.s_new.len(),
                    st.s_old.len(),
                    if round_log {
                        st.effective_minor_threshold(live_after, minor_backoff)
                    } else {
                        SSCC_MIN_THRESHOLD
                    },
                )
            })
            .unwrap_or((0, 0, SSCC_MIN_THRESHOLD))
    } else {
        (0, 0, SSCC_MIN_THRESHOLD)
    };
    if profiling {
        SSCC_S_NEW_EXIT_SUM.fetch_add(s_new_after as u64, Ordering::Relaxed);
        SSCC_S_OLD_EXIT_SUM.fetch_add(s_old_after as u64, Ordering::Relaxed);
        let reclaimed_u64 = total_collected.max(0) as u64;
        if trigger.is_midrun() {
            GC_MIDRUN_TIME_NS.fetch_add(elapsed_ns, Ordering::Relaxed);
            GC_MIDRUN_MAX_PAUSE_NS.fetch_max(elapsed_ns, Ordering::Relaxed);
            GC_MIDRUN_NODES_VISITED.fetch_add(outcome.nodes_visited, Ordering::Relaxed);
            GC_MIDRUN_EDGES_VISITED.fetch_add(outcome.edges_visited, Ordering::Relaxed);
            GC_MIDRUN_CYCLES_RECLAIMED.fetch_add(reclaimed_u64, Ordering::Relaxed);
            GC_MIDRUN_RECLAIMED_BYTES.fetch_add(outcome.reclaimed_bytes, Ordering::Relaxed);
        } else {
            GC_EXIT_CLEANUP_TIME_NS.fetch_add(elapsed_ns, Ordering::Relaxed);
            GC_EXIT_CLEANUP_MAX_PAUSE_NS.fetch_max(elapsed_ns, Ordering::Relaxed);
            GC_EXIT_CLEANUP_NODES_VISITED.fetch_add(outcome.nodes_visited, Ordering::Relaxed);
            GC_EXIT_CLEANUP_EDGES_VISITED.fetch_add(outcome.edges_visited, Ordering::Relaxed);
            GC_EXIT_CLEANUP_CYCLES_RECLAIMED.fetch_add(reclaimed_u64, Ordering::Relaxed);
            GC_EXIT_CLEANUP_RECLAIMED_BYTES.fetch_add(outcome.reclaimed_bytes, Ordering::Relaxed);
        }
    }
    if round_log {
        gc_round_log_emit(
            if is_major { "major" } else { "minor" },
            trigger,
            alloc_idx_before,
            live_before,
            s_new_before,
            s_old_before,
            s_new_after,
            s_old_after,
            outcome,
            elapsed_ns,
            minor_thr_after,
        );
    }
    let verify_active = runtime_sscc_verify_full_rescan() || verify_rescan_report_enabled();
    if is_major && verify_active {
        verify_sscc_major_full_rescan();
    } else if !is_major && verify_active && is_sscc_alloc_reg_mode(runtime_cycle_collector_mode()) {
        let _ = debug_verify_alloc_reg_w_equals_c();
    }
    if oracle_enabled() {
        let step_id = ORACLE_LAST_STEP_ID.try_with(Cell::get).unwrap_or(0);
        oracle_emit_snapshot(
            if is_major {
                "major_gc_exit"
            } else {
                "minor_gc_exit"
            },
            step_id,
        );
    }

    total_collected
}

fn run_sscc_collect_csr_rounds(
    is_major: bool,
    profiling: bool,
    round_log: bool,
) -> GcCollectOutcome {
    #[cfg(not(any(feature = "runtime-counters", test)))]
    let _ = (profiling, round_log);
    #[cfg(not(any(feature = "runtime-counters", test)))]
    let (profiling, round_log) = (false, false);
    struct CascadeTrackGuard;
    impl Drop for CascadeTrackGuard {
        fn drop(&mut self) {
            let _ = TRACKING_CASCADE_RELEASES.try_with(|c| c.set(false));
            let _ = IN_STEP3D_NARROW_CASCADE.try_with(|c| c.set(false));
            let _ = DIRTY_CASCADE_SEEDS.try_with(|s| s.borrow_mut().clear());
        }
    }

    let mut outcome = GcCollectOutcome::default();
    let track_stats = profiling || round_log;
    let mut round_idx: usize = 0;
    let mut pending_dirty_seeds: Vec<(i64, usize)> = Vec::new();
    let is_alloc_reg = is_sscc_alloc_reg_mode(runtime_cycle_collector_mode());
    let compress_fvs = !is_alloc_reg && runtime_sscc_compress_fvs();
    let cascade_mode = runtime_sscc_cascade_mode();
    let cascade_full_drain = cascade_mode == SSCC_CASCADE_FULL_DRAIN;

    loop {
        let effective_compress = !is_alloc_reg
            && SSCC_STATE.with(|s| s.borrow().effective_compress_scc(runtime_sscc_compress_scc()));
        let full_major_drain =
            is_major && (round_idx == 0 || effective_compress || cascade_full_drain);
        let drained = SSCC_STATE.with(|s| {
            let mut st = s.borrow_mut();
            if full_major_drain {
                st.drain_major()
            } else {
                st.drain_minor()
            }
        });
        let extra_seeds = std::mem::take(&mut pending_dirty_seeds);
        if drained.is_empty() && extra_seeds.is_empty() {
            break;
        }

        // Caller contract (`#77`): clear `IN_WITNESS` (and `IN_OLD` on full major drain) upfront.
        for &(tag, ptr) in &drained {
            unsafe {
                set_node_gc_buffered(tag, ptr as i64, false);
                if full_major_drain {
                    set_node_in_old(tag, ptr as i64, false);
                }
            }
        }

        let mut round_nodes: u64 = 0;
        let mut round_edges: u64 = 0;
        let mut p1_nodes: u64 = 0;
        let mut p1_edges: u64 = 0;
        let mut p2_nodes: u64 = 0;
        let mut p2_edges: u64 = 0;
        let mut p2b_nodes: u64 = 0;
        let mut p2b_edges: u64 = 0;
        #[allow(unused_mut)]
        let mut round_repeated: u64 = 0;
        let mut round_temp_allocs: u64 = 0;
        let mut round_temp_bytes: u64 = 0;

        // Phase 1: Single-pass BFS-order Mark Gray building contiguous `GcSubgraphCsr`.
        let trial_t0 = if profiling { Some(Instant::now()) } else { None };
        let check_old = !full_major_drain;
        let mut csr = build_gc_subgraph_csr(&drained, &extra_seeds, check_old);

        if let Some(t0) = trial_t0 {
            TRIAL_TIME_NS.fetch_add(elapsed_ns_u64(t0), Ordering::Relaxed);
        }

        if csr.is_empty() {
            if profiling {
                let mut csr_stats = GcScanStats::default();
                csr.record_temp_stats(&mut csr_stats);
                GC_TEMP_ALLOCATIONS.fetch_add(csr_stats.temp_allocations, Ordering::Relaxed);
                GC_TEMP_BYTES.fetch_add(csr_stats.temp_bytes, Ordering::Relaxed);
            }
            break;
        }
        outcome.cascade_rounds = outcome.cascade_rounds.saturating_add(1);
        outcome.total_visited = outcome.total_visited.saturating_add(csr.nodes.len());

        if track_stats {
            let vlen = csr.nodes.len() as u64;
            let elen = csr.edges.len() as u64;
            p1_nodes = vlen;
            p1_edges = elen;
            round_nodes = round_nodes.saturating_add(vlen);
            round_edges = round_edges.saturating_add(elen);
            if profiling {
                MAX_SCAN_NODES.fetch_max(vlen, Ordering::Relaxed);
            }
            #[cfg(any(feature = "runtime-counters", test))]
            GC_SEEN_NODES.with(|s| {
                let mut seen = s.borrow_mut();
                for &node in &csr.nodes {
                    if !seen.insert(node) {
                        round_repeated = round_repeated.saturating_add(1);
                    }
                }
            });
        }

        // Phase 2: Scan & Rescue Black directly on `GcSubgraphCsr`.
        let rescue_t0 = if profiling { Some(Instant::now()) } else { None };
        let (live_count, rescue_edges, rescue_queue) = rescue_black_csr(&mut csr, track_stats);

        if track_stats {
            if let Some(t0) = rescue_t0 {
                RESCUE_TIME_NS.fetch_add(elapsed_ns_u64(t0), Ordering::Relaxed);
            }
            p2_nodes = live_count as u64;
            p2_edges = rescue_edges;
            round_nodes = round_nodes.saturating_add(p2_nodes);
            round_edges = round_edges.saturating_add(p2_edges);
            if profiling {
                gc_temp_vec_cap(&rescue_queue, &mut round_temp_allocs, &mut round_temp_bytes);
            }
        }

        // Phase 2b: Iterative Tarjan SCC + optional Major-GC DFS-FVS directly on `GcSubgraphCsr`.
        // Under `--cycle-collector=sscc-alloc-reg` (`W = C`), there are ZERO future store barriers,
        // so EVERY surviving `MayCycle` node MUST remain in `S_OLD` (`IN_WITNESS = 1`, `IN_OLD = 1`).
        if live_count > 0 {
            if is_alloc_reg {
                let mut promos: u64 = 0;
                let peak = SSCC_STATE.with(|s| {
                    let mut st = s.borrow_mut();
                    for id in 0..csr.nodes.len() {
                        if (csr.flags[id] & CSR_FLAG_LIVE) != 0 {
                            let w = csr.nodes[id];
                            if st.promote_to_old(w) {
                                promos = promos.saturating_add(1);
                            }
                            unsafe {
                                set_node_gc_buffered(w.0, w.1 as i64, true);
                                set_node_in_old(w.0, w.1 as i64, true);
                            }
                        }
                    }
                    st.s_old_peak as u64
                });
                if profiling && promos > 0 {
                    WITNESS_RETAINED.fetch_add(promos, Ordering::Relaxed);
                    SSCC_WITNESS_PROMOTIONS.fetch_add(promos, Ordering::Relaxed);
                }
                counter_max(&SSCC_S_OLD_PEAK, peak);
            } else {
                let tarjan_t0 = if profiling { Some(Instant::now()) } else { None };
                let mut tarjan_stats = GcScanStats::default();
                let cls = classify_live_sccs_csr(
                    &csr,
                    effective_compress,
                    compress_fvs,
                    is_major,
                    if track_stats {
                        Some(&mut tarjan_stats)
                    } else {
                        None
                    },
                );

                if track_stats {
                    if profiling {
                        let promos = cls.promote_to_old.len() as u64;
                        WITNESS_RETAINED.fetch_add(promos, Ordering::Relaxed);
                        SSCC_WITNESS_PROMOTIONS.fetch_add(promos, Ordering::Relaxed);
                        SSCC_WITNESS_ACYCLIC_DISCARDS
                            .fetch_add(cls.acyclic_discard.len() as u64, Ordering::Relaxed);
                        SSCC_WITNESS_COMPRESSED_DISCARDS
                            .fetch_add(cls.compressed_discard.len() as u64, Ordering::Relaxed);
                        SSCC_WITNESS_REMOVED_FROM_OLD
                            .fetch_add(cls.remove_from_old.len() as u64, Ordering::Relaxed);
                        if tarjan_stats.fvs_sccs_replaced > 0 {
                            SSCC_FVS_SCCS_REPLACED
                                .fetch_add(tarjan_stats.fvs_sccs_replaced, Ordering::Relaxed);
                            SSCC_FVS_WITNESSES_SAVED
                                .fetch_add(tarjan_stats.fvs_witnesses_saved, Ordering::Relaxed);
                        }
                        round_temp_allocs =
                            round_temp_allocs.saturating_add(tarjan_stats.temp_allocations);
                        round_temp_bytes = round_temp_bytes.saturating_add(tarjan_stats.temp_bytes);
                    }
                    p2b_nodes = tarjan_stats.nodes_visited;
                    p2b_edges = tarjan_stats.edges_visited;
                    round_nodes = round_nodes.saturating_add(p2b_nodes);
                    round_edges = round_edges.saturating_add(p2b_edges);
                }

                let peak = SSCC_STATE.with(|s| {
                    let mut st = s.borrow_mut();
                    for &w in &cls.promote_to_old {
                        st.promote_to_old(w);
                        unsafe {
                            set_node_gc_buffered(w.0, w.1 as i64, true);
                            set_node_in_old(w.0, w.1 as i64, true);
                        }
                    }
                    for &w in &cls.remove_from_old {
                        let _ = st.s_old.remove(w);
                        unsafe {
                            set_node_gc_buffered(w.0, w.1 as i64, false);
                            set_node_in_old(w.0, w.1 as i64, false);
                        }
                    }
                    st.s_old_peak as u64
                });
                counter_max(&SSCC_S_OLD_PEAK, peak);

                if hazard_shadow_enabled() && !cls.acyclic_discard.is_empty() {
                    hazard_shadow_note_acyclic_discard(&cls.acyclic_discard);
                }

                if effective_compress {
                    for &w in &cls.mark_compressed {
                        unsafe {
                            set_node_in_compressed_scc(w.0, w.1 as i64, true);
                        }
                    }
                    for &w in &cls.clear_compressed {
                        unsafe {
                            set_node_in_compressed_scc(w.0, w.1 as i64, false);
                        }
                    }
                }

                if runtime_sscc_diag_cycles() {
                    SSCC_DIAG.with(|d| {
                        let mut reg = d.borrow_mut();
                        for &w in &cls.acyclic_discard {
                            reg.remove_witness(w);
                        }
                        for &w in &cls.compressed_discard {
                            reg.remove_witness(w);
                        }
                        for &w in &cls.remove_from_old {
                            reg.remove_witness(w);
                        }
                    });
                }
                if let Some(t0) = tarjan_t0 {
                    TARJAN_TIME_NS.fetch_add(elapsed_ns_u64(t0), Ordering::Relaxed);
                }
            }
        }

        // Phase 3: Collect White — unreachable closed garbage cycle(s), zero `white_set` allocation.
        let free_t0 = if profiling { Some(Instant::now()) } else { None };
        let white_cap = csr.nodes.len().saturating_sub(live_count);
        let mut white_nodes: Vec<(i64, usize)> = Vec::with_capacity(white_cap);
        for id in 0..csr.nodes.len() {
            if (csr.flags[id] & CSR_FLAG_LIVE) == 0 {
                white_nodes.push(csr.nodes[id]);
            }
        }

        if white_nodes.is_empty() {
            if track_stats {
                outcome.nodes_visited = outcome.nodes_visited.saturating_add(round_nodes);
                outcome.edges_visited = outcome.edges_visited.saturating_add(round_edges);
                outcome.repeated_node_visits =
                    outcome.repeated_node_visits.saturating_add(round_repeated);
            }
            if let Some(t0) = free_t0 {
                CASCADE_FREE_TIME_NS.fetch_add(elapsed_ns_u64(t0), Ordering::Relaxed);
                let mut csr_stats = GcScanStats::default();
                csr.record_temp_stats(&mut csr_stats);
                round_temp_allocs = round_temp_allocs.saturating_add(csr_stats.temp_allocations);
                round_temp_bytes = round_temp_bytes.saturating_add(csr_stats.temp_bytes);
                gc_temp_vec_cap(&white_nodes, &mut round_temp_allocs, &mut round_temp_bytes);
                TOTAL_NODES_VISITED.fetch_add(round_nodes, Ordering::Relaxed);
                TOTAL_EDGES_VISITED.fetch_add(round_edges, Ordering::Relaxed);
                PHASE1_NODES_VISITED.fetch_add(p1_nodes, Ordering::Relaxed);
                PHASE1_EDGES_VISITED.fetch_add(p1_edges, Ordering::Relaxed);
                PHASE2_NODES_VISITED.fetch_add(p2_nodes, Ordering::Relaxed);
                PHASE2_EDGES_VISITED.fetch_add(p2_edges, Ordering::Relaxed);
                PHASE2B_NODES_VISITED.fetch_add(p2b_nodes, Ordering::Relaxed);
                PHASE2B_EDGES_VISITED.fetch_add(p2b_edges, Ordering::Relaxed);
                REPEATED_NODE_VISITS.fetch_add(round_repeated, Ordering::Relaxed);
                GC_TEMP_ALLOCATIONS.fetch_add(round_temp_allocs, Ordering::Relaxed);
                GC_TEMP_BYTES.fetch_add(round_temp_bytes, Ordering::Relaxed);
            }
            break;
        }

        // Minor/dirty-seed safety (T6): unlink white nodes from `S_OLD` and clear header bits before freeing.
        let mut white_unbuffered: u64 = 0;
        SSCC_STATE.with(|s| {
            let mut st = s.borrow_mut();
            for &w in &white_nodes {
                if st.remove_any(w) {
                    white_unbuffered = white_unbuffered.saturating_add(1);
                }
                unsafe {
                    set_node_gc_buffered(w.0, w.1 as i64, false);
                    set_node_in_old(w.0, w.1 as i64, false);
                }
            }
        });
        if profiling && white_unbuffered > 0 {
            SSCC_WITNESS_UNBUFFERED_ON_WHITE_FREE.fetch_add(white_unbuffered, Ordering::Relaxed);
        }

        if runtime_sscc_diag_cycles() {
            let diag_lines = SSCC_DIAG
                .with(|d| d.borrow_mut().drain_white_cycle_diagnostics(&white_nodes));
            for line in diag_lines {
                eprintln!("{}", line);
            }
        }

        // Step 3a: Invalidate all WeakControlBlocks targeting white TAG_OBJECTs first.
        for &(tag, ptr) in &white_nodes {
            if tag == TAG_OBJECT {
                unsafe {
                    invalidate_weak_target(ptr as i64);
                }
            }
        }

        // Step 3b: Zero intra-cycle slots and collect external ARC releases.
        let mut external_releases: Vec<(i64, i64)> = Vec::new();
        for &(tag, ptr) in &white_nodes {
            unsafe {
                unlink_white_node_slots(tag, ptr, |k| csr.is_white_key(k), &mut external_releases);
            }
        }

        // Step 3c: Free raw memory shells of all white nodes.
        let mut freed_bytes: u64 = 0;
        for &(tag, ptr) in &white_nodes {
            unsafe {
                freed_bytes = freed_bytes.saturating_add(dealloc_white_node_shell(tag, ptr) as u64);
            }
        }

        outcome.reclaimed_nodes += white_nodes.len() as i64;
        outcome.reclaimed_bytes = outcome.reclaimed_bytes.saturating_add(freed_bytes);

        // Step 3d: Release outgoing references to black / acyclic external allocations.
        // - `SSCC_CASCADE_WIDE_DIRTY_SEED` (2, Thm 3C `P_r`): track both direct `Q_ext`
        //   surviving decrements and `Δ_casc` children.
        // - `SSCC_CASCADE_DIRTY_SEED` (0, Thm 4B `P_r^{casc+}`) and
        //   `SSCC_CASCADE_NARROW_CASC` (3, Thm 4B `P_r^{casc}`): track ONLY surviving
        //   decrements emitted from freed `Δ_casc` parents inside `drain_released_worklist`.
        // - `SSCC_CASCADE_FULL_DRAIN` (1, Thm 3A): no dirty-seed tracking; drain all `W`.
        if is_major && !cascade_full_drain && !external_releases.is_empty() {
            let _track_guard = CascadeTrackGuard;
            DIRTY_CASCADE_SEEDS.with(|s| s.borrow_mut().clear());
            let wide_dirty = cascade_mode == SSCC_CASCADE_WIDE_DIRTY_SEED;
            if wide_dirty {
                IN_STEP3D_NARROW_CASCADE.with(|c| c.set(false));
                TRACKING_CASCADE_RELEASES.with(|c| c.set(true));
            } else {
                TRACKING_CASCADE_RELEASES.with(|c| c.set(false));
                IN_STEP3D_NARROW_CASCADE.with(|c| c.set(true));
            }
            for &(ext_tag, ext_ptr) in &external_releases {
                talqor_arc_release(ext_tag, ext_ptr);
            }
            TRACKING_CASCADE_RELEASES.with(|c| c.set(false));
            IN_STEP3D_NARROW_CASCADE.with(|c| c.set(false));
            DIRTY_CASCADE_SEEDS.with(|s| {
                let mut set = s.borrow_mut();
                if !set.is_empty() {
                    pending_dirty_seeds = set.drain().collect();
                }
            });
            if cascade_mode == SSCC_CASCADE_DIRTY_SEED && !pending_dirty_seeds.is_empty() {
                let track_filter = profiling || pause_log_enabled();
                let filter_t0 = if track_filter {
                    Some(Instant::now())
                } else {
                    None
                };
                let mut checked: u64 = 0;
                let mut edges_inspected: u64 = 0;
                let mut kept: u64 = 0;
                pending_dirty_seeds.retain(|&(tag, ptr)| unsafe {
                    if current_strong_ref_count(tag, ptr) <= 0 {
                        return false;
                    }
                    if track_filter {
                        checked = checked.saturating_add(1);
                        let (has_out, inspected) = has_strong_cycle_out_edge_counted(tag, ptr);
                        edges_inspected = edges_inspected.saturating_add(inspected);
                        if has_out {
                            kept = kept.saturating_add(1);
                        }
                        has_out
                    } else {
                        has_strong_cycle_out_edge(tag, ptr)
                    }
                });
                if let Some(t0) = filter_t0 {
                    let filter_ns = elapsed_ns_u64(t0);
                    record_narrow_outdeg_filter_stats(checked, edges_inspected, kept, filter_ns);
                }
            }
        } else {
            for &(ext_tag, ext_ptr) in &external_releases {
                talqor_arc_release(ext_tag, ext_ptr);
            }
        }

        if track_stats {
            outcome.nodes_visited = outcome.nodes_visited.saturating_add(round_nodes);
            outcome.edges_visited = outcome.edges_visited.saturating_add(round_edges);
            outcome.repeated_node_visits =
                outcome.repeated_node_visits.saturating_add(round_repeated);
        }
        if let Some(t0) = free_t0 {
            CASCADE_FREE_TIME_NS.fetch_add(elapsed_ns_u64(t0), Ordering::Relaxed);
            let mut csr_stats = GcScanStats::default();
            csr.record_temp_stats(&mut csr_stats);
            round_temp_allocs = round_temp_allocs.saturating_add(csr_stats.temp_allocations);
            round_temp_bytes = round_temp_bytes.saturating_add(csr_stats.temp_bytes);
            gc_temp_vec_cap(&white_nodes, &mut round_temp_allocs, &mut round_temp_bytes);
            gc_temp_vec_cap(
                &external_releases,
                &mut round_temp_allocs,
                &mut round_temp_bytes,
            );
            TOTAL_NODES_VISITED.fetch_add(round_nodes, Ordering::Relaxed);
            TOTAL_EDGES_VISITED.fetch_add(round_edges, Ordering::Relaxed);
            PHASE1_NODES_VISITED.fetch_add(p1_nodes, Ordering::Relaxed);
            PHASE1_EDGES_VISITED.fetch_add(p1_edges, Ordering::Relaxed);
            PHASE2_NODES_VISITED.fetch_add(p2_nodes, Ordering::Relaxed);
            PHASE2_EDGES_VISITED.fetch_add(p2_edges, Ordering::Relaxed);
            PHASE2B_NODES_VISITED.fetch_add(p2b_nodes, Ordering::Relaxed);
            PHASE2B_EDGES_VISITED.fetch_add(p2b_edges, Ordering::Relaxed);
            PHASE3_WHITE_NODES.fetch_add(white_nodes.len() as u64, Ordering::Relaxed);
            PHASE3_EXTERNAL_RELEASES.fetch_add(external_releases.len() as u64, Ordering::Relaxed);
            REPEATED_NODE_VISITS.fetch_add(round_repeated, Ordering::Relaxed);
            GC_TEMP_ALLOCATIONS.fetch_add(round_temp_allocs, Ordering::Relaxed);
            GC_TEMP_BYTES.fetch_add(round_temp_bytes, Ordering::Relaxed);
        }

        round_idx += 1;

        // Tier-1 short-circuit (dirty-seed default) vs naive full-drain ablation:
        let keep_cascading = if is_major && cascade_full_drain {
            SSCC_STATE.with(|s| s.borrow().total_len() > 0)
        } else {
            let s_new_empty = SSCC_STATE.with(|s| s.borrow().s_new.is_empty());
            !(pending_dirty_seeds.is_empty() && s_new_empty)
        };
        if !keep_cascading {
            break;
        }
    }

    outcome
}

fn run_sscc_collect_legacy_rounds(
    is_major: bool,
    profiling: bool,
    round_log: bool,
) -> GcCollectOutcome {
    #[cfg(not(any(feature = "runtime-counters", test)))]
    let _ = (profiling, round_log);
    #[cfg(not(any(feature = "runtime-counters", test)))]
    let (profiling, round_log) = (false, false);
    let mut outcome = GcCollectOutcome::default();
    let track_stats = profiling || round_log;
    let is_alloc_reg = is_sscc_alloc_reg_mode(runtime_cycle_collector_mode());

    // R5: Unbounded fixed-point cascade on major (terminates strictly as `white_nodes.len() >= 1`).
    loop {
        let drained = SSCC_STATE.with(|s| {
            let mut st = s.borrow_mut();
            if is_major {
                st.drain_major()
            } else {
                st.drain_minor()
            }
        });
        if drained.is_empty() {
            break;
        }

        // Caller contract (`#77`): clear `IN_WITNESS` (and `IN_OLD` on major) upfront on all drained nodes.
        for &(tag, ptr) in &drained {
            unsafe {
                set_node_gc_buffered(tag, ptr as i64, false);
                if is_major {
                    set_node_in_old(tag, ptr as i64, false);
                }
            }
        }

        let mut round_nodes: u64 = 0;
        let mut round_edges: u64 = 0;
        let mut p1_nodes: u64 = 0;
        let mut p1_edges: u64 = 0;
        let mut p2_nodes: u64 = 0;
        let mut p2_edges: u64 = 0;
        let mut p2b_nodes: u64 = 0;
        let mut p2b_edges: u64 = 0;
        #[allow(unused_mut)]
        let mut round_repeated: u64 = 0;
        let mut round_temp_allocs: u64 = 0;
        let mut round_temp_bytes: u64 = 0;

        // Phase 1: Mark Gray — build visited cycle-capable subgraph and trial reference counts.
        let trial_t0 = if profiling { Some(Instant::now()) } else { None };
        let mut visited: SsccKeyMap<i64> =
            SsccKeyMap::with_capacity_and_hasher(drained.len() * 2, BuildHasherDefault::default());
        let mut bfs_queue: VecDeque<(i64, usize)> = VecDeque::with_capacity(drained.len() * 2);

        for &(tag, ptr) in &drained {
            if visited.contains_key(&(tag, ptr)) {
                continue;
            }
            let rc = unsafe { current_strong_ref_count(tag, ptr) };
            if rc > 0 && unsafe { is_cycle_capable_node(tag, ptr as i64) } {
                visited.insert((tag, ptr), rc);
                bfs_queue.push_back((tag, ptr));
            }
        }

        while let Some((utag, uptr)) = bfs_queue.pop_front() {
            unsafe {
                for_each_strong_cycle_edge(utag, uptr, |wtag, wptr| {
                    if track_stats {
                        p1_edges = p1_edges.saturating_add(1);
                    }
                    let key = (wtag, wptr);
                    let entry = visited.entry(key).or_insert_with(|| {
                        bfs_queue.push_back(key);
                        current_strong_ref_count(wtag, wptr)
                    });
                    *entry -= 1;
                });
            }
        }

        if let Some(t0) = trial_t0 {
            TRIAL_TIME_NS.fetch_add(elapsed_ns_u64(t0), Ordering::Relaxed);
        }

        if visited.is_empty() {
            if profiling {
                gc_temp_map_cap(&visited, &mut round_temp_allocs, &mut round_temp_bytes);
                gc_temp_deque_cap(&bfs_queue, &mut round_temp_allocs, &mut round_temp_bytes);
                TOTAL_EDGES_VISITED.fetch_add(p1_edges, Ordering::Relaxed);
                PHASE1_EDGES_VISITED.fetch_add(p1_edges, Ordering::Relaxed);
                GC_TEMP_ALLOCATIONS.fetch_add(round_temp_allocs, Ordering::Relaxed);
                GC_TEMP_BYTES.fetch_add(round_temp_bytes, Ordering::Relaxed);
            }
            break;
        }
        outcome.cascade_rounds = outcome.cascade_rounds.saturating_add(1);
        outcome.total_visited = outcome.total_visited.saturating_add(visited.len());

        if track_stats {
            let vlen = visited.len() as u64;
            p1_nodes = vlen;
            round_nodes = round_nodes.saturating_add(vlen);
            round_edges = round_edges.saturating_add(p1_edges);
            if profiling {
                MAX_SCAN_NODES.fetch_max(vlen, Ordering::Relaxed);
                gc_temp_deque_cap(&bfs_queue, &mut round_temp_allocs, &mut round_temp_bytes);
            }
            #[cfg(any(feature = "runtime-counters", test))]
            GC_SEEN_NODES.with(|s| {
                let mut seen = s.borrow_mut();
                for &node in visited.keys() {
                    if !seen.insert(node) {
                        round_repeated = round_repeated.saturating_add(1);
                    }
                }
            });
        }

        // Phase 2: Scan & Rescue Black — any node with trial_rc > 0 is externally anchored.
        let rescue_t0 = if profiling { Some(Instant::now()) } else { None };
        let mut live_set: SsccKeySet = SsccKeySet::default();
        let mut rescue_queue: VecDeque<(i64, usize)> = VecDeque::new();
        for (&node, &trial_rc) in &visited {
            debug_assert!(
                trial_rc >= 0,
                "SSCC trial_rc underflow for node={:?} trial_rc={}",
                node,
                trial_rc
            );
            if trial_rc > 0 && live_set.insert(node) {
                rescue_queue.push_back(node);
            }
        }

        while let Some((utag, uptr)) = rescue_queue.pop_front() {
            unsafe {
                for_each_strong_cycle_edge(utag, uptr, |wtag, wptr| {
                    if track_stats {
                        p2_edges = p2_edges.saturating_add(1);
                    }
                    let key = (wtag, wptr);
                    if visited.contains_key(&key) && live_set.insert(key) {
                        rescue_queue.push_back(key);
                    }
                });
            }
        }

        if track_stats {
            if let Some(t0) = rescue_t0 {
                RESCUE_TIME_NS.fetch_add(elapsed_ns_u64(t0), Ordering::Relaxed);
            }
            p2_nodes = live_set.len() as u64;
            round_nodes = round_nodes.saturating_add(p2_nodes);
            round_edges = round_edges.saturating_add(p2_edges);
            if profiling {
                gc_temp_deque_cap(&rescue_queue, &mut round_temp_allocs, &mut round_temp_bytes);
            }
        }

        // Phase 2b: Iterative Tarjan SCC survivor classification (Guardrail C).
        // Under `--cycle-collector=sscc-alloc-reg` (`W = C`), preserve ALL live nodes in `S_OLD`.
        if !live_set.is_empty() {
            if is_alloc_reg {
                let mut promos: u64 = 0;
                let peak = SSCC_STATE.with(|s| {
                    let mut st = s.borrow_mut();
                    for &w in &live_set {
                        if st.promote_to_old(w) {
                            promos = promos.saturating_add(1);
                        }
                        unsafe {
                            set_node_gc_buffered(w.0, w.1 as i64, true);
                            set_node_in_old(w.0, w.1 as i64, true);
                        }
                    }
                    st.s_old_peak as u64
                });
                if profiling && promos > 0 {
                    WITNESS_RETAINED.fetch_add(promos, Ordering::Relaxed);
                    SSCC_WITNESS_PROMOTIONS.fetch_add(promos, Ordering::Relaxed);
                }
                counter_max(&SSCC_S_OLD_PEAK, peak);
            } else {
                let tarjan_t0 = if profiling { Some(Instant::now()) } else { None };
                let mut tarjan_stats = GcScanStats::default();
                let effective_compress = SSCC_STATE
                    .with(|s| s.borrow().effective_compress_scc(runtime_sscc_compress_scc()));
                let cls = classify_live_sccs_with_stats(
                    &drained,
                    &live_set,
                    |k| SSCC_STATE.with(|s| s.borrow().s_old.contains(k)),
                    |node, visit| unsafe {
                        for_each_strong_cycle_edge(node.0, node.1, |wt, wp| visit((wt, wp)));
                    },
                    effective_compress,
                    is_major,
                    if track_stats {
                        Some(&mut tarjan_stats)
                    } else {
                        None
                    },
                );

                if track_stats {
                    if profiling {
                        let promos = cls.promote_to_old.len() as u64;
                        WITNESS_RETAINED.fetch_add(promos, Ordering::Relaxed);
                        SSCC_WITNESS_PROMOTIONS.fetch_add(promos, Ordering::Relaxed);
                        SSCC_WITNESS_ACYCLIC_DISCARDS
                            .fetch_add(cls.acyclic_discard.len() as u64, Ordering::Relaxed);
                        SSCC_WITNESS_COMPRESSED_DISCARDS
                            .fetch_add(cls.compressed_discard.len() as u64, Ordering::Relaxed);
                        SSCC_WITNESS_REMOVED_FROM_OLD
                            .fetch_add(cls.remove_from_old.len() as u64, Ordering::Relaxed);
                        round_temp_allocs =
                            round_temp_allocs.saturating_add(tarjan_stats.temp_allocations);
                        round_temp_bytes = round_temp_bytes.saturating_add(tarjan_stats.temp_bytes);
                    }
                    p2b_nodes = tarjan_stats.nodes_visited;
                    p2b_edges = tarjan_stats.edges_visited;
                    round_nodes = round_nodes.saturating_add(p2b_nodes);
                    round_edges = round_edges.saturating_add(p2b_edges);
                }

                let peak = SSCC_STATE.with(|s| {
                    let mut st = s.borrow_mut();
                    for &w in &cls.promote_to_old {
                        st.promote_to_old(w);
                        unsafe {
                            set_node_gc_buffered(w.0, w.1 as i64, true);
                            set_node_in_old(w.0, w.1 as i64, true);
                        }
                    }
                    for &w in &cls.remove_from_old {
                        let _ = st.s_old.remove(w);
                        unsafe {
                            set_node_gc_buffered(w.0, w.1 as i64, false);
                            set_node_in_old(w.0, w.1 as i64, false);
                        }
                    }
                    st.s_old_peak as u64
                });
                counter_max(&SSCC_S_OLD_PEAK, peak);

                if hazard_shadow_enabled() && !cls.acyclic_discard.is_empty() {
                    hazard_shadow_note_acyclic_discard(&cls.acyclic_discard);
                }

                if effective_compress {
                    for &w in &cls.mark_compressed {
                        unsafe {
                            set_node_in_compressed_scc(w.0, w.1 as i64, true);
                        }
                    }
                    for &w in &cls.clear_compressed {
                        unsafe {
                            set_node_in_compressed_scc(w.0, w.1 as i64, false);
                        }
                    }
                }

                if runtime_sscc_diag_cycles() {
                    SSCC_DIAG.with(|d| {
                        let mut reg = d.borrow_mut();
                        for &w in &cls.acyclic_discard {
                            reg.remove_witness(w);
                        }
                        for &w in &cls.compressed_discard {
                            reg.remove_witness(w);
                        }
                        for &w in &cls.remove_from_old {
                            reg.remove_witness(w);
                        }
                    });
                }
                if let Some(t0) = tarjan_t0 {
                    TARJAN_TIME_NS.fetch_add(elapsed_ns_u64(t0), Ordering::Relaxed);
                }
            }
        }

        // Phase 3: Collect White — unreachable closed garbage cycle(s).
        let free_t0 = if profiling { Some(Instant::now()) } else { None };
        let mut white_nodes: Vec<(i64, usize)> = Vec::new();
        let mut white_set: SsccKeySet = SsccKeySet::default();
        for &node in visited.keys() {
            if !live_set.contains(&node) {
                white_set.insert(node);
                white_nodes.push(node);
            }
        }

        if white_nodes.is_empty() {
            if track_stats {
                outcome.nodes_visited = outcome.nodes_visited.saturating_add(round_nodes);
                outcome.edges_visited = outcome.edges_visited.saturating_add(round_edges);
                outcome.repeated_node_visits =
                    outcome.repeated_node_visits.saturating_add(round_repeated);
            }
            if let Some(t0) = free_t0 {
                CASCADE_FREE_TIME_NS.fetch_add(elapsed_ns_u64(t0), Ordering::Relaxed);
                gc_temp_map_cap(&visited, &mut round_temp_allocs, &mut round_temp_bytes);
                gc_temp_set_cap(&live_set, &mut round_temp_allocs, &mut round_temp_bytes);
                gc_temp_vec_cap(&white_nodes, &mut round_temp_allocs, &mut round_temp_bytes);
                gc_temp_set_cap(&white_set, &mut round_temp_allocs, &mut round_temp_bytes);
                TOTAL_NODES_VISITED.fetch_add(round_nodes, Ordering::Relaxed);
                TOTAL_EDGES_VISITED.fetch_add(round_edges, Ordering::Relaxed);
                PHASE1_NODES_VISITED.fetch_add(p1_nodes, Ordering::Relaxed);
                PHASE1_EDGES_VISITED.fetch_add(p1_edges, Ordering::Relaxed);
                PHASE2_NODES_VISITED.fetch_add(p2_nodes, Ordering::Relaxed);
                PHASE2_EDGES_VISITED.fetch_add(p2_edges, Ordering::Relaxed);
                PHASE2B_NODES_VISITED.fetch_add(p2b_nodes, Ordering::Relaxed);
                PHASE2B_EDGES_VISITED.fetch_add(p2b_edges, Ordering::Relaxed);
                REPEATED_NODE_VISITS.fetch_add(round_repeated, Ordering::Relaxed);
                GC_TEMP_ALLOCATIONS.fetch_add(round_temp_allocs, Ordering::Relaxed);
                GC_TEMP_BYTES.fetch_add(round_temp_bytes, Ordering::Relaxed);
            }
            break;
        }

        // Minor-scan safety (T6): unlink white nodes from `S_OLD` and clear header bits before freeing.
        let mut white_unbuffered: u64 = 0;
        SSCC_STATE.with(|s| {
            let mut st = s.borrow_mut();
            for &w in &white_nodes {
                if st.remove_any(w) {
                    white_unbuffered = white_unbuffered.saturating_add(1);
                }
                unsafe {
                    set_node_gc_buffered(w.0, w.1 as i64, false);
                    set_node_in_old(w.0, w.1 as i64, false);
                }
            }
        });
        if profiling && white_unbuffered > 0 {
            SSCC_WITNESS_UNBUFFERED_ON_WHITE_FREE.fetch_add(white_unbuffered, Ordering::Relaxed);
        }

        if runtime_sscc_diag_cycles() {
            let diag_lines = SSCC_DIAG
                .with(|d| d.borrow_mut().drain_white_cycle_diagnostics(&white_nodes));
            for line in diag_lines {
                eprintln!("{}", line);
            }
        }

        // Step 3a: Invalidate all WeakControlBlocks targeting white TAG_OBJECTs first.
        for &(tag, ptr) in &white_nodes {
            if tag == TAG_OBJECT {
                unsafe {
                    invalidate_weak_target(ptr as i64);
                }
            }
        }

        // Step 3b: Zero intra-cycle slots and collect external ARC releases.
        let mut external_releases: Vec<(i64, i64)> = Vec::new();
        for &(tag, ptr) in &white_nodes {
            unsafe {
                unlink_white_node_slots(
                    tag,
                    ptr,
                    |k| white_set.contains(&k),
                    &mut external_releases,
                );
            }
        }

        // Step 3c: Free raw memory shells of all white nodes.
        let mut freed_bytes: u64 = 0;
        for &(tag, ptr) in &white_nodes {
            unsafe {
                freed_bytes = freed_bytes.saturating_add(dealloc_white_node_shell(tag, ptr) as u64);
            }
        }

        outcome.reclaimed_nodes += white_nodes.len() as i64;
        outcome.reclaimed_bytes = outcome.reclaimed_bytes.saturating_add(freed_bytes);

        // Step 3d: Release outgoing references to black / acyclic external allocations.
        for (ext_tag, ext_ptr) in &external_releases {
            talqor_arc_release(*ext_tag, *ext_ptr);
        }

        if track_stats {
            outcome.nodes_visited = outcome.nodes_visited.saturating_add(round_nodes);
            outcome.edges_visited = outcome.edges_visited.saturating_add(round_edges);
            outcome.repeated_node_visits =
                outcome.repeated_node_visits.saturating_add(round_repeated);
        }
        if let Some(t0) = free_t0 {
            CASCADE_FREE_TIME_NS.fetch_add(elapsed_ns_u64(t0), Ordering::Relaxed);
            gc_temp_map_cap(&visited, &mut round_temp_allocs, &mut round_temp_bytes);
            gc_temp_set_cap(&live_set, &mut round_temp_allocs, &mut round_temp_bytes);
            gc_temp_vec_cap(&white_nodes, &mut round_temp_allocs, &mut round_temp_bytes);
            gc_temp_set_cap(&white_set, &mut round_temp_allocs, &mut round_temp_bytes);
            gc_temp_vec_cap(
                &external_releases,
                &mut round_temp_allocs,
                &mut round_temp_bytes,
            );
            TOTAL_NODES_VISITED.fetch_add(round_nodes, Ordering::Relaxed);
            TOTAL_EDGES_VISITED.fetch_add(round_edges, Ordering::Relaxed);
            PHASE1_NODES_VISITED.fetch_add(p1_nodes, Ordering::Relaxed);
            PHASE1_EDGES_VISITED.fetch_add(p1_edges, Ordering::Relaxed);
            PHASE2_NODES_VISITED.fetch_add(p2_nodes, Ordering::Relaxed);
            PHASE2_EDGES_VISITED.fetch_add(p2_edges, Ordering::Relaxed);
            PHASE2B_NODES_VISITED.fetch_add(p2b_nodes, Ordering::Relaxed);
            PHASE2B_EDGES_VISITED.fetch_add(p2b_edges, Ordering::Relaxed);
            PHASE3_WHITE_NODES.fetch_add(white_nodes.len() as u64, Ordering::Relaxed);
            PHASE3_EXTERNAL_RELEASES.fetch_add(external_releases.len() as u64, Ordering::Relaxed);
            REPEATED_NODE_VISITS.fetch_add(round_repeated, Ordering::Relaxed);
            GC_TEMP_ALLOCATIONS.fetch_add(round_temp_allocs, Ordering::Relaxed);
            GC_TEMP_BYTES.fetch_add(round_temp_bytes, Ordering::Relaxed);
        }
    }

    outcome
}

fn run_br_collect_csr_rounds(profiling: bool, round_log: bool) -> GcCollectOutcome {
    #[cfg(not(any(feature = "runtime-counters", test)))]
    let _ = (profiling, round_log);
    #[cfg(not(any(feature = "runtime-counters", test)))]
    let (profiling, round_log) = (false, false);
    let mut outcome = GcCollectOutcome::default();
    let track_stats = profiling || round_log;

    for _round in 0..GC_MAX_CASCADE_ROUNDS {
        if PURPLE_COUNT.with(Cell::get) == 0 {
            break;
        }
        let drained = PURPLE_ROOTS.with(|buf| buf.borrow_mut().drain_all());
        PURPLE_COUNT.with(|c| c.set(0));
        if drained.is_empty() {
            break;
        }

        for &(tag, ptr) in &drained {
            unsafe {
                set_node_gc_buffered(tag, ptr as i64, false);
            }
        }

        let mut round_nodes: u64 = 0;
        let mut round_edges: u64 = 0;
        let mut p1_nodes: u64 = 0;
        let mut p1_edges: u64 = 0;
        let mut p2_nodes: u64 = 0;
        let mut p2_edges: u64 = 0;
        #[allow(unused_mut)]
        let mut round_repeated: u64 = 0;
        let mut round_temp_allocs: u64 = 0;
        let mut round_temp_bytes: u64 = 0;

        // Phase 1: Single-pass BFS-order Mark Gray building contiguous `GcSubgraphCsr`.
        let trial_t0 = if profiling { Some(Instant::now()) } else { None };
        let mut csr = build_gc_subgraph_csr(&drained, &[], false);

        if let Some(t0) = trial_t0 {
            TRIAL_TIME_NS.fetch_add(elapsed_ns_u64(t0), Ordering::Relaxed);
        }

        if csr.is_empty() {
            if profiling {
                let mut csr_stats = GcScanStats::default();
                csr.record_temp_stats(&mut csr_stats);
                GC_TEMP_ALLOCATIONS.fetch_add(csr_stats.temp_allocations, Ordering::Relaxed);
                GC_TEMP_BYTES.fetch_add(csr_stats.temp_bytes, Ordering::Relaxed);
            }
            break;
        }
        outcome.cascade_rounds = outcome.cascade_rounds.saturating_add(1);
        outcome.total_visited = outcome.total_visited.saturating_add(csr.nodes.len());

        if track_stats {
            let vlen = csr.nodes.len() as u64;
            let elen = csr.edges.len() as u64;
            p1_nodes = vlen;
            p1_edges = elen;
            round_nodes = round_nodes.saturating_add(vlen);
            round_edges = round_edges.saturating_add(elen);
            if profiling {
                MAX_SCAN_NODES.fetch_max(vlen, Ordering::Relaxed);
            }
            #[cfg(any(feature = "runtime-counters", test))]
            GC_SEEN_NODES.with(|s| {
                let mut seen = s.borrow_mut();
                for &node in &csr.nodes {
                    if !seen.insert(node) {
                        round_repeated = round_repeated.saturating_add(1);
                    }
                }
            });
        }

        // Phase 2: Scan & Rescue Black directly on `GcSubgraphCsr` (symmetric with SSCC).
        let rescue_t0 = if profiling { Some(Instant::now()) } else { None };
        let (live_count, rescue_edges, rescue_queue) = rescue_black_csr(&mut csr, track_stats);

        if track_stats {
            if let Some(t0) = rescue_t0 {
                RESCUE_TIME_NS.fetch_add(elapsed_ns_u64(t0), Ordering::Relaxed);
            }
            p2_nodes = live_count as u64;
            p2_edges = rescue_edges;
            round_nodes = round_nodes.saturating_add(p2_nodes);
            round_edges = round_edges.saturating_add(p2_edges);
            if profiling {
                gc_temp_vec_cap(&rescue_queue, &mut round_temp_allocs, &mut round_temp_bytes);
            }
        }

        // Phase 3: Collect White — zero `white_set` allocation.
        let free_t0 = if profiling { Some(Instant::now()) } else { None };
        let white_cap = csr.nodes.len().saturating_sub(live_count);
        let mut white_nodes: Vec<(i64, usize)> = Vec::with_capacity(white_cap);
        for id in 0..csr.nodes.len() {
            if (csr.flags[id] & CSR_FLAG_LIVE) == 0 {
                white_nodes.push(csr.nodes[id]);
            }
        }

        if white_nodes.is_empty() {
            if track_stats {
                outcome.nodes_visited = outcome.nodes_visited.saturating_add(round_nodes);
                outcome.edges_visited = outcome.edges_visited.saturating_add(round_edges);
                outcome.repeated_node_visits =
                    outcome.repeated_node_visits.saturating_add(round_repeated);
            }
            if let Some(t0) = free_t0 {
                CASCADE_FREE_TIME_NS.fetch_add(elapsed_ns_u64(t0), Ordering::Relaxed);
                let mut csr_stats = GcScanStats::default();
                csr.record_temp_stats(&mut csr_stats);
                round_temp_allocs = round_temp_allocs.saturating_add(csr_stats.temp_allocations);
                round_temp_bytes = round_temp_bytes.saturating_add(csr_stats.temp_bytes);
                gc_temp_vec_cap(&white_nodes, &mut round_temp_allocs, &mut round_temp_bytes);
                TOTAL_NODES_VISITED.fetch_add(round_nodes, Ordering::Relaxed);
                TOTAL_EDGES_VISITED.fetch_add(round_edges, Ordering::Relaxed);
                PHASE1_NODES_VISITED.fetch_add(p1_nodes, Ordering::Relaxed);
                PHASE1_EDGES_VISITED.fetch_add(p1_edges, Ordering::Relaxed);
                PHASE2_NODES_VISITED.fetch_add(p2_nodes, Ordering::Relaxed);
                PHASE2_EDGES_VISITED.fetch_add(p2_edges, Ordering::Relaxed);
                REPEATED_NODE_VISITS.fetch_add(round_repeated, Ordering::Relaxed);
                GC_TEMP_ALLOCATIONS.fetch_add(round_temp_allocs, Ordering::Relaxed);
                GC_TEMP_BYTES.fetch_add(round_temp_bytes, Ordering::Relaxed);
            }
            break;
        }

        // Step 3a: Invalidate all WeakControlBlocks targeting white TAG_OBJECTs first.
        for &(tag, ptr) in &white_nodes {
            if tag == TAG_OBJECT {
                unsafe {
                    invalidate_weak_target(ptr as i64);
                }
            }
        }

        // Step 3b: Zero intra-cycle slots and collect external ARC releases.
        let mut external_releases: Vec<(i64, i64)> = Vec::new();
        for &(tag, ptr) in &white_nodes {
            unsafe {
                unlink_white_node_slots(tag, ptr, |k| csr.is_white_key(k), &mut external_releases);
            }
        }

        // Step 3c: Free raw memory shells of all white nodes.
        let mut freed_bytes: u64 = 0;
        for &(tag, ptr) in &white_nodes {
            unsafe {
                freed_bytes = freed_bytes.saturating_add(dealloc_white_node_shell(tag, ptr) as u64);
            }
        }

        outcome.reclaimed_nodes += white_nodes.len() as i64;
        outcome.reclaimed_bytes = outcome.reclaimed_bytes.saturating_add(freed_bytes);

        // Step 3d: Release outgoing references to black / acyclic external allocations.
        for &(ext_tag, ext_ptr) in &external_releases {
            talqor_arc_release(ext_tag, ext_ptr);
        }

        if track_stats {
            outcome.nodes_visited = outcome.nodes_visited.saturating_add(round_nodes);
            outcome.edges_visited = outcome.edges_visited.saturating_add(round_edges);
            outcome.repeated_node_visits =
                outcome.repeated_node_visits.saturating_add(round_repeated);
        }
        if let Some(t0) = free_t0 {
            CASCADE_FREE_TIME_NS.fetch_add(elapsed_ns_u64(t0), Ordering::Relaxed);
            let mut csr_stats = GcScanStats::default();
            csr.record_temp_stats(&mut csr_stats);
            round_temp_allocs = round_temp_allocs.saturating_add(csr_stats.temp_allocations);
            round_temp_bytes = round_temp_bytes.saturating_add(csr_stats.temp_bytes);
            gc_temp_vec_cap(&white_nodes, &mut round_temp_allocs, &mut round_temp_bytes);
            gc_temp_vec_cap(
                &external_releases,
                &mut round_temp_allocs,
                &mut round_temp_bytes,
            );
            TOTAL_NODES_VISITED.fetch_add(round_nodes, Ordering::Relaxed);
            TOTAL_EDGES_VISITED.fetch_add(round_edges, Ordering::Relaxed);
            PHASE1_NODES_VISITED.fetch_add(p1_nodes, Ordering::Relaxed);
            PHASE1_EDGES_VISITED.fetch_add(p1_edges, Ordering::Relaxed);
            PHASE2_NODES_VISITED.fetch_add(p2_nodes, Ordering::Relaxed);
            PHASE2_EDGES_VISITED.fetch_add(p2_edges, Ordering::Relaxed);
            PHASE3_WHITE_NODES.fetch_add(white_nodes.len() as u64, Ordering::Relaxed);
            PHASE3_EXTERNAL_RELEASES.fetch_add(external_releases.len() as u64, Ordering::Relaxed);
            REPEATED_NODE_VISITS.fetch_add(round_repeated, Ordering::Relaxed);
            GC_TEMP_ALLOCATIONS.fetch_add(round_temp_allocs, Ordering::Relaxed);
            GC_TEMP_BYTES.fetch_add(round_temp_bytes, Ordering::Relaxed);
        }
    }

    outcome
}

fn run_br_collect_with_trigger(trigger: GcTriggerKind) -> i64 {
    let already_in_gc = IN_GC.try_with(Cell::get).unwrap_or(true);
    if already_in_gc {
        return 0;
    }
    if GC_DEFER_DEPTH.try_with(Cell::get).unwrap_or(1) > 0
        || ARC_RELEASE_DEPTH.try_with(Cell::get).unwrap_or(1) > 0
    {
        record_pending_gc(PendingGcKind::Major);
        return 0;
    }
    let _ = PENDING_GC_KIND.try_with(|p| p.set(PendingGcKind::None));
    let initial_count = PURPLE_COUNT.try_with(Cell::get).unwrap_or(0);
    if initial_count == 0 {
        return 0;
    }

    struct InGcGuard;
    impl Drop for InGcGuard {
        fn drop(&mut self) {
            let _ = IN_GC.try_with(|g| g.set(false));
        }
    }
    IN_GC.with(|g| g.set(true));
    let _gc_guard = InGcGuard;

    let profiling = runtime_counters_enabled();
    let round_log = gc_round_log_enabled();
    let pause_log = pause_log_enabled();
    let gc_start = if profiling || round_log || pause_log {
        Some(Instant::now())
    } else {
        None
    };
    let (alloc_idx_before, live_before) = if round_log {
        (
            TOTAL_CYCLE_CAPABLE_ALLOCS.try_with(Cell::get).unwrap_or(0),
            LIVE_CYCLE_CAPABLE_OBJECTS.try_with(Cell::get).unwrap_or(0),
        )
    } else {
        (0, 0)
    };
    if profiling {
        GC_COLLECTS.fetch_add(1, Ordering::Relaxed);
        if trigger.is_midrun() {
            GC_MIDRUN_COLLECTS.fetch_add(1, Ordering::Relaxed);
        } else {
            GC_EXIT_CLEANUP_COLLECTS.fetch_add(1, Ordering::Relaxed);
        }
    }

    let outcome = if runtime_gc_adj_csr() {
        run_br_collect_csr_rounds(profiling, round_log)
    } else {
        run_br_collect_legacy_rounds(profiling, round_log)
    };
    let total_collected = outcome.reclaimed_nodes;
    let total_visited = outcome.total_visited;

    if total_collected > 0 {
        counter_add(&GC_CYCLES_RECLAIMED, total_collected as u64);
    }
    if outcome.reclaimed_bytes > 0 {
        counter_add(&GC_RECLAIMED_BYTES, outcome.reclaimed_bytes);
    }
    let elapsed_ns = if let Some(start) = gc_start {
        let ns = start.elapsed().as_nanos().min(u64::MAX as u128) as u64;
        if profiling {
            GC_TIME_NS.fetch_add(ns, Ordering::Relaxed);
            GC_MAX_PAUSE_NS.fetch_max(ns, Ordering::Relaxed);
            record_gc_pause_ns(ns, trigger.is_midrun());
        }
        if pause_log {
            pause_log_record_collection(ns, true, trigger == GcTriggerKind::ExitCleanup);
        }
        ns
    } else {
        0
    };
    if profiling {
        let reclaimed_u64 = total_collected.max(0) as u64;
        if trigger.is_midrun() {
            GC_MIDRUN_TIME_NS.fetch_add(elapsed_ns, Ordering::Relaxed);
            GC_MIDRUN_MAX_PAUSE_NS.fetch_max(elapsed_ns, Ordering::Relaxed);
            GC_MIDRUN_NODES_VISITED.fetch_add(outcome.nodes_visited, Ordering::Relaxed);
            GC_MIDRUN_EDGES_VISITED.fetch_add(outcome.edges_visited, Ordering::Relaxed);
            GC_MIDRUN_CYCLES_RECLAIMED.fetch_add(reclaimed_u64, Ordering::Relaxed);
            GC_MIDRUN_RECLAIMED_BYTES.fetch_add(outcome.reclaimed_bytes, Ordering::Relaxed);
        } else {
            GC_EXIT_CLEANUP_TIME_NS.fetch_add(elapsed_ns, Ordering::Relaxed);
            GC_EXIT_CLEANUP_MAX_PAUSE_NS.fetch_max(elapsed_ns, Ordering::Relaxed);
            GC_EXIT_CLEANUP_NODES_VISITED.fetch_add(outcome.nodes_visited, Ordering::Relaxed);
            GC_EXIT_CLEANUP_EDGES_VISITED.fetch_add(outcome.edges_visited, Ordering::Relaxed);
            GC_EXIT_CLEANUP_CYCLES_RECLAIMED.fetch_add(reclaimed_u64, Ordering::Relaxed);
            GC_EXIT_CLEANUP_RECLAIMED_BYTES.fetch_add(outcome.reclaimed_bytes, Ordering::Relaxed);
        }
    }
    if runtime_cycle_collector_mode() == CYCLE_COLLECTOR_BR_ADAPTIVE {
        let live = LIVE_CYCLE_CAPABLE_OBJECTS.try_with(Cell::get).unwrap_or(0);
        let live_scaled = (live / 2).max(GC_PURPLE_THRESHOLD);
        let cur = ADAPTIVE_PURPLE_THRESHOLD
            .try_with(Cell::get)
            .unwrap_or(GC_PURPLE_THRESHOLD);
        let reclaimed = total_collected.max(0) as usize;
        let next = if reclaimed == 0 {
            cur.saturating_mul(2)
                .max(live_scaled)
                .min(GC_ADAPTIVE_MAX_THRESHOLD)
        } else if reclaimed.saturating_mul(4) >= total_visited {
            (cur / 2)
                .max(live_scaled)
                .max(GC_PURPLE_THRESHOLD)
                .min(GC_ADAPTIVE_MAX_THRESHOLD)
        } else {
            cur.max(live_scaled).min(GC_ADAPTIVE_MAX_THRESHOLD)
        };
        let _ = ADAPTIVE_PURPLE_THRESHOLD.try_with(|t| t.set(next));
    }
    if round_log {
        let thr_after = effective_gc_purple_threshold();
        gc_round_log_emit(
            "br",
            trigger,
            alloc_idx_before,
            live_before,
            initial_count,
            0,
            0,
            0,
            outcome,
            elapsed_ns,
            thr_after,
        );
    }

    total_collected
}

#[no_mangle]
pub extern "C" fn talqor_gc_collect() -> i64 {
    // R5: Dispatch SSCC before checking `PURPLE_COUNT` (always 0 under SSCC / SSCC-AllocReg).
    if is_sscc_family_mode(runtime_cycle_collector_mode()) {
        return run_sscc_collect_with_trigger(true, GcTriggerKind::Explicit);
    }
    run_br_collect_with_trigger(GcTriggerKind::Explicit)
}

/// Safe-point hook (`gc_collect_if_pending()`): flushes any latched `PendingGcKind`
/// when `can_run_gc_now()` (`GC_DEFER_DEPTH == 0 && ARC_RELEASE_DEPTH == 0 && !IN_GC`).
/// Returns `1` if a pending collection ran, else `0` (one TLS read on the fast path).
#[no_mangle]
pub extern "C" fn talqor_gc_collect_if_pending() -> i64 {
    if !has_pending_gc() || !can_run_gc_now() {
        return 0;
    }
    let _ = flush_pending_gc_slow();
    1
}

/// Process-exit / shutdown final cleanup cycle collection entrypoint.
/// Categorized cleanly into `gc_exit_cleanup_*` counters and `"trigger":"exit"` round logs.
#[no_mangle]
pub extern "C" fn talqor_gc_collect_exit_cleanup() -> i64 {
    if is_sscc_family_mode(runtime_cycle_collector_mode()) {
        return run_sscc_collect_with_trigger(true, GcTriggerKind::ExitCleanup);
    }
    run_br_collect_with_trigger(GcTriggerKind::ExitCleanup)
}

fn run_br_collect_legacy_rounds(profiling: bool, round_log: bool) -> GcCollectOutcome {
    #[cfg(not(any(feature = "runtime-counters", test)))]
    let _ = (profiling, round_log);
    #[cfg(not(any(feature = "runtime-counters", test)))]
    let (profiling, round_log) = (false, false);
    let mut outcome = GcCollectOutcome::default();
    let track_stats = profiling || round_log;

    for _round in 0..GC_MAX_CASCADE_ROUNDS {
        if PURPLE_COUNT.with(Cell::get) == 0 {
            break;
        }
        let drained = PURPLE_ROOTS.with(|buf| buf.borrow_mut().drain_all());
        PURPLE_COUNT.with(|c| c.set(0));
        if drained.is_empty() {
            break;
        }

        for &(tag, ptr) in &drained {
            unsafe {
                set_node_gc_buffered(tag, ptr as i64, false);
            }
        }

        let mut round_nodes: u64 = 0;
        let mut round_edges: u64 = 0;
        let mut p1_nodes: u64 = 0;
        let mut p1_edges: u64 = 0;
        let mut p2_nodes: u64 = 0;
        let mut p2_edges: u64 = 0;
        #[allow(unused_mut)]
        let mut round_repeated: u64 = 0;
        let mut round_temp_allocs: u64 = 0;
        let mut round_temp_bytes: u64 = 0;

        // Phase 1: Mark Gray — build visited cycle-capable subgraph and trial reference counts.
        let trial_t0 = if profiling { Some(Instant::now()) } else { None };
        let mut visited: SsccKeyMap<i64> =
            SsccKeyMap::with_capacity_and_hasher(drained.len() * 2, BuildHasherDefault::default());
        let mut bfs_queue: VecDeque<(i64, usize)> = VecDeque::with_capacity(drained.len() * 2);

        for &(tag, ptr) in &drained {
            if visited.contains_key(&(tag, ptr)) {
                continue;
            }
            let rc = unsafe { current_strong_ref_count(tag, ptr) };
            if rc > 0 && unsafe { is_cycle_capable_node(tag, ptr as i64) } {
                visited.insert((tag, ptr), rc);
                bfs_queue.push_back((tag, ptr));
            }
        }

        while let Some((utag, uptr)) = bfs_queue.pop_front() {
            unsafe {
                for_each_strong_cycle_edge(utag, uptr, |wtag, wptr| {
                    if track_stats {
                        p1_edges = p1_edges.saturating_add(1);
                    }
                    let key = (wtag, wptr);
                    let entry = visited.entry(key).or_insert_with(|| {
                        bfs_queue.push_back(key);
                        current_strong_ref_count(wtag, wptr)
                    });
                    *entry -= 1;
                });
            }
        }

        if let Some(t0) = trial_t0 {
            TRIAL_TIME_NS.fetch_add(elapsed_ns_u64(t0), Ordering::Relaxed);
        }

        if visited.is_empty() {
            if profiling {
                gc_temp_map_cap(&visited, &mut round_temp_allocs, &mut round_temp_bytes);
                gc_temp_deque_cap(&bfs_queue, &mut round_temp_allocs, &mut round_temp_bytes);
                TOTAL_EDGES_VISITED.fetch_add(p1_edges, Ordering::Relaxed);
                PHASE1_EDGES_VISITED.fetch_add(p1_edges, Ordering::Relaxed);
                GC_TEMP_ALLOCATIONS.fetch_add(round_temp_allocs, Ordering::Relaxed);
                GC_TEMP_BYTES.fetch_add(round_temp_bytes, Ordering::Relaxed);
            }
            break;
        }
        outcome.cascade_rounds = outcome.cascade_rounds.saturating_add(1);
        outcome.total_visited = outcome.total_visited.saturating_add(visited.len());

        if track_stats {
            let vlen = visited.len() as u64;
            p1_nodes = vlen;
            round_nodes = round_nodes.saturating_add(vlen);
            round_edges = round_edges.saturating_add(p1_edges);
            if profiling {
                MAX_SCAN_NODES.fetch_max(vlen, Ordering::Relaxed);
                gc_temp_deque_cap(&bfs_queue, &mut round_temp_allocs, &mut round_temp_bytes);
            }
            #[cfg(any(feature = "runtime-counters", test))]
            GC_SEEN_NODES.with(|s| {
                let mut seen = s.borrow_mut();
                for &node in visited.keys() {
                    if !seen.insert(node) {
                        round_repeated = round_repeated.saturating_add(1);
                    }
                }
            });
        }

        // Phase 2: Scan & Rescue Black — any node with trial_rc > 0 is externally anchored.
        let rescue_t0 = if profiling { Some(Instant::now()) } else { None };
        let mut live_set: SsccKeySet = SsccKeySet::default();
        let mut rescue_queue: VecDeque<(i64, usize)> = VecDeque::new();
        for (&node, &trial_rc) in &visited {
            debug_assert!(
                trial_rc >= 0,
                "GC trial_rc underflow for node={:?} trial_rc={}",
                node,
                trial_rc
            );
            if trial_rc > 0 && live_set.insert(node) {
                rescue_queue.push_back(node);
            }
        }

        while let Some((utag, uptr)) = rescue_queue.pop_front() {
            unsafe {
                for_each_strong_cycle_edge(utag, uptr, |wtag, wptr| {
                    if track_stats {
                        p2_edges = p2_edges.saturating_add(1);
                    }
                    let key = (wtag, wptr);
                    if visited.contains_key(&key) && live_set.insert(key) {
                        rescue_queue.push_back(key);
                    }
                });
            }
        }

        if track_stats {
            if let Some(t0) = rescue_t0 {
                RESCUE_TIME_NS.fetch_add(elapsed_ns_u64(t0), Ordering::Relaxed);
            }
            p2_nodes = live_set.len() as u64;
            round_nodes = round_nodes.saturating_add(p2_nodes);
            round_edges = round_edges.saturating_add(p2_edges);
            if profiling {
                gc_temp_deque_cap(&rescue_queue, &mut round_temp_allocs, &mut round_temp_bytes);
            }
        }

        // Phase 3: Collect White — unreachable closed garbage cycle(s).
        let free_t0 = if profiling { Some(Instant::now()) } else { None };
        let mut white_nodes: Vec<(i64, usize)> = Vec::new();
        let mut white_set: SsccKeySet = SsccKeySet::default();
        for &node in visited.keys() {
            if !live_set.contains(&node) {
                white_set.insert(node);
                white_nodes.push(node);
            }
        }

        if white_nodes.is_empty() {
            if track_stats {
                outcome.nodes_visited = outcome.nodes_visited.saturating_add(round_nodes);
                outcome.edges_visited = outcome.edges_visited.saturating_add(round_edges);
                outcome.repeated_node_visits =
                    outcome.repeated_node_visits.saturating_add(round_repeated);
            }
            if let Some(t0) = free_t0 {
                CASCADE_FREE_TIME_NS.fetch_add(elapsed_ns_u64(t0), Ordering::Relaxed);
                gc_temp_map_cap(&visited, &mut round_temp_allocs, &mut round_temp_bytes);
                gc_temp_set_cap(&live_set, &mut round_temp_allocs, &mut round_temp_bytes);
                gc_temp_vec_cap(&white_nodes, &mut round_temp_allocs, &mut round_temp_bytes);
                gc_temp_set_cap(&white_set, &mut round_temp_allocs, &mut round_temp_bytes);
                TOTAL_NODES_VISITED.fetch_add(round_nodes, Ordering::Relaxed);
                TOTAL_EDGES_VISITED.fetch_add(round_edges, Ordering::Relaxed);
                PHASE1_NODES_VISITED.fetch_add(p1_nodes, Ordering::Relaxed);
                PHASE1_EDGES_VISITED.fetch_add(p1_edges, Ordering::Relaxed);
                PHASE2_NODES_VISITED.fetch_add(p2_nodes, Ordering::Relaxed);
                PHASE2_EDGES_VISITED.fetch_add(p2_edges, Ordering::Relaxed);
                REPEATED_NODE_VISITS.fetch_add(round_repeated, Ordering::Relaxed);
                GC_TEMP_ALLOCATIONS.fetch_add(round_temp_allocs, Ordering::Relaxed);
                GC_TEMP_BYTES.fetch_add(round_temp_bytes, Ordering::Relaxed);
            }
            break;
        }

        // Step 3a: Invalidate all WeakControlBlocks targeting white TAG_OBJECTs first.
        for &(tag, ptr) in &white_nodes {
            if tag == TAG_OBJECT {
                unsafe {
                    invalidate_weak_target(ptr as i64);
                }
            }
        }

        // Step 3b: Zero intra-cycle slots and collect external ARC releases.
        let mut external_releases: Vec<(i64, i64)> = Vec::new();
        for &(tag, ptr) in &white_nodes {
            unsafe {
                unlink_white_node_slots(
                    tag,
                    ptr,
                    |k| white_set.contains(&k),
                    &mut external_releases,
                );
            }
        }

        // Step 3c: Free raw memory shells of all white nodes.
        let mut freed_bytes: u64 = 0;
        for &(tag, ptr) in &white_nodes {
            unsafe {
                freed_bytes = freed_bytes.saturating_add(dealloc_white_node_shell(tag, ptr) as u64);
            }
        }

        outcome.reclaimed_nodes += white_nodes.len() as i64;
        outcome.reclaimed_bytes = outcome.reclaimed_bytes.saturating_add(freed_bytes);

        // Step 3d: Release outgoing references to black / acyclic external allocations.
        for (ext_tag, ext_ptr) in &external_releases {
            talqor_arc_release(*ext_tag, *ext_ptr);
        }

        if track_stats {
            outcome.nodes_visited = outcome.nodes_visited.saturating_add(round_nodes);
            outcome.edges_visited = outcome.edges_visited.saturating_add(round_edges);
            outcome.repeated_node_visits =
                outcome.repeated_node_visits.saturating_add(round_repeated);
        }
        if let Some(t0) = free_t0 {
            CASCADE_FREE_TIME_NS.fetch_add(elapsed_ns_u64(t0), Ordering::Relaxed);
            gc_temp_map_cap(&visited, &mut round_temp_allocs, &mut round_temp_bytes);
            gc_temp_set_cap(&live_set, &mut round_temp_allocs, &mut round_temp_bytes);
            gc_temp_vec_cap(&white_nodes, &mut round_temp_allocs, &mut round_temp_bytes);
            gc_temp_set_cap(&white_set, &mut round_temp_allocs, &mut round_temp_bytes);
            gc_temp_vec_cap(
                &external_releases,
                &mut round_temp_allocs,
                &mut round_temp_bytes,
            );
            TOTAL_NODES_VISITED.fetch_add(round_nodes, Ordering::Relaxed);
            TOTAL_EDGES_VISITED.fetch_add(round_edges, Ordering::Relaxed);
            PHASE1_NODES_VISITED.fetch_add(p1_nodes, Ordering::Relaxed);
            PHASE1_EDGES_VISITED.fetch_add(p1_edges, Ordering::Relaxed);
            PHASE2_NODES_VISITED.fetch_add(p2_nodes, Ordering::Relaxed);
            PHASE2_EDGES_VISITED.fetch_add(p2_edges, Ordering::Relaxed);
            PHASE3_WHITE_NODES.fetch_add(white_nodes.len() as u64, Ordering::Relaxed);
            PHASE3_EXTERNAL_RELEASES.fetch_add(external_releases.len() as u64, Ordering::Relaxed);
            REPEATED_NODE_VISITS.fetch_add(round_repeated, Ordering::Relaxed);
            GC_TEMP_ALLOCATIONS.fetch_add(round_temp_allocs, Ordering::Relaxed);
            GC_TEMP_BYTES.fetch_add(round_temp_bytes, Ordering::Relaxed);
        }
    }

    outcome
}

// ---------------------------------------------------------------------------
// ARC — Automatic Reference Counting
// ---------------------------------------------------------------------------

fn talqor_arc_retain_n(tag: i64, ptr: i64, count: i64) {
    if ptr == 0 || count <= 0 || !is_arc_tag(tag) {
        return;
    }
    counter_add(&ARC_RETAIN_CALLS, count as u64);
    match tag {
        TAG_STRING => {
            let string = unsafe { &mut *(ptr as *mut TalqorString) };
            if string.ref_count == IMMORTAL_STRING_REFCOUNT {
                return;
            }
            string.ref_count += count;
        }
        TAG_OBJECT => {
            let obj = unsafe { &mut *(ptr as *mut TalqorObject) };
            obj.ref_count += count;
        }
        TAG_LIST => {
            let list = unsafe { &mut *(ptr as *mut TalqorList) };
            list.ref_count += count;
        }
        TAG_TUPLE => {
            let tup = unsafe { &mut *(ptr as *mut TalqorTuple) };
            tup.ref_count += count;
        }
        TAG_DICT => {
            let dict = unsafe { &mut *(ptr as *mut TalqorDict) };
            dict.ref_count += count;
        }
        TAG_VECTOR => {
            let vec = unsafe { &mut *(ptr as *mut TalqorVector) };
            vec.ref_count += count;
        }
        TAG_CLOSURE => {
            let c = unsafe { &mut *(ptr as *mut TalqorClosure) };
            c.ref_count += count;
        }
        TAG_ITERATOR => {
            let iter = unsafe { &mut *(ptr as *mut TalqorIterator) };
            iter.ref_count += count;
        }
        TAG_TASK => {
            let task = unsafe { &mut *(ptr as *mut TalqorTask) };
            task.ref_count += count;
        }
        TAG_PYOBJECT => {
            #[cfg(feature = "python")]
            {
                let obj = unsafe { &mut *(ptr as *mut TalqorPyObject) };
                obj.ref_count += count;
            }
        }
        TAG_TENSOR => {
            talqor_tensor_retain_n_internal(ptr, count);
        }
        TAG_WEAK => {
            let cb = unsafe { &mut *(ptr as *mut WeakControlBlock) };
            cb.weak_count += count;
        }
        _ => {}
    }
}

/// Increment the reference count of a heap object.
/// Uses the type tag to determine the concrete type.
#[no_mangle]
pub extern "C" fn talqor_arc_retain(tag: i64, ptr: i64) {
    if ptr == 0 {
        return;
    }
    counter_inc(&ARC_RETAIN_CALLS);
    match tag {
        TAG_STRING => {
            let string = unsafe { &mut *(ptr as *mut TalqorString) };
            if string.ref_count == IMMORTAL_STRING_REFCOUNT {
                return;
            }
            string.ref_count += 1;
        }
        TAG_OBJECT => {
            let obj = unsafe { &mut *(ptr as *mut TalqorObject) };
            obj.ref_count += 1;
        }
        TAG_LIST => {
            let list = unsafe { &mut *(ptr as *mut TalqorList) };
            list.ref_count += 1;
        }
        TAG_TUPLE => {
            let tup = unsafe { &mut *(ptr as *mut TalqorTuple) };
            tup.ref_count += 1;
        }
        TAG_DICT => {
            let dict = unsafe { &mut *(ptr as *mut TalqorDict) };
            dict.ref_count += 1;
        }
        TAG_VECTOR => {
            let vec = unsafe { &mut *(ptr as *mut TalqorVector) };
            vec.ref_count += 1;
        }
        TAG_CLOSURE => {
            let c = unsafe { &mut *(ptr as *mut TalqorClosure) };
            c.ref_count += 1;
        }
        TAG_ITERATOR => {
            let iter = unsafe { &mut *(ptr as *mut TalqorIterator) };
            iter.ref_count += 1;
        }
        TAG_TASK => {
            let task = unsafe { &mut *(ptr as *mut TalqorTask) };
            task.ref_count += 1;
        }
        TAG_PYOBJECT => {
            #[cfg(feature = "python")]
            {
                let obj = unsafe { &mut *(ptr as *mut TalqorPyObject) };
                obj.ref_count += 1;
            }
        }
        TAG_TENSOR => {
            talqor_tensor_retain_internal(ptr);
        }
        TAG_WEAK => {
            let cb = unsafe { &mut *(ptr as *mut WeakControlBlock) };
            cb.weak_count += 1;
        }
        _ => {}
    }
}

struct ReleaseDepthGuard;

impl Drop for ReleaseDepthGuard {
    #[inline(always)]
    fn drop(&mut self) {
        let _ = ARC_RELEASE_DEPTH.try_with(|d| d.set(d.get().saturating_sub(1)));
    }
}

#[inline]
fn run_under_release_depth_guard(f: impl FnOnce()) {
    let depth_on_entry = ARC_RELEASE_DEPTH
        .try_with(|d| {
            let cur = d.get();
            d.set(cur + 1);
            cur
        })
        .unwrap_or(1);
    let cascade_timer = if depth_on_entry == 0 && pause_log_enabled() {
        Some((Instant::now(), IN_GC.try_with(Cell::get).unwrap_or(false)))
    } else {
        None
    };
    {
        let _guard = ReleaseDepthGuard;
        f();
    }
    if let Some((t0, in_gc)) = cascade_timer {
        let ns = elapsed_ns_u64(t0);
        pause_log_record_cascade_release(ns, in_gc);
    }
    if depth_on_entry == 0
        && !unified_gc_budget_active()
        && !IN_GC.try_with(Cell::get).unwrap_or(true)
    {
        if is_sscc_family_mode(runtime_cycle_collector_mode()) {
            // Axiom A1: `drain_released_worklist` may execute inside mu_4 of a heap store
            // BEFORE mu_5 (`talqor_sscc_record_witness`) restores (I5) DFVS. Strictly forbid
            // direct GC invocation here; latch `PENDING_GC_KIND` (`Major` dominates `Minor`)
            // so the next safe point strictly after mu_5 flushes once `WF(sigma')` holds.
            let live = LIVE_CYCLE_CAPABLE_OBJECTS.try_with(Cell::get).unwrap_or(0);
            let sched_mode = runtime_sscc_major_budget_mode();
            let minor_backoff = runtime_sscc_minor_backoff();
            let (needs_major, needs_minor) = SSCC_STATE
                .try_with(|s| {
                    let st = s.borrow();
                    (
                        st.needs_major_with_policy(live, sched_mode),
                        st.needs_minor_with_backoff(live, minor_backoff),
                    )
                })
                .unwrap_or((false, false));
            if needs_major {
                record_pending_gc(PendingGcKind::Major);
            } else if needs_minor {
                record_pending_gc(PendingGcKind::Minor);
            }
        } else if PURPLE_COUNT.try_with(Cell::get).unwrap_or(0) >= effective_gc_purple_threshold() {
            request_auto_gc(PendingGcKind::Major);
        }
    }
}

#[cold]
#[inline(never)]
unsafe fn buffer_object_purple_or_mark_acyclic(ptr: i64) {
    debug_assert!(!is_sscc_family_mode(runtime_cycle_collector_mode()));
    counter_inc(&WITNESS_CHECKS);
    if !is_cycle_capable_node(TAG_OBJECT, ptr) {
        (*(ptr as *mut TalqorObjectHeader)).vtable_ptr |= HDR_VTABLE_FLAG_ACYCLIC;
        return;
    }
    (*(ptr as *mut TalqorObjectHeader)).vtable_ptr |= HDR_VTABLE_FLAG_PURPLE;
    insert_purple_root_and_maybe_collect((TAG_OBJECT, ptr as usize));
}

#[inline]
unsafe fn release_edge_or_enqueue(
    worklist: &mut Vec<(i64, i64)>,
    parent_was_compressed: bool,
    tag: i64,
    ptr: i64,
    is_sscc: bool,
) {
    if ptr == 0 || !is_arc_tag(tag) {
        return;
    }
    counter_inc(&ARC_RELEASE_CALLS);
    match tag {
        TAG_OBJECT => {
            let (rc_after, vtable_ptr) = {
                let header = &mut *(ptr as *mut TalqorObjectHeader);
                debug_assert!(
                    header.ref_count > 0,
                    "ARC double-release TAG_OBJECT ptr={:#x} rc={}",
                    ptr,
                    header.ref_count
                );
                if header.ref_count <= 0 {
                    return;
                }
                header.ref_count -= 1;
                (header.ref_count, header.vtable_ptr)
            };
            if rc_after > 0 {
                if runtime_counters_enabled() {
                    note_decref_nonzero_enabled(is_cycle_capable_node(TAG_OBJECT, ptr));
                    if !is_sscc && (vtable_ptr & HDR_VTABLE_FLAG_PURPLE) != 0 {
                        PURPLE_ALREADY_BUFFERED.fetch_add(1, Ordering::Relaxed);
                    }
                }
                note_cascade_surviving_dec(TAG_OBJECT, ptr);
                if is_sscc {
                    if parent_was_compressed {
                        talqor_sscc_record_witness_deferred(TAG_OBJECT, ptr);
                    }
                } else if (vtable_ptr & HDR_VTABLE_FAST_DEC_MASK) == 0 {
                    buffer_object_purple_or_mark_acyclic(ptr);
                }
                return;
            }
            worklist.push((TAG_OBJECT, ptr));
        }
        TAG_LIST => {
            let (rc_after, list_flags, skip_purple) = {
                let list = &mut *(ptr as *mut TalqorList);
                debug_assert!(
                    list.ref_count > 0,
                    "ARC double-release TAG_LIST ptr={:#x} rc={}",
                    ptr,
                    list.ref_count
                );
                if list.ref_count <= 0 {
                    return;
                }
                list.ref_count -= 1;
                let skip = (list.flags & LIST_FLAG_FAST_DEC_MASK) != 0
                    || (!list.has_tags() && !is_cycle_capable_elem_tag(list.elem_tag));
                (list.ref_count, list.flags, skip)
            };
            if rc_after > 0 {
                if runtime_counters_enabled() {
                    note_decref_nonzero_enabled(is_cycle_capable_node(TAG_LIST, ptr));
                    if !is_sscc && (list_flags & LIST_FLAG_GC_BUFFERED) != 0 {
                        PURPLE_ALREADY_BUFFERED.fetch_add(1, Ordering::Relaxed);
                    }
                }
                note_cascade_surviving_dec(TAG_LIST, ptr);
                if is_sscc {
                    if parent_was_compressed {
                        talqor_sscc_record_witness_deferred(TAG_LIST, ptr);
                    }
                } else if !skip_purple {
                    buffer_list_purple(ptr);
                }
                return;
            }
            worklist.push((TAG_LIST, ptr));
        }
        TAG_TUPLE => {
            let (rc_after, already_buffered) = {
                let tup = &mut *(ptr as *mut TalqorTuple);
                debug_assert!(
                    tup.ref_count > 0,
                    "ARC double-release TAG_TUPLE ptr={:#x} rc={}",
                    ptr,
                    tup.ref_count
                );
                if tup.ref_count <= 0 {
                    return;
                }
                tup.ref_count -= 1;
                (tup.ref_count, (tup.gc_flags & GC_FLAG_BUFFERED) != 0)
            };
            if rc_after > 0 {
                if runtime_counters_enabled() {
                    note_decref_nonzero_enabled(true);
                    if !is_sscc && already_buffered {
                        PURPLE_ALREADY_BUFFERED.fetch_add(1, Ordering::Relaxed);
                    }
                }
                note_cascade_surviving_dec(TAG_TUPLE, ptr);
                if is_sscc {
                    if parent_was_compressed {
                        talqor_sscc_record_witness_deferred(TAG_TUPLE, ptr);
                    }
                } else if !already_buffered {
                    maybe_buffer_purple_candidate(TAG_TUPLE, ptr);
                }
                return;
            }
            worklist.push((TAG_TUPLE, ptr));
        }
        TAG_DICT => {
            let (rc_after, already_buffered) = {
                let dict = &mut *(ptr as *mut TalqorDict);
                debug_assert!(
                    dict.ref_count > 0,
                    "ARC double-release TAG_DICT ptr={:#x} rc={}",
                    ptr,
                    dict.ref_count
                );
                if dict.ref_count <= 0 {
                    return;
                }
                dict.ref_count -= 1;
                (dict.ref_count, (dict.gc_flags & GC_FLAG_BUFFERED) != 0)
            };
            if rc_after > 0 {
                if runtime_counters_enabled() {
                    note_decref_nonzero_enabled(true);
                    if !is_sscc && already_buffered {
                        PURPLE_ALREADY_BUFFERED.fetch_add(1, Ordering::Relaxed);
                    }
                }
                note_cascade_surviving_dec(TAG_DICT, ptr);
                if is_sscc {
                    if parent_was_compressed {
                        talqor_sscc_record_witness_deferred(TAG_DICT, ptr);
                    }
                } else if !already_buffered {
                    maybe_buffer_purple_candidate(TAG_DICT, ptr);
                }
                return;
            }
            worklist.push((TAG_DICT, ptr));
        }
        TAG_CLOSURE => {
            let (rc_after, already_buffered, has_captures) = {
                let c = &mut *(ptr as *mut TalqorClosure);
                debug_assert!(
                    c.ref_count > 0,
                    "ARC double-release TAG_CLOSURE ptr={:#x} rc={}",
                    ptr,
                    c.ref_count
                );
                if c.ref_count <= 0 {
                    return;
                }
                c.ref_count -= 1;
                (
                    c.ref_count,
                    (c.gc_flags & GC_FLAG_BUFFERED) != 0,
                    !c.captures.is_empty(),
                )
            };
            if rc_after > 0 {
                if runtime_counters_enabled() {
                    note_decref_nonzero_enabled(has_captures);
                    if !is_sscc && already_buffered {
                        PURPLE_ALREADY_BUFFERED.fetch_add(1, Ordering::Relaxed);
                    }
                }
                note_cascade_surviving_dec(TAG_CLOSURE, ptr);
                if is_sscc {
                    if parent_was_compressed {
                        talqor_sscc_record_witness_deferred(TAG_CLOSURE, ptr);
                    }
                } else if !already_buffered && has_captures {
                    maybe_buffer_purple_candidate(TAG_CLOSURE, ptr);
                }
                return;
            }
            worklist.push((TAG_CLOSURE, ptr));
        }
        TAG_ITERATOR => {
            let (rc_after, already_buffered, has_list) = {
                let iter = &mut *(ptr as *mut TalqorIterator);
                debug_assert!(
                    iter.ref_count > 0,
                    "ARC double-release TAG_ITERATOR ptr={:#x} rc={}",
                    ptr,
                    iter.ref_count
                );
                if iter.ref_count <= 0 {
                    return;
                }
                iter.ref_count -= 1;
                (
                    iter.ref_count,
                    (iter.gc_flags & GC_FLAG_BUFFERED) != 0,
                    iter.list_ptr != 0,
                )
            };
            if rc_after > 0 {
                if runtime_counters_enabled() {
                    note_decref_nonzero_enabled(has_list);
                    if !is_sscc && already_buffered {
                        PURPLE_ALREADY_BUFFERED.fetch_add(1, Ordering::Relaxed);
                    }
                }
                note_cascade_surviving_dec(TAG_ITERATOR, ptr);
                if is_sscc {
                    if parent_was_compressed {
                        talqor_sscc_record_witness_deferred(TAG_ITERATOR, ptr);
                    }
                } else if !already_buffered && has_list {
                    maybe_buffer_purple_candidate(TAG_ITERATOR, ptr);
                }
                return;
            }
            worklist.push((TAG_ITERATOR, ptr));
        }
        TAG_TASK => {
            let (rc_after, already_buffered) = {
                let task = &mut *(ptr as *mut TalqorTask);
                debug_assert!(
                    task.ref_count > 0,
                    "ARC double-release TAG_TASK ptr={:#x} rc={}",
                    ptr,
                    task.ref_count
                );
                if task.ref_count <= 0 {
                    return;
                }
                task.ref_count -= 1;
                (task.ref_count, (task.gc_flags & GC_FLAG_BUFFERED) != 0)
            };
            if rc_after > 0 {
                if runtime_counters_enabled() {
                    note_decref_nonzero_enabled(true);
                    if !is_sscc && already_buffered {
                        PURPLE_ALREADY_BUFFERED.fetch_add(1, Ordering::Relaxed);
                    }
                }
                note_cascade_surviving_dec(TAG_TASK, ptr);
                if is_sscc {
                    if parent_was_compressed {
                        talqor_sscc_record_witness_deferred(TAG_TASK, ptr);
                    }
                } else if !already_buffered {
                    maybe_buffer_purple_candidate(TAG_TASK, ptr);
                }
                return;
            }
            worklist.push((TAG_TASK, ptr));
        }
        TAG_STRING => {
            let rc_after = {
                let string = &mut *(ptr as *mut TalqorString);
                if string.ref_count == IMMORTAL_STRING_REFCOUNT {
                    return;
                }
                debug_assert!(
                    string.ref_count > 0,
                    "ARC double-release TAG_STRING ptr={:#x} rc={}",
                    ptr,
                    string.ref_count
                );
                if string.ref_count <= 0 {
                    return;
                }
                string.ref_count -= 1;
                string.ref_count
            };
            if rc_after > 0 {
                note_decref_nonzero(false);
            } else {
                destroy_released_string(ptr);
            }
        }
        TAG_WEAK => {
            let wc_after = {
                let cb = &mut *(ptr as *mut WeakControlBlock);
                debug_assert!(
                    cb.weak_count > 0,
                    "ARC double-release TAG_WEAK ptr={:#x} wc={}",
                    ptr,
                    cb.weak_count
                );
                if cb.weak_count <= 0 {
                    return;
                }
                cb.weak_count -= 1;
                cb.weak_count
            };
            if wc_after > 0 {
                note_decref_nonzero(false);
            } else {
                destroy_released_weak(ptr);
            }
        }
        TAG_VECTOR => {
            let rc_after = {
                let vec = &mut *(ptr as *mut TalqorVector);
                debug_assert!(
                    vec.ref_count > 0,
                    "ARC double-release TAG_VECTOR ptr={:#x} rc={}",
                    ptr,
                    vec.ref_count
                );
                if vec.ref_count <= 0 {
                    return;
                }
                vec.ref_count -= 1;
                vec.ref_count
            };
            if rc_after > 0 {
                note_decref_nonzero(false);
            } else {
                note_arc_deallocation();
                drop(Box::from_raw(ptr as *mut TalqorVector));
            }
        }
        TAG_PYOBJECT => {
            #[cfg(feature = "python")]
            {
                let rc_after = {
                    let obj = &mut *(ptr as *mut TalqorPyObject);
                    if obj.ref_count <= 0 {
                        return;
                    }
                    obj.ref_count -= 1;
                    obj.ref_count
                };
                if rc_after > 0 {
                    note_decref_nonzero(false);
                } else {
                    note_arc_deallocation();
                    drop(Box::from_raw(ptr as *mut TalqorPyObject));
                }
            }
        }
        TAG_TENSOR => {
            if runtime_counters_enabled() && ptr != 0 && (*(ptr as *const TalqorTensor)).ref_count > 1
            {
                note_decref_nonzero_enabled(false);
            }
            talqor_tensor_release_internal(ptr);
        }
        _ => {}
    }
}

/// Iterative explicit heap-worklist reclamation for containers reaching `ref_count == 0`
/// (Milestone 4.0f(1): O(1) call-stack depth for arbitrarily deep object/container chains).
#[cold]
#[inline(never)]
unsafe fn drain_released_worklist(initial_tag: i64, initial_ptr: i64) {
    struct NarrowCascadeGuard {
        prev: bool,
        active: bool,
    }
    impl Drop for NarrowCascadeGuard {
        #[inline(always)]
        fn drop(&mut self) {
            if self.active {
                let prev = self.prev;
                let _ = TRACKING_CASCADE_RELEASES.try_with(|c| c.set(prev));
            }
        }
    }
    let narrow_active = IN_STEP3D_NARROW_CASCADE.try_with(Cell::get).unwrap_or(false);
    let prev_tracking = TRACKING_CASCADE_RELEASES.try_with(Cell::get).unwrap_or(false);
    if narrow_active {
        let _ = TRACKING_CASCADE_RELEASES.try_with(|c| c.set(true));
    }
    let _narrow_guard = NarrowCascadeGuard {
        prev: prev_tracking,
        active: narrow_active,
    };
    let is_sscc = is_sscc_family_mode(runtime_cycle_collector_mode());
    run_under_release_depth_guard(|| {
        let mut worklist: Vec<(i64, i64)> = Vec::new();
        let mut current = Some((initial_tag, initial_ptr));
        while let Some((tag, ptr)) = current {
            match tag {
                TAG_OBJECT => {
                    let was_compressed = is_node_in_compressed_scc(TAG_OBJECT, ptr);
                    unbuffer_gc_root_on_drop(TAG_OBJECT, ptr);
                    invalidate_weak_target(ptr);
                    note_arc_deallocation();
                    let meta_ptr =
                        header_meta_ptr((*(ptr as *const TalqorObjectHeader)).vtable_ptr);
                    let num_slots = (*meta_ptr).num_slots.max(0) as usize;
                    let flags = (*meta_ptr).flags;
                    if (flags & (META_MAY_CYCLE | META_HAS_DYNAMIC_TAGS)) != 0 {
                        dec_live_cycle_capable();
                    }
                    if (flags & META_HAS_DYNAMIC_TAGS) != 0 {
                        let vals = obj_slots_ptr(ptr);
                        let tags = vals.add(num_slots);
                        for i in 0..num_slots {
                            let v = *vals.add(i);
                            if v != 0 {
                                let t = *tags.add(i);
                                if is_arc_tag(t) {
                                    release_edge_or_enqueue(
                                        &mut worklist,
                                        was_compressed,
                                        t,
                                        v,
                                        is_sscc,
                                    );
                                }
                            }
                        }
                        let (layout, _) = dynamic_object_layout(num_slots);
                        object_free(ptr as *mut u8, layout);
                    } else {
                        if (flags & META_NO_ARC_SLOTS) == 0 {
                            let vals = obj_slots_ptr(ptr);
                            let static_tags = meta_static_tags_ptr(meta_ptr);
                            for i in 0..num_slots {
                                let st = *static_tags.add(i);
                                let v = *vals.add(i);
                                if st == SLOT_TAG_DYNAMIC_PAYLOAD {
                                    if v != 0 && i + 1 < num_slots {
                                        let rt_tag = *vals.add(i + 1);
                                        if is_arc_tag(rt_tag) {
                                            release_edge_or_enqueue(
                                                &mut worklist,
                                                was_compressed,
                                                rt_tag,
                                                v,
                                                is_sscc,
                                            );
                                        }
                                    }
                                } else if v != 0 && is_arc_tag(st) {
                                    release_edge_or_enqueue(
                                        &mut worklist,
                                        was_compressed,
                                        st,
                                        v,
                                        is_sscc,
                                    );
                                }
                            }
                        }
                        let layout = fixed_object_layout(num_slots);
                        object_free(ptr as *mut u8, layout);
                    }
                }
                TAG_LIST => {
                    let was_compressed = is_node_in_compressed_scc(TAG_LIST, ptr);
                    unbuffer_gc_root_on_drop(TAG_LIST, ptr);
                    unregister_live_list(ptr);
                    note_arc_deallocation();
                    let list_ptr = ptr as *mut TalqorList;
                    let len =
                        ((*list_ptr).len.max(0) as usize).min((*list_ptr).cap.max(0) as usize);
                    let has_tags = (*list_ptr).has_tags();
                    let elem_tag = (*list_ptr).elem_tag;
                    if has_tags {
                        for i in 0..len {
                            let element = *(*list_ptr).data_ptr.add(i);
                            let element_tag = *list_tags_ptr(&*list_ptr).add(i) as i64;
                            if element != 0 && is_arc_tag(element_tag) {
                                release_edge_or_enqueue(
                                    &mut worklist,
                                    was_compressed,
                                    element_tag,
                                    element,
                                    is_sscc,
                                );
                            }
                        }
                    } else if is_arc_tag(elem_tag) {
                        for i in 0..len {
                            let element = *(*list_ptr).data_ptr.add(i);
                            if element != 0 {
                                release_edge_or_enqueue(
                                    &mut worklist,
                                    was_compressed,
                                    elem_tag,
                                    element,
                                    is_sscc,
                                );
                            }
                        }
                    }
                    (*list_ptr).len = 0;
                    let _ = free_talqor_list_shell(list_ptr);
                }
                TAG_TUPLE => {
                    let was_compressed = is_node_in_compressed_scc(TAG_TUPLE, ptr);
                    unbuffer_gc_root_on_drop(TAG_TUPLE, ptr);
                    note_arc_deallocation();
                    dec_live_cycle_capable();
                    let tup = Box::from_raw(ptr as *mut TalqorTuple);
                    for (&element_tag, &element) in tup.tags.iter().zip(&tup.data) {
                        release_edge_or_enqueue(
                            &mut worklist,
                            was_compressed,
                            element_tag,
                            element,
                            is_sscc,
                        );
                    }
                    drop(tup);
                }
                TAG_DICT => {
                    let was_compressed = is_node_in_compressed_scc(TAG_DICT, ptr);
                    unbuffer_gc_root_on_drop(TAG_DICT, ptr);
                    note_arc_deallocation();
                    dec_live_cycle_capable();
                    let dict = Box::from_raw(ptr as *mut TalqorDict);
                    for (&value_tag, &value) in dict.value_tags.iter().zip(&dict.value_data) {
                        release_edge_or_enqueue(
                            &mut worklist,
                            was_compressed,
                            value_tag,
                            value,
                            is_sscc,
                        );
                    }
                    drop(dict);
                }
                TAG_CLOSURE => {
                    let was_compressed = is_node_in_compressed_scc(TAG_CLOSURE, ptr);
                    unbuffer_gc_root_on_drop(TAG_CLOSURE, ptr);
                    note_arc_deallocation();
                    dec_live_cycle_capable();
                    let closure = Box::from_raw(ptr as *mut TalqorClosure);
                    for (&capture_tag, &capture) in
                        closure.capture_tags.iter().zip(&closure.captures)
                    {
                        release_edge_or_enqueue(
                            &mut worklist,
                            was_compressed,
                            capture_tag,
                            capture,
                            is_sscc,
                        );
                    }
                    drop(closure);
                }
                TAG_ITERATOR => {
                    let was_compressed = is_node_in_compressed_scc(TAG_ITERATOR, ptr);
                    unbuffer_gc_root_on_drop(TAG_ITERATOR, ptr);
                    note_arc_deallocation();
                    dec_live_cycle_capable();
                    let iter = Box::from_raw(ptr as *mut TalqorIterator);
                    if iter.list_ptr != 0 {
                        release_edge_or_enqueue(
                            &mut worklist,
                            was_compressed,
                            TAG_LIST,
                            iter.list_ptr,
                            is_sscc,
                        );
                    }
                    drop(iter);
                }
                TAG_TASK => {
                    let was_compressed = is_node_in_compressed_scc(TAG_TASK, ptr);
                    unbuffer_gc_root_on_drop(TAG_TASK, ptr);
                    note_arc_deallocation();
                    dec_live_cycle_capable();
                    let mut task = Box::from_raw(ptr as *mut TalqorTask);
                    release_edge_or_enqueue(
                        &mut worklist,
                        was_compressed,
                        task.result_tag,
                        task.result_val,
                        is_sscc,
                    );
                    release_edge_or_enqueue(
                        &mut worklist,
                        was_compressed,
                        task.error_tag,
                        task.error_val,
                        is_sscc,
                    );
                    for (&slot_tag, &slot_value) in
                        task.local_ptr_tags.iter().zip(&task.local_ptr_values)
                    {
                        release_edge_or_enqueue(
                            &mut worklist,
                            was_compressed,
                            slot_tag,
                            slot_value,
                            is_sscc,
                        );
                    }
                    if task.awaiting != 0 {
                        let child = task.awaiting;
                        task.awaiting = 0;
                        release_edge_or_enqueue(
                            &mut worklist,
                            was_compressed,
                            TAG_TASK,
                            child,
                            is_sscc,
                        );
                    }
                    if task.io_state != 0 {
                        drop(Box::from_raw(
                            task.io_state
                                as *mut std::sync::Arc<std::sync::Mutex<TalqorIoReadLineState>>,
                        ));
                        task.io_state = 0;
                    }
                    drop(task);
                }
                _ => {}
            }
            current = worklist.pop();
        }
    });
}

#[cold]
#[inline(never)]
unsafe fn destroy_released_object(ptr: i64) {
    drain_released_worklist(TAG_OBJECT, ptr);
}

#[cold]
#[inline(never)]
unsafe fn buffer_list_purple(ptr: i64) {
    debug_assert!(!is_sscc_family_mode(runtime_cycle_collector_mode()));
    counter_inc(&WITNESS_CHECKS);
    (*(ptr as *mut TalqorList)).set_gc_buffered(true);
    insert_purple_root_and_maybe_collect((TAG_LIST, ptr as usize));
}

#[cold]
#[inline(never)]
unsafe fn destroy_released_list(ptr: i64) {
    drain_released_worklist(TAG_LIST, ptr);
}

#[cold]
#[inline(never)]
unsafe fn destroy_released_string(ptr: i64) {
    note_arc_deallocation();
    drop(Box::from_raw(ptr as *mut TalqorString));
}

#[cold]
#[inline(never)]
unsafe fn destroy_released_weak(ptr: i64) {
    let target_ptr = {
        let cb = &mut *(ptr as *mut WeakControlBlock);
        let tp = cb.target_ptr;
        cb.target_ptr = 0;
        tp
    };
    if target_ptr != 0 {
        let _ = WEAK_TARGETS.try_with(|map| {
            let mut guard = map.borrow_mut();
            if guard.get(&(target_ptr as usize)) == Some(&(ptr as *mut WeakControlBlock)) {
                guard.remove(&(target_ptr as usize));
            }
        });
        (*(target_ptr as *mut TalqorObjectHeader)).vtable_ptr &= !HDR_VTABLE_FLAG_HAS_WEAK;
    }
    note_arc_deallocation();
    drop(Box::from_raw(ptr as *mut WeakControlBlock));
}

#[cold]
#[inline(never)]
fn release_other_arc_tag(tag: i64, ptr: i64, skip_purple_on_br: bool) {
    let is_sscc = is_sscc_family_mode(runtime_cycle_collector_mode());
    match tag {
        TAG_TUPLE => {
            let (rc_after, already_buffered) = unsafe {
                let tup = &mut *(ptr as *mut TalqorTuple);
                debug_assert!(
                    tup.ref_count > 0,
                    "ARC double-release TAG_TUPLE ptr={:#x} rc={}",
                    ptr,
                    tup.ref_count
                );
                if tup.ref_count <= 0 {
                    return;
                }
                tup.ref_count -= 1;
                (tup.ref_count, (tup.gc_flags & GC_FLAG_BUFFERED) != 0)
            };
            if rc_after > 0 {
                if runtime_counters_enabled() {
                    note_decref_nonzero_enabled(true);
                    if !is_sscc && skip_purple_on_br {
                        note_br_live_root_filtered_enabled(true);
                    } else if !is_sscc && already_buffered {
                        PURPLE_ALREADY_BUFFERED.fetch_add(1, Ordering::Relaxed);
                    }
                }
                unsafe {
                    note_cascade_surviving_dec(TAG_TUPLE, ptr);
                }
                if !is_sscc && !skip_purple_on_br && !already_buffered {
                    unsafe {
                        maybe_buffer_purple_candidate(TAG_TUPLE, ptr);
                    }
                }
                return;
            }
            unsafe {
                drain_released_worklist(TAG_TUPLE, ptr);
            }
        }
        TAG_DICT => {
            let (rc_after, already_buffered) = unsafe {
                let dict = &mut *(ptr as *mut TalqorDict);
                debug_assert!(
                    dict.ref_count > 0,
                    "ARC double-release TAG_DICT ptr={:#x} rc={}",
                    ptr,
                    dict.ref_count
                );
                if dict.ref_count <= 0 {
                    return;
                }
                dict.ref_count -= 1;
                (dict.ref_count, (dict.gc_flags & GC_FLAG_BUFFERED) != 0)
            };
            if rc_after > 0 {
                if runtime_counters_enabled() {
                    note_decref_nonzero_enabled(true);
                    if !is_sscc && skip_purple_on_br {
                        note_br_live_root_filtered_enabled(true);
                    } else if !is_sscc && already_buffered {
                        PURPLE_ALREADY_BUFFERED.fetch_add(1, Ordering::Relaxed);
                    }
                }
                unsafe {
                    note_cascade_surviving_dec(TAG_DICT, ptr);
                }
                if !is_sscc && !skip_purple_on_br && !already_buffered {
                    unsafe {
                        maybe_buffer_purple_candidate(TAG_DICT, ptr);
                    }
                }
                return;
            }
            unsafe {
                drain_released_worklist(TAG_DICT, ptr);
            }
        }
        TAG_VECTOR => {
            let rc_after = unsafe {
                let vec = &mut *(ptr as *mut TalqorVector);
                debug_assert!(
                    vec.ref_count > 0,
                    "ARC double-release TAG_VECTOR ptr={:#x} rc={}",
                    ptr,
                    vec.ref_count
                );
                if vec.ref_count <= 0 {
                    return;
                }
                vec.ref_count -= 1;
                vec.ref_count
            };
            if rc_after > 0 {
                note_decref_nonzero(false);
            } else {
                note_arc_deallocation();
                unsafe {
                    drop(Box::from_raw(ptr as *mut TalqorVector));
                }
            }
        }
        TAG_CLOSURE => {
            let (rc_after, already_buffered, has_captures) = unsafe {
                let c = &mut *(ptr as *mut TalqorClosure);
                debug_assert!(
                    c.ref_count > 0,
                    "ARC double-release TAG_CLOSURE ptr={:#x} rc={}",
                    ptr,
                    c.ref_count
                );
                if c.ref_count <= 0 {
                    return;
                }
                c.ref_count -= 1;
                (
                    c.ref_count,
                    (c.gc_flags & GC_FLAG_BUFFERED) != 0,
                    !c.captures.is_empty(),
                )
            };
            if rc_after > 0 {
                if runtime_counters_enabled() {
                    note_decref_nonzero_enabled(has_captures);
                    if !is_sscc && skip_purple_on_br {
                        note_br_live_root_filtered_enabled(has_captures);
                    } else if !is_sscc && already_buffered {
                        PURPLE_ALREADY_BUFFERED.fetch_add(1, Ordering::Relaxed);
                    }
                }
                unsafe {
                    note_cascade_surviving_dec(TAG_CLOSURE, ptr);
                }
                if !is_sscc && !skip_purple_on_br && !already_buffered && has_captures {
                    unsafe {
                        maybe_buffer_purple_candidate(TAG_CLOSURE, ptr);
                    }
                }
                return;
            }
            unsafe {
                drain_released_worklist(TAG_CLOSURE, ptr);
            }
        }
        TAG_ITERATOR => {
            let (rc_after, already_buffered, has_list) = unsafe {
                let iter = &mut *(ptr as *mut TalqorIterator);
                debug_assert!(
                    iter.ref_count > 0,
                    "ARC double-release TAG_ITERATOR ptr={:#x} rc={}",
                    ptr,
                    iter.ref_count
                );
                if iter.ref_count <= 0 {
                    return;
                }
                iter.ref_count -= 1;
                (
                    iter.ref_count,
                    (iter.gc_flags & GC_FLAG_BUFFERED) != 0,
                    iter.list_ptr != 0,
                )
            };
            if rc_after > 0 {
                if runtime_counters_enabled() {
                    note_decref_nonzero_enabled(has_list);
                    if !is_sscc && skip_purple_on_br {
                        note_br_live_root_filtered_enabled(has_list);
                    } else if !is_sscc && already_buffered {
                        PURPLE_ALREADY_BUFFERED.fetch_add(1, Ordering::Relaxed);
                    }
                }
                unsafe {
                    note_cascade_surviving_dec(TAG_ITERATOR, ptr);
                }
                if !is_sscc && !skip_purple_on_br && !already_buffered && has_list {
                    unsafe {
                        maybe_buffer_purple_candidate(TAG_ITERATOR, ptr);
                    }
                }
                return;
            }
            unsafe {
                drain_released_worklist(TAG_ITERATOR, ptr);
            }
        }
        TAG_TASK => {
            let (rc_after, already_buffered) = unsafe {
                let task = &mut *(ptr as *mut TalqorTask);
                debug_assert!(
                    task.ref_count > 0,
                    "ARC double-release TAG_TASK ptr={:#x} rc={}",
                    ptr,
                    task.ref_count
                );
                if task.ref_count <= 0 {
                    return;
                }
                task.ref_count -= 1;
                (task.ref_count, (task.gc_flags & GC_FLAG_BUFFERED) != 0)
            };
            if rc_after > 0 {
                if runtime_counters_enabled() {
                    note_decref_nonzero_enabled(true);
                    if !is_sscc && skip_purple_on_br {
                        note_br_live_root_filtered_enabled(true);
                    } else if !is_sscc && already_buffered {
                        PURPLE_ALREADY_BUFFERED.fetch_add(1, Ordering::Relaxed);
                    }
                }
                unsafe {
                    note_cascade_surviving_dec(TAG_TASK, ptr);
                }
                if !is_sscc && !skip_purple_on_br && !already_buffered {
                    unsafe {
                        maybe_buffer_purple_candidate(TAG_TASK, ptr);
                    }
                }
                return;
            }
            unsafe {
                drain_released_worklist(TAG_TASK, ptr);
            }
        }
        TAG_PYOBJECT => {
            #[cfg(feature = "python")]
            {
                let rc_after = unsafe {
                    let obj = &mut *(ptr as *mut TalqorPyObject);
                    if obj.ref_count <= 0 {
                        return;
                    }
                    obj.ref_count -= 1;
                    obj.ref_count
                };
                if rc_after > 0 {
                    note_decref_nonzero(false);
                } else {
                    note_arc_deallocation();
                    unsafe {
                        drop(Box::from_raw(ptr as *mut TalqorPyObject));
                    }
                }
            }
        }
        TAG_TENSOR => {
            if runtime_counters_enabled()
                && ptr != 0
                && unsafe { (*(ptr as *const TalqorTensor)).ref_count > 1 }
            {
                note_decref_nonzero_enabled(false);
            }
            talqor_tensor_release_internal(ptr);
        }
        _ => {}
    }
}

#[inline(always)]
fn talqor_arc_release_impl(tag: i64, ptr: i64, skip_purple_on_br: bool) {
    if ptr == 0 {
        return;
    }
    counter_inc(&ARC_RELEASE_CALLS);
    match tag {
        TAG_OBJECT => {
            let (rc_after, vtable_ptr) = unsafe {
                let header = &mut *(ptr as *mut TalqorObjectHeader);
                debug_assert!(
                    header.ref_count > 0,
                    "ARC double-release TAG_OBJECT ptr={:#x} rc={}",
                    ptr,
                    header.ref_count
                );
                if header.ref_count <= 0 {
                    return;
                }
                header.ref_count -= 1;
                (header.ref_count, header.vtable_ptr)
            };
            if rc_after > 0 {
                let is_sscc = is_sscc_family_mode(runtime_cycle_collector_mode());
                if runtime_counters_enabled() {
                    let is_cc = unsafe { is_cycle_capable_node(TAG_OBJECT, ptr) };
                    note_decref_nonzero_enabled(is_cc);
                    if !is_sscc && skip_purple_on_br {
                        note_br_live_root_filtered_enabled(is_cc);
                    } else if !is_sscc && (vtable_ptr & HDR_VTABLE_FLAG_PURPLE) != 0 {
                        PURPLE_ALREADY_BUFFERED.fetch_add(1, Ordering::Relaxed);
                    }
                }
                unsafe {
                    note_cascade_surviving_dec(TAG_OBJECT, ptr);
                }
                if is_sscc || skip_purple_on_br || (vtable_ptr & HDR_VTABLE_FAST_DEC_MASK) != 0 {
                    return;
                }
                unsafe {
                    buffer_object_purple_or_mark_acyclic(ptr);
                }
                return;
            }
            unsafe {
                destroy_released_object(ptr);
            }
        }
        TAG_LIST => {
            let (rc_after, list_flags, skip_purple) = unsafe {
                let list = &mut *(ptr as *mut TalqorList);
                debug_assert!(
                    list.ref_count > 0,
                    "ARC double-release TAG_LIST ptr={:#x} rc={}",
                    ptr,
                    list.ref_count
                );
                if list.ref_count <= 0 {
                    return;
                }
                list.ref_count -= 1;
                let skip = (list.flags & LIST_FLAG_FAST_DEC_MASK) != 0
                    || (!list.has_tags() && !is_cycle_capable_elem_tag(list.elem_tag));
                (list.ref_count, list.flags, skip)
            };
            if rc_after > 0 {
                let is_sscc = is_sscc_family_mode(runtime_cycle_collector_mode());
                if runtime_counters_enabled() {
                    let is_cc = unsafe { is_cycle_capable_node(TAG_LIST, ptr) };
                    note_decref_nonzero_enabled(is_cc);
                    if !is_sscc && skip_purple_on_br {
                        note_br_live_root_filtered_enabled(is_cc);
                    } else if !is_sscc && (list_flags & LIST_FLAG_GC_BUFFERED) != 0 {
                        PURPLE_ALREADY_BUFFERED.fetch_add(1, Ordering::Relaxed);
                    }
                }
                unsafe {
                    note_cascade_surviving_dec(TAG_LIST, ptr);
                }
                if is_sscc || skip_purple_on_br || skip_purple {
                    return;
                }
                unsafe {
                    buffer_list_purple(ptr);
                }
                return;
            }
            unsafe {
                destroy_released_list(ptr);
            }
        }
        TAG_STRING => {
            let rc_after = unsafe {
                let string = &mut *(ptr as *mut TalqorString);
                if string.ref_count == IMMORTAL_STRING_REFCOUNT {
                    return;
                }
                debug_assert!(
                    string.ref_count > 0,
                    "ARC double-release TAG_STRING ptr={:#x} rc={}",
                    ptr,
                    string.ref_count
                );
                if string.ref_count <= 0 {
                    return;
                }
                string.ref_count -= 1;
                string.ref_count
            };
            if rc_after > 0 {
                note_decref_nonzero(false);
            } else {
                unsafe {
                    destroy_released_string(ptr);
                }
            }
        }
        TAG_WEAK => {
            let wc_after = unsafe {
                let cb = &mut *(ptr as *mut WeakControlBlock);
                debug_assert!(
                    cb.weak_count > 0,
                    "ARC double-release TAG_WEAK ptr={:#x} wc={}",
                    ptr,
                    cb.weak_count
                );
                if cb.weak_count <= 0 {
                    return;
                }
                cb.weak_count -= 1;
                cb.weak_count
            };
            if wc_after > 0 {
                note_decref_nonzero(false);
            } else {
                unsafe {
                    destroy_released_weak(ptr);
                }
            }
        }
        TAG_TUPLE | TAG_DICT | TAG_VECTOR | TAG_CLOSURE | TAG_ITERATOR | TAG_TASK
        | TAG_PYOBJECT | TAG_TENSOR => {
            release_other_arc_tag(tag, ptr, skip_purple_on_br);
        }
        _ => {}
    }
}

/// Decrement the reference count and free if it reaches zero.
#[no_mangle]
pub extern "C" fn talqor_arc_release(tag: i64, ptr: i64) {
    talqor_arc_release_impl(tag, ptr, false);
}

/// Joisha (ISMM 2007 §3.4) live-root-filtered ARC release entrypoint: skips Bacon–Rajan
/// purple buffering on surviving (`rc_after > 0`) decrements because a distinct dominating
/// post-live stack root provably keeps the referent strongly reachable.
#[no_mangle]
pub extern "C" fn talqor_arc_release_live_root_filtered(tag: i64, ptr: i64) {
    talqor_arc_release_impl(tag, ptr, true);
}

/// Flush stdout (useful after write_* calls without newline)
#[no_mangle]
pub extern "C" fn talqor_flush() {
    use std::io::Write;
    let _ = std::io::stdout().flush();
}

// ---------------------------------------------------------------------------
// Stdlib: math functions (Phase 3)
// ---------------------------------------------------------------------------

#[no_mangle]
pub extern "C" fn talqor_math_sqrt(x: f64) -> f64 {
    x.sqrt()
}

#[no_mangle]
pub extern "C" fn talqor_math_sin(x: f64) -> f64 {
    x.sin()
}

#[no_mangle]
pub extern "C" fn talqor_math_cos(x: f64) -> f64 {
    x.cos()
}

#[no_mangle]
pub extern "C" fn talqor_math_tan(x: f64) -> f64 {
    x.tan()
}

#[no_mangle]
pub extern "C" fn talqor_math_asin(x: f64) -> f64 {
    x.asin()
}

#[no_mangle]
pub extern "C" fn talqor_math_acos(x: f64) -> f64 {
    x.acos()
}

#[no_mangle]
pub extern "C" fn talqor_math_atan(x: f64) -> f64 {
    x.atan()
}

#[no_mangle]
pub extern "C" fn talqor_math_atan2(y: f64, x: f64) -> f64 {
    y.atan2(x)
}

#[no_mangle]
pub extern "C" fn talqor_math_log(x: f64) -> f64 {
    x.ln()
}

#[no_mangle]
pub extern "C" fn talqor_math_log10(x: f64) -> f64 {
    x.log10()
}

#[no_mangle]
pub extern "C" fn talqor_math_log2(x: f64) -> f64 {
    x.log2()
}

#[no_mangle]
pub extern "C" fn talqor_math_exp(x: f64) -> f64 {
    x.exp()
}

#[no_mangle]
pub extern "C" fn talqor_math_floor(x: f64) -> f64 {
    x.floor()
}

#[no_mangle]
pub extern "C" fn talqor_math_ceil(x: f64) -> f64 {
    x.ceil()
}

#[no_mangle]
pub extern "C" fn talqor_math_round(x: f64) -> f64 {
    x.round()
}

#[no_mangle]
pub extern "C" fn talqor_math_abs_f64(x: f64) -> f64 {
    x.abs()
}

#[no_mangle]
pub extern "C" fn talqor_math_abs_i64(x: i64) -> i64 {
    x.wrapping_abs()
}

#[no_mangle]
pub extern "C" fn talqor_math_min_i64(a: i64, b: i64) -> i64 {
    a.min(b)
}

#[no_mangle]
pub extern "C" fn talqor_math_max_i64(a: i64, b: i64) -> i64 {
    a.max(b)
}

#[no_mangle]
pub extern "C" fn talqor_math_min_f64(a: f64, b: f64) -> f64 {
    a.min(b)
}

#[no_mangle]
pub extern "C" fn talqor_math_max_f64(a: f64, b: f64) -> f64 {
    a.max(b)
}

// ---------------------------------------------------------------------------
// Stdlib: string functions (Phase 3)
// ---------------------------------------------------------------------------

#[no_mangle]
pub extern "C" fn talqor_str_upper(ptr: i64) -> i64 {
    if ptr == 0 {
        return talqor_str_lit(b"".as_ptr(), 0);
    }
    let s = unsafe { &*(ptr as *const String) };
    let out = s.to_uppercase();
    counter_add(&STRING_BYTES_COPIED, out.len() as u64);
    string_ptr(out)
}

#[no_mangle]
pub extern "C" fn talqor_str_lower(ptr: i64) -> i64 {
    if ptr == 0 {
        return talqor_str_lit(b"".as_ptr(), 0);
    }
    let s = unsafe { &*(ptr as *const String) };
    let out = s.to_lowercase();
    counter_add(&STRING_BYTES_COPIED, out.len() as u64);
    string_ptr(out)
}

#[no_mangle]
pub extern "C" fn talqor_str_trim(ptr: i64) -> i64 {
    if ptr == 0 {
        return talqor_str_lit(b"".as_ptr(), 0);
    }
    let s = unsafe { &*(ptr as *const String) };
    let out = s.trim().to_string();
    counter_add(&STRING_BYTES_COPIED, out.len() as u64);
    string_ptr(out)
}

#[no_mangle]
pub extern "C" fn talqor_str_contains(s: i64, needle: i64) -> i64 {
    if s == 0 || needle == 0 {
        return 0;
    }
    let s_str = unsafe { &*(s as *const String) };
    let n_str = unsafe { &*(needle as *const String) };
    if s_str.contains(n_str.as_str()) {
        1
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn talqor_str_starts_with(s: i64, prefix: i64) -> i64 {
    if s == 0 || prefix == 0 {
        return 0;
    }
    let s_str = unsafe { &*(s as *const String) };
    let p_str = unsafe { &*(prefix as *const String) };
    if s_str.starts_with(p_str.as_str()) {
        1
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn talqor_str_ends_with(s: i64, suffix: i64) -> i64 {
    if s == 0 || suffix == 0 {
        return 0;
    }
    let s_str = unsafe { &*(s as *const String) };
    let su_str = unsafe { &*(suffix as *const String) };
    if s_str.ends_with(su_str.as_str()) {
        1
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn talqor_str_replace(s: i64, from: i64, to: i64) -> i64 {
    if s == 0 {
        return talqor_str_lit(b"".as_ptr(), 0);
    }
    let s_str = unsafe { &*(s as *const String) };
    let from_str = if from == 0 {
        ""
    } else {
        unsafe { &*(from as *const String) }.as_str()
    };
    let to_str = if to == 0 {
        ""
    } else {
        unsafe { &*(to as *const String) }.as_str()
    };
    let out = s_str.replace(from_str, to_str);
    counter_add(&STRING_BYTES_COPIED, out.len() as u64);
    string_ptr(out)
}

#[no_mangle]
pub extern "C" fn talqor_str_split(s: i64, sep: i64) -> i64 {
    let list_ptr = talqor_typed_list_with_capacity(TAG_STRING, 0);
    if s == 0 {
        return list_ptr;
    }
    let s_str = unsafe { &*(s as *const String) };
    let sep_str = if sep == 0 {
        " "
    } else {
        unsafe { &*(sep as *const String) }.as_str()
    };
    for part in s_str.split(sep_str) {
        counter_add(&STRING_BYTES_COPIED, part.len() as u64);
        let part_ptr = string_ptr(part.to_string());
        talqor_typed_list_push_ptr(list_ptr, TAG_STRING, part_ptr, 0);
    }
    list_ptr
}

// ---------------------------------------------------------------------------
// Stdlib: io functions (Phase 3)
// ---------------------------------------------------------------------------

#[no_mangle]
pub extern "C" fn talqor_io_read_line() -> i64 {
    let mut line = String::new();
    match std::io::stdin().read_line(&mut line) {
        Ok(_) => {
            while line.ends_with('\n') || line.ends_with('\r') {
                line.pop();
            }
            string_ptr(line)
        }
        Err(_) => string_ptr(String::new()),
    }
}

#[no_mangle]
pub extern "C" fn talqor_io_read_file(path_ptr: i64) -> i64 {
    if path_ptr == 0 {
        return string_ptr(String::new());
    }
    let path = unsafe { &*(path_ptr as *const String) };
    match std::fs::read_to_string(path.as_str()) {
        Ok(content) => string_ptr(content),
        Err(_) => string_ptr(String::new()),
    }
}

#[no_mangle]
pub extern "C" fn talqor_io_write_file(path_ptr: i64, content_ptr: i64) -> i64 {
    if path_ptr == 0 {
        return 0;
    }
    let path = unsafe { &*(path_ptr as *const String) };
    let content = if content_ptr == 0 {
        ""
    } else {
        unsafe { &*(content_ptr as *const String) }.as_str()
    };
    match std::fs::write(path.as_str(), content) {
        Ok(_) => 1,
        Err(_) => 0,
    }
}

#[no_mangle]
pub extern "C" fn talqor_io_file_exists(path_ptr: i64) -> i64 {
    if path_ptr == 0 {
        return 0;
    }
    let path = unsafe { &*(path_ptr as *const String) };
    if std::path::Path::new(path.as_str()).exists() {
        1
    } else {
        0
    }
}

// ---------------------------------------------------------------------------
// Stdlib: json / sys / path / scientific kernels / brook web (v1.1)
// ---------------------------------------------------------------------------

#[no_mangle]
pub extern "C" fn talqor_json_loads_object(src_ptr: i64) -> i64 {
    let _defer = GcDeferGuard::enter();
    let source = clone_string(src_ptr);
    match serde_json::from_str::<serde_json::Value>(&source) {
        Ok(serde_json::Value::Object(map)) => {
            let (tag, data) = json_to_tagged(&serde_json::Value::Object(map));
            debug_assert_eq!(tag, TAG_DICT);
            data
        }
        Ok(_) => {
            raise_runtime_error("json.loads_object expected a JSON object root");
            talqor_dict_new()
        }
        Err(error) => {
            raise_runtime_error(format!("json parse error: {}", error));
            talqor_dict_new()
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_json_loads_array(src_ptr: i64) -> i64 {
    let _defer = GcDeferGuard::enter();
    let source = clone_string(src_ptr);
    match serde_json::from_str::<serde_json::Value>(&source) {
        Ok(serde_json::Value::Array(items)) => {
            let (tag, data) = json_to_tagged(&serde_json::Value::Array(items));
            debug_assert_eq!(tag, TAG_LIST);
            data
        }
        Ok(_) => {
            raise_runtime_error("json.loads_array expected a JSON array root");
            talqor_list_new()
        }
        Err(error) => {
            raise_runtime_error(format!("json parse error: {}", error));
            talqor_list_new()
        }
    }
}

fn talqor_json_write(value: serde_json::Value, pretty: bool, empty: &str) -> i64 {
    let encoded = if pretty {
        serde_json::to_string_pretty(&value)
    } else {
        serde_json::to_string(&value)
    };
    match encoded {
        Ok(text) => string_ptr(text),
        Err(error) => {
            raise_runtime_error(format!("json encode error: {}", error));
            string_ptr(empty)
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_json_dumps_dict(dict_ptr: i64) -> i64 {
    talqor_json_write(tagged_to_json(TAG_DICT, dict_ptr), false, "{}")
}

#[no_mangle]
pub extern "C" fn talqor_json_dumps_list(list_ptr: i64) -> i64 {
    talqor_json_write(tagged_to_json(TAG_LIST, list_ptr), false, "[]")
}

#[no_mangle]
pub extern "C" fn talqor_json_pretty_dict(dict_ptr: i64) -> i64 {
    talqor_json_write(tagged_to_json(TAG_DICT, dict_ptr), true, "{}")
}

#[no_mangle]
pub extern "C" fn talqor_json_pretty_list(list_ptr: i64) -> i64 {
    talqor_json_write(tagged_to_json(TAG_LIST, list_ptr), true, "[]")
}

#[no_mangle]
pub extern "C" fn talqor_sys_arg_count() -> i64 {
    std::env::args().count() as i64
}

#[no_mangle]
pub extern "C" fn talqor_sys_arg_at(index: i64) -> i64 {
    if index < 0 {
        return string_ptr("");
    }
    let args: Vec<String> = std::env::args().collect();
    args.get(index as usize)
        .cloned()
        .map(string_ptr)
        .unwrap_or_else(|| string_ptr(""))
}

#[no_mangle]
pub extern "C" fn talqor_sys_cwd() -> i64 {
    match std::env::current_dir() {
        Ok(path) => string_ptr(path.to_string_lossy().to_string()),
        Err(_) => string_ptr(""),
    }
}

#[no_mangle]
pub extern "C" fn talqor_sys_env(name_ptr: i64) -> i64 {
    match std::env::var(clone_string(name_ptr)) {
        Ok(value) => string_ptr(value),
        Err(_) => string_ptr(""),
    }
}

#[no_mangle]
pub extern "C" fn talqor_path_join(base_ptr: i64, child_ptr: i64) -> i64 {
    let mut path = PathBuf::from(clone_string(base_ptr));
    path.push(clone_string(child_ptr));
    string_ptr(path.to_string_lossy().to_string())
}

#[no_mangle]
pub extern "C" fn talqor_path_basename(path_ptr: i64) -> i64 {
    let path_string = clone_string(path_ptr);
    let path = Path::new(&path_string);
    let value = path
        .file_name()
        .map(|name| name.to_string_lossy().to_string())
        .unwrap_or_default();
    string_ptr(value)
}

#[no_mangle]
pub extern "C" fn talqor_path_dirname(path_ptr: i64) -> i64 {
    let path_string = clone_string(path_ptr);
    let path = Path::new(&path_string);
    let value = path
        .parent()
        .map(|parent| parent.to_string_lossy().to_string())
        .unwrap_or_else(|| ".".to_string());
    string_ptr(value)
}

#[no_mangle]
pub extern "C" fn talqor_path_stem(path_ptr: i64) -> i64 {
    let path_string = clone_string(path_ptr);
    let path = Path::new(&path_string);
    let value = path
        .file_stem()
        .map(|stem| stem.to_string_lossy().to_string())
        .unwrap_or_default();
    string_ptr(value)
}

#[no_mangle]
pub extern "C" fn talqor_path_extension(path_ptr: i64) -> i64 {
    let path_string = clone_string(path_ptr);
    let path = Path::new(&path_string);
    let value = path
        .extension()
        .map(|ext| ext.to_string_lossy().to_string())
        .unwrap_or_default();
    string_ptr(value)
}

#[no_mangle]
pub extern "C" fn talqor_path_normalize(path_ptr: i64) -> i64 {
    let path = PathBuf::from(clone_string(path_ptr));
    let value = path
        .components()
        .collect::<PathBuf>()
        .to_string_lossy()
        .to_string();
    string_ptr(value)
}

static MONOTONIC_CLOCK_ORIGIN: OnceLock<Instant> = OnceLock::new();

#[no_mangle]
pub extern "C" fn talqor_time_now_ns() -> i64 {
    let origin = MONOTONIC_CLOCK_ORIGIN.get_or_init(Instant::now);
    Instant::now()
        .saturating_duration_since(*origin)
        .as_nanos()
        .min(i64::MAX as u128) as i64
}

#[no_mangle]
pub extern "C" fn talqor_time_now_ms() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|duration| duration.as_millis() as i64)
        .unwrap_or(0)
}

#[no_mangle]
pub extern "C" fn talqor_time_now_unix() -> f64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|duration| duration.as_secs_f64())
        .unwrap_or(0.0)
}

#[no_mangle]
pub extern "C" fn talqor_time_sleep_ms(ms: i64) {
    if ms <= 0 {
        return;
    }
    std::thread::sleep(std::time::Duration::from_millis(ms as u64));
}

#[no_mangle]
pub extern "C" fn talqor_hash_sha1(value_ptr: i64) -> i64 {
    let value = clone_string(value_ptr);
    let mut hasher = Sha1::new();
    hasher.update(value.as_bytes());
    let digest = hasher.finalize();
    string_ptr(digest_hex(&digest))
}

#[no_mangle]
pub extern "C" fn talqor_hash_sha256(value_ptr: i64) -> i64 {
    let value = clone_string(value_ptr);
    let mut hasher = Sha256::new();
    hasher.update(value.as_bytes());
    let digest = hasher.finalize();
    string_ptr(digest_hex(&digest))
}

#[no_mangle]
pub extern "C" fn talqor_vec_from_list(list_ptr: i64) -> i64 {
    if list_ptr == 0 {
        return talqor_vec_new();
    }
    let list = unsafe { &*(list_ptr as *const TalqorList) };
    let slice = talqor_list_data_slice(list);
    let elements = match list.elem_tag {
        TAG_FLOAT => slice
            .iter()
            .map(|&bits| f64::from_bits(bits as u64))
            .collect(),
        TAG_INT => slice.iter().map(|&v| v as f64).collect(),
        TAG_BOOL => slice
            .iter()
            .map(|&v| if v != 0 { 1.0 } else { 0.0 })
            .collect(),
        LIST_ELEM_DYNAMIC => (0..slice.len())
            .map(|index| list_number_to_f64(list, index))
            .collect(),
        _ => vec![0.0; slice.len()],
    };
    talqor_vec_from_elements(elements)
}

#[no_mangle]
pub extern "C" fn talqor_vec_sum(ptr: i64) -> f64 {
    if ptr == 0 {
        return 0.0;
    }
    let vec = unsafe { &*(ptr as *const TalqorVector) };
    vec.elements.iter().copied().sum()
}

#[no_mangle]
pub extern "C" fn talqor_vec_mean(ptr: i64) -> f64 {
    if ptr == 0 {
        return 0.0;
    }
    let vec = unsafe { &*(ptr as *const TalqorVector) };
    let values = vec.elements.as_slice();
    if values.is_empty() {
        0.0
    } else {
        values.iter().copied().sum::<f64>() / values.len() as f64
    }
}

#[no_mangle]
pub extern "C" fn talqor_vec_dot(lhs_ptr: i64, rhs_ptr: i64) -> f64 {
    if lhs_ptr == 0 || rhs_ptr == 0 {
        return 0.0;
    }
    let lhs = unsafe { &*(lhs_ptr as *const TalqorVector) };
    let rhs = unsafe { &*(rhs_ptr as *const TalqorVector) };
    let lhs_values = lhs.elements.as_slice();
    let rhs_values = rhs.elements.as_slice();
    let len = lhs_values.len().min(rhs_values.len());
    let mut sum = 0.0;
    for index in 0..len {
        sum += lhs_values[index] * rhs_values[index];
    }
    sum
}

fn talqor_vec_binary(lhs_ptr: i64, rhs_ptr: i64, op: impl Fn(f64, f64) -> f64) -> i64 {
    if lhs_ptr == 0 || rhs_ptr == 0 {
        return talqor_vec_new();
    }
    let lhs = unsafe { &*(lhs_ptr as *const TalqorVector) };
    let rhs = unsafe { &*(rhs_ptr as *const TalqorVector) };
    let lhs_values = lhs.elements.as_slice();
    let rhs_values = rhs.elements.as_slice();
    let len = lhs_values.len().min(rhs_values.len());
    let mut out = vec![0.0; len];
    for index in 0..len {
        out[index] = op(lhs_values[index], rhs_values[index]);
    }
    talqor_vec_from_elements(out)
}

#[no_mangle]
pub extern "C" fn talqor_vec_add(lhs_ptr: i64, rhs_ptr: i64) -> i64 {
    talqor_vec_binary(lhs_ptr, rhs_ptr, |left, right| left + right)
}

#[no_mangle]
pub extern "C" fn talqor_vec_sub(lhs_ptr: i64, rhs_ptr: i64) -> i64 {
    talqor_vec_binary(lhs_ptr, rhs_ptr, |left, right| left - right)
}

#[no_mangle]
pub extern "C" fn talqor_vec_scale(ptr: i64, factor: f64) -> i64 {
    if ptr == 0 {
        return talqor_vec_new();
    }
    let vec = unsafe { &*(ptr as *const TalqorVector) };
    let values = vec.elements.as_slice();
    let mut out = vec![0.0; values.len()];
    for index in 0..values.len() {
        out[index] = values[index] * factor;
    }
    talqor_vec_from_elements(out)
}

#[no_mangle]
pub extern "C" fn talqor_vec_std(ptr: i64) -> f64 {
    if ptr == 0 {
        return 0.0;
    }
    let vec = unsafe { &*(ptr as *const TalqorVector) };
    let values = vec.elements.as_slice();
    if values.is_empty() {
        return 0.0;
    }
    let mean = values.iter().copied().sum::<f64>() / values.len() as f64;
    let mut squared_delta_sum = 0.0;
    for value in values {
        let delta = *value - mean;
        squared_delta_sum += delta * delta;
    }
    let variance = squared_delta_sum / values.len() as f64;
    variance.sqrt()
}

struct TalqorBrookRoute {
    method: String,
    path: String,
    body: String,
    content_type: &'static str,
}

struct TalqorBrookApp {
    addr: String,
    routes: Vec<TalqorBrookRoute>,
}

fn talqor_brook_upsert_route(
    app: &mut TalqorBrookApp,
    method: String,
    path: String,
    body: String,
    content_type: &'static str,
) {
    if let Some(route) = app
        .routes
        .iter_mut()
        .find(|route| route.method == method && route.path == path)
    {
        route.body = body;
        route.content_type = content_type;
        return;
    }
    app.routes.push(TalqorBrookRoute {
        method,
        path,
        body,
        content_type,
    });
}

#[no_mangle]
pub extern "C" fn talqor_brook_new(addr_ptr: i64) -> i64 {
    let addr = clone_string(addr_ptr);
    let addr = if addr.is_empty() {
        "127.0.0.1:8080".to_string()
    } else {
        addr
    };
    Box::into_raw(Box::new(TalqorBrookApp {
        addr,
        routes: Vec::new(),
    })) as i64
}

#[no_mangle]
pub extern "C" fn talqor_brook_text(app_ptr: i64, path_ptr: i64, body_ptr: i64) {
    if app_ptr == 0 {
        return;
    }
    let app = unsafe { &mut *(app_ptr as *mut TalqorBrookApp) };
    talqor_brook_upsert_route(
        app,
        "GET".to_string(),
        clone_string(path_ptr),
        clone_string(body_ptr),
        "text/plain; charset=utf-8",
    );
}

#[no_mangle]
pub extern "C" fn talqor_brook_json_object(app_ptr: i64, path_ptr: i64, dict_ptr: i64) {
    if app_ptr == 0 {
        return;
    }
    let app = unsafe { &mut *(app_ptr as *mut TalqorBrookApp) };
    let body_ptr = talqor_json_dumps_dict(dict_ptr);
    let body = clone_string(body_ptr);
    talqor_arc_release(TAG_STRING, body_ptr);
    talqor_brook_upsert_route(
        app,
        "GET".to_string(),
        clone_string(path_ptr),
        body,
        "application/json",
    );
}

#[no_mangle]
pub extern "C" fn talqor_brook_json_array(app_ptr: i64, path_ptr: i64, list_ptr: i64) {
    if app_ptr == 0 {
        return;
    }
    let app = unsafe { &mut *(app_ptr as *mut TalqorBrookApp) };
    let body_ptr = talqor_json_dumps_list(list_ptr);
    let body = clone_string(body_ptr);
    talqor_arc_release(TAG_STRING, body_ptr);
    talqor_brook_upsert_route(
        app,
        "GET".to_string(),
        clone_string(path_ptr),
        body,
        "application/json",
    );
}

#[no_mangle]
pub extern "C" fn talqor_brook_text_method(
    app_ptr: i64,
    method_ptr: i64,
    path_ptr: i64,
    body_ptr: i64,
) {
    if app_ptr == 0 {
        return;
    }
    let app = unsafe { &mut *(app_ptr as *mut TalqorBrookApp) };
    talqor_brook_upsert_route(
        app,
        clone_string(method_ptr).to_uppercase(),
        clone_string(path_ptr),
        clone_string(body_ptr),
        "text/plain; charset=utf-8",
    );
}

#[no_mangle]
pub extern "C" fn talqor_brook_html_method(
    app_ptr: i64,
    method_ptr: i64,
    path_ptr: i64,
    body_ptr: i64,
) {
    if app_ptr == 0 {
        return;
    }
    let app = unsafe { &mut *(app_ptr as *mut TalqorBrookApp) };
    talqor_brook_upsert_route(
        app,
        clone_string(method_ptr).to_uppercase(),
        clone_string(path_ptr),
        clone_string(body_ptr),
        "text/html; charset=utf-8",
    );
}

#[no_mangle]
pub extern "C" fn talqor_brook_json_object_method(
    app_ptr: i64,
    method_ptr: i64,
    path_ptr: i64,
    dict_ptr: i64,
) {
    if app_ptr == 0 {
        return;
    }
    let app = unsafe { &mut *(app_ptr as *mut TalqorBrookApp) };
    let body_ptr = talqor_json_dumps_dict(dict_ptr);
    let body = clone_string(body_ptr);
    talqor_arc_release(TAG_STRING, body_ptr);
    talqor_brook_upsert_route(
        app,
        clone_string(method_ptr).to_uppercase(),
        clone_string(path_ptr),
        body,
        "application/json",
    );
}

#[no_mangle]
pub extern "C" fn talqor_brook_json_array_method(
    app_ptr: i64,
    method_ptr: i64,
    path_ptr: i64,
    list_ptr: i64,
) {
    if app_ptr == 0 {
        return;
    }
    let app = unsafe { &mut *(app_ptr as *mut TalqorBrookApp) };
    let body_ptr = talqor_json_dumps_list(list_ptr);
    let body = clone_string(body_ptr);
    talqor_arc_release(TAG_STRING, body_ptr);
    talqor_brook_upsert_route(
        app,
        clone_string(method_ptr).to_uppercase(),
        clone_string(path_ptr),
        body,
        "application/json",
    );
}

#[no_mangle]
pub extern "C" fn talqor_brook_run(app_ptr: i64) {
    if app_ptr == 0 {
        return;
    }
    let app = unsafe { &*(app_ptr as *const TalqorBrookApp) };
    let server = match tiny_http::Server::http(&app.addr) {
        Ok(server) => server,
        Err(error) => {
            raise_runtime_error(format!("brook bind error on {}: {}", app.addr, error));
            return;
        }
    };

    println!("brook listening on http://{}", app.addr);
    for request in server.incoming_requests() {
        let method = request.method().as_str().to_uppercase();
        let route = app
            .routes
            .iter()
            .find(|route| route.method == method && route.path == request.url());
        let response = if let Some(route) = route {
            let header = tiny_http::Header::from_bytes(
                b"Content-Type".as_slice(),
                route.content_type.as_bytes(),
            );
            let mut response = tiny_http::Response::from_string(route.body.clone())
                .with_status_code(tiny_http::StatusCode(200));
            if let Ok(header) = header {
                response = response.with_header(header);
            }
            response
        } else {
            tiny_http::Response::from_string("not found")
                .with_status_code(tiny_http::StatusCode(404))
        };
        let _ = request.respond(response);
    }
}

// ---------------------------------------------------------------------------
// Phase 4: Async task runtime (ADR 0003)
// ---------------------------------------------------------------------------
//
// The task ABI is intentionally tiny: one heap struct per task, polled by a
// single-threaded cooperative scheduler. A task's resume function is a
// compiler-emitted `f__resume(task) -> i64` that returns one of the TASK_*
// status codes. Timer waits park the host thread; there are no OS-level
// async primitives in v1.

/// Task "kind" tells the scheduler how to poll special built-in tasks
/// whose resume function is supplied by the runtime (timers, I/O stubs).
/// User-defined async functions all use `TASK_KIND_USER`.
pub const TASK_KIND_USER: i64 = 0;
pub const TASK_KIND_TIMER: i64 = 1;
pub const TASK_KIND_READY: i64 = 2; // already READY at construction (value literal task)
pub const TASK_KIND_IO_READ_LINE: i64 = 3;

const TASK_INLINE_I64_SLOTS: usize = 4;
const TASK_INLINE_F64_SLOTS: usize = 2;

struct TalqorIoReadLineState {
    line: Option<String>,
    error: Option<String>,
}

pub struct TalqorTask {
    pub ref_count: i64,
    pub kind: i64,
    pub state: i64,  // resume state id; 0 = first entry
    pub status: i64, // TASK_PENDING / READY / ERROR
    pub result_tag: i64,
    pub result_val: i64, // bit-packed i64/f64/bool
    pub error_tag: i64,
    pub error_val: i64,
    pub awaiting: i64,        // child task pointer (owned +1), or 0
    pub resume_fn: i64,       // function pointer to f__resume, or 0
    pub local_i64_len: usize, // total visible i64 slot count
    pub local_f64_len: usize, // total visible f64 slot count
    pub inline_i64: [i64; TASK_INLINE_I64_SLOTS],
    pub inline_f64: [f64; TASK_INLINE_F64_SLOTS],
    pub locals_i64: Vec<i64>, // overflow scalar locals above inline capacity
    pub locals_f64: Vec<f64>, // overflow float locals above inline capacity
    pub local_ptr_tags: Vec<i64>,
    pub local_ptr_values: Vec<i64>,
    pub timer_deadline_ms: i64, // 0 = no timer
    pub io_state: i64,          // task-kind-specific host state, or 0
    pub gc_flags: u8,
    pub gc_buf_slot: u32,
}

impl Drop for TalqorTask {
    fn drop(&mut self) {
        let was_buf = (self.gc_flags & GC_FLAG_BUFFERED) != 0;
        self.gc_flags &= !(GC_FLAG_BUFFERED | GC_FLAG_IN_OLD);
        if was_buf {
            remove_gc_root_key_on_drop((TAG_TASK, self as *mut TalqorTask as usize));
        }
    }
}

impl TalqorTask {
    pub fn i64_slot_count(&self) -> usize {
        self.local_i64_len
    }

    pub fn f64_slot_count(&self) -> usize {
        self.local_f64_len
    }

    fn set_local_i64(&mut self, slot: i64, value: i64) {
        if slot < 0 {
            return;
        }
        let i = slot as usize;
        if i >= self.local_i64_len {
            return;
        }
        if i < TASK_INLINE_I64_SLOTS {
            self.inline_i64[i] = value;
        } else if let Some(slot) = self.locals_i64.get_mut(i - TASK_INLINE_I64_SLOTS) {
            *slot = value;
        }
    }

    fn get_local_i64(&self, slot: i64) -> i64 {
        if slot < 0 {
            return 0;
        }
        let i = slot as usize;
        if i >= self.local_i64_len {
            return 0;
        }
        if i < TASK_INLINE_I64_SLOTS {
            self.inline_i64[i]
        } else {
            self.locals_i64
                .get(i - TASK_INLINE_I64_SLOTS)
                .copied()
                .unwrap_or(0)
        }
    }

    fn set_local_f64(&mut self, slot: i64, value: f64) {
        if slot < 0 {
            return;
        }
        let i = slot as usize;
        if i >= self.local_f64_len {
            return;
        }
        if i < TASK_INLINE_F64_SLOTS {
            self.inline_f64[i] = value;
        } else if let Some(slot) = self.locals_f64.get_mut(i - TASK_INLINE_F64_SLOTS) {
            *slot = value;
        }
    }

    fn get_local_f64(&self, slot: i64) -> f64 {
        if slot < 0 {
            return 0.0;
        }
        let i = slot as usize;
        if i >= self.local_f64_len {
            return 0.0;
        }
        if i < TASK_INLINE_F64_SLOTS {
            self.inline_f64[i]
        } else {
            self.locals_f64
                .get(i - TASK_INLINE_F64_SLOTS)
                .copied()
                .unwrap_or(0.0)
        }
    }
}

fn task_heap_i64_slots(total_slots: usize) -> usize {
    total_slots.saturating_sub(TASK_INLINE_I64_SLOTS)
}

fn task_heap_f64_slots(total_slots: usize) -> usize {
    total_slots.saturating_sub(TASK_INLINE_F64_SLOTS)
}

fn task_allocation_bytes(i64_slots: usize, f64_slots: usize) -> usize {
    size_of::<TalqorTask>()
        + task_heap_i64_slots(i64_slots) * size_of::<i64>()
        + task_heap_f64_slots(f64_slots) * size_of::<f64>()
}

fn talqor_task_object(
    kind: i64,
    status: i64,
    result_tag: i64,
    result_val: i64,
    resume_fn: i64,
    i64_slots: usize,
    f64_slots: usize,
    timer_deadline_ms: i64,
    io_state: i64,
) -> TalqorTask {
    TalqorTask {
        ref_count: 1,
        kind,
        state: 0,
        status,
        result_tag,
        result_val,
        error_tag: TAG_NONE,
        error_val: 0,
        awaiting: 0,
        resume_fn,
        local_i64_len: i64_slots,
        local_f64_len: f64_slots,
        inline_i64: [0; TASK_INLINE_I64_SLOTS],
        inline_f64: [0.0; TASK_INLINE_F64_SLOTS],
        locals_i64: vec![0; task_heap_i64_slots(i64_slots)],
        locals_f64: vec![0.0; task_heap_f64_slots(f64_slots)],
        local_ptr_tags: Vec::new(),
        local_ptr_values: Vec::new(),
        timer_deadline_ms,
        io_state,
        gc_flags: 0,
        gc_buf_slot: 0,
    }
}

#[inline]
fn finalize_task_alloc(task: TalqorTask) -> i64 {
    let alloc_bytes = task_allocation_bytes(task.local_i64_len, task.local_f64_len);
    let raw = Box::into_raw(Box::new(task)) as usize;
    note_cycle_capable_alloc(TAG_TASK, raw, alloc_bytes);
    raw as i64
}

fn now_ms() -> i64 {
    use std::time::{SystemTime, UNIX_EPOCH};
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis() as i64)
        .unwrap_or(0)
}

/// Allocate a fresh user task. `num_i64_slots` / `num_f64_slots` size the
/// spill tables; the MIR builder computes these from the source function.
#[no_mangle]
pub extern "C" fn talqor_task_new(resume_fn: i64, num_i64_slots: i64, num_f64_slots: i64) -> i64 {
    let i64_slots = num_i64_slots.max(0) as usize;
    let f64_slots = num_f64_slots.max(0) as usize;
    note_task_allocation(task_allocation_bytes(i64_slots, f64_slots));
    finalize_task_alloc(talqor_task_object(
        TASK_KIND_USER,
        TASK_PENDING,
        TAG_NONE,
        0,
        resume_fn,
        i64_slots,
        f64_slots,
        0,
        0,
    ))
}

/// Allocate a task with tagged, owning pointer spill slots. Kept separate
/// from `talqor_task_new` so the existing three-argument runtime ABI remains
/// compatible while async lowering adopts pointer-aware frames.
#[no_mangle]
pub extern "C" fn talqor_task_new_with_ptrs(
    resume_fn: i64,
    num_i64_slots: i64,
    num_f64_slots: i64,
    num_ptr_slots: i64,
) -> i64 {
    let i64_slots = num_i64_slots.max(0) as usize;
    let f64_slots = num_f64_slots.max(0) as usize;
    let ptr_slots = num_ptr_slots.max(0) as usize;
    note_task_allocation(
        task_allocation_bytes(i64_slots, f64_slots) + ptr_slots * size_of::<i64>() * 2,
    );
    let mut task = talqor_task_object(
        TASK_KIND_USER,
        TASK_PENDING,
        TAG_NONE,
        0,
        resume_fn,
        i64_slots,
        f64_slots,
        0,
        0,
    );
    task.local_ptr_tags = vec![TAG_NONE; ptr_slots];
    task.local_ptr_values = vec![0; ptr_slots];
    finalize_task_alloc(task)
}

/// Construct a timer task that becomes READY after `ms` milliseconds.
#[no_mangle]
pub extern "C" fn talqor_timer_new(ms: i64) -> i64 {
    if ms <= 0 {
        note_task_allocation(task_allocation_bytes(0, 0));
        return finalize_task_alloc(talqor_task_object(
            TASK_KIND_READY,
            TASK_READY,
            TAG_NONE,
            0,
            0,
            0,
            0,
            0,
            0,
        ));
    }

    let deadline = now_ms().saturating_add(ms.max(0));
    note_task_allocation(task_allocation_bytes(0, 0));
    finalize_task_alloc(talqor_task_object(
        TASK_KIND_TIMER,
        TASK_PENDING,
        TAG_NONE,
        0,
        0,
        0,
        0,
        deadline,
        0,
    ))
}

/// Construct an async stdin-line task. The blocking host read runs on a
/// helper thread; the scheduler polls a shared state cell until a line or
/// error is published.
#[no_mangle]
pub extern "C" fn talqor_io_read_line_async() -> i64 {
    use std::sync::{Arc, Mutex};

    let shared = Arc::new(Mutex::new(TalqorIoReadLineState {
        line: None,
        error: None,
    }));
    let thread_shared = Arc::clone(&shared);
    std::thread::spawn(move || {
        let mut line = String::new();
        let result = std::io::stdin().read_line(&mut line);
        let mut state = thread_shared.lock().unwrap_or_else(|e| e.into_inner());
        match result {
            Ok(_) => {
                if line.ends_with('\n') {
                    line.pop();
                    if line.ends_with('\r') {
                        line.pop();
                    }
                }
                state.line = Some(line);
            }
            Err(e) => {
                state.error = Some(format!("io_read_line_async failed: {}", e));
            }
        }
    });

    note_task_allocation(
        task_allocation_bytes(0, 0)
            + size_of::<std::sync::Arc<std::sync::Mutex<TalqorIoReadLineState>>>(),
    );
    finalize_task_alloc(talqor_task_object(
        TASK_KIND_IO_READ_LINE,
        TASK_PENDING,
        TAG_NONE,
        0,
        0,
        0,
        0,
        0,
        Box::into_raw(Box::new(shared)) as i64,
    ))
}

// ---- state-machine helpers called from compiler-generated code ----

#[no_mangle]
pub extern "C" fn talqor_task_get_state(task_ptr: i64) -> i64 {
    if task_ptr == 0 {
        return 0;
    }
    unsafe { (*(task_ptr as *const TalqorTask)).state }
}

#[no_mangle]
pub extern "C" fn talqor_task_set_state(task_ptr: i64, state: i64) {
    if task_ptr == 0 {
        return;
    }
    unsafe {
        (*(task_ptr as *mut TalqorTask)).state = state;
    }
}

#[no_mangle]
pub extern "C" fn talqor_task_set_local_i64(task_ptr: i64, slot: i64, value: i64) {
    if task_ptr == 0 {
        return;
    }
    let task = unsafe { &mut *(task_ptr as *mut TalqorTask) };
    task.set_local_i64(slot, value);
}

#[no_mangle]
pub extern "C" fn talqor_task_get_local_i64(task_ptr: i64, slot: i64) -> i64 {
    if task_ptr == 0 {
        return 0;
    }
    let task = unsafe { &*(task_ptr as *const TalqorTask) };
    task.get_local_i64(slot)
}

#[no_mangle]
pub extern "C" fn talqor_task_set_local_f64(task_ptr: i64, slot: i64, value: f64) {
    if task_ptr == 0 {
        return;
    }
    let task = unsafe { &mut *(task_ptr as *mut TalqorTask) };
    task.set_local_f64(slot, value);
}

#[no_mangle]
pub extern "C" fn talqor_task_get_local_f64(task_ptr: i64, slot: i64) -> f64 {
    if task_ptr == 0 {
        return 0.0;
    }
    let task = unsafe { &*(task_ptr as *const TalqorTask) };
    task.get_local_f64(slot)
}

/// Store an owning pointer in an async frame slot.
#[no_mangle]
pub extern "C" fn talqor_task_set_local_ptr(task_ptr: i64, slot: i64, tag: i64, value: i64) {
    if task_ptr == 0 || slot < 0 {
        return;
    }
    let flush_on_exit = runtime_cycle_collector_mode() != CYCLE_COLLECTOR_SSCC
        || value == 0
        || !is_cycle_capable_elem_tag(tag);
    let _defer = GcStoreDeferGuard::enter(flush_on_exit);
    let index = slot as usize;
    // T2: Check bounds and retain before taking `&mut TalqorTask` (avoids self-store aliasing).
    let in_bounds = unsafe { index < (*(task_ptr as *const TalqorTask)).local_ptr_values.len() };
    if !in_bounds {
        return;
    }
    talqor_arc_retain(tag, value);
    let (was_compressed, old_tag, old_val) = {
        let task = unsafe { &mut *(task_ptr as *mut TalqorTask) };
        let was_compressed = (task.gc_flags & GC_FLAG_IN_COMPRESSED_SCC) != 0;
        let old_tag = task.local_ptr_tags[index];
        let old_val = task.local_ptr_values[index];
        task.local_ptr_tags[index] = tag;
        task.local_ptr_values[index] = value;
        (was_compressed, old_tag, old_val)
    };
    if old_val != 0 && is_arc_tag(old_tag) {
        unsafe {
            sscc_release_old_from_container(was_compressed, old_tag, old_val);
        }
    }
}

/// Borrow a pointer spill slot. The task frame remains its owner.
#[no_mangle]
pub extern "C" fn talqor_task_get_local_ptr(task_ptr: i64, slot: i64) -> i64 {
    if task_ptr == 0 || slot < 0 {
        return 0;
    }
    let task = unsafe { &*(task_ptr as *const TalqorTask) };
    task.local_ptr_values
        .get(slot as usize)
        .copied()
        .unwrap_or(0)
}

/// Set the child task that this task is awaiting. Transfers one ref to
/// the `awaiting` slot — the caller should not release its own reference
/// to `child`. Any prior `awaiting` child is released (including self-overwrite).
#[no_mangle]
pub extern "C" fn talqor_task_set_awaiting(task_ptr: i64, child: i64) {
    if task_ptr == 0 {
        return;
    }
    let flush_on_exit = runtime_cycle_collector_mode() != CYCLE_COLLECTOR_SSCC || child == 0;
    let _defer = GcStoreDeferGuard::enter(flush_on_exit);
    let (was_compressed, prev) = {
        let task = unsafe { &mut *(task_ptr as *mut TalqorTask) };
        let was_compressed = (task.gc_flags & GC_FLAG_IN_COMPRESSED_SCC) != 0;
        let prev = task.awaiting;
        task.awaiting = child;
        (was_compressed, prev)
    };
    if prev != 0 {
        unsafe {
            sscc_release_old_from_container(was_compressed, TAG_TASK, prev);
        }
    }
}

/// Read the current awaiting child task pointer (or 0 if none). Used by
/// compiled resume code to re-fetch the child after a suspension.
#[no_mangle]
pub extern "C" fn talqor_task_get_awaiting(task_ptr: i64) -> i64 {
    if task_ptr == 0 {
        return 0;
    }
    unsafe { (*(task_ptr as *const TalqorTask)).awaiting }
}

/// Copy a child task's error payload onto self-task's error slot and mark
/// self as ERROR. Clears and releases the awaiting child. Called by
/// compiled resume code when the awaited child is in status ERROR.
#[no_mangle]
pub extern "C" fn talqor_task_propagate_error(task_ptr: i64) {
    if task_ptr == 0 {
        return;
    }
    let _defer = GcDeferGuard::enter();
    // T1: Read `child_ptr` and child error payload before taking `&mut TalqorTask`
    // so self-awaiting tasks (`child_ptr == task_ptr`) never create overlapping `&mut`/`&`.
    let child_ptr = unsafe { (*(task_ptr as *const TalqorTask)).awaiting };
    if child_ptr == 0 {
        unsafe {
            (*(task_ptr as *mut TalqorTask)).status = TASK_ERROR;
        }
        return;
    }
    let (new_err_tag, new_err_val) = unsafe {
        let child = &*(child_ptr as *const TalqorTask);
        (child.error_tag, child.error_val)
    };
    talqor_arc_retain(new_err_tag, new_err_val);
    let (was_compressed, old_err_tag, old_err_val) = {
        let task = unsafe { &mut *(task_ptr as *mut TalqorTask) };
        let was_compressed = (task.gc_flags & GC_FLAG_IN_COMPRESSED_SCC) != 0;
        let old_err_tag = task.error_tag;
        let old_err_val = task.error_val;
        task.error_tag = new_err_tag;
        task.error_val = new_err_val;
        task.awaiting = 0;
        task.status = TASK_ERROR;
        (was_compressed, old_err_tag, old_err_val)
    };
    unsafe {
        if old_err_val != 0 && is_arc_tag(old_err_tag) {
            sscc_release_old_from_container(was_compressed, old_err_tag, old_err_val);
        }
        sscc_release_old_from_container(was_compressed, TAG_TASK, child_ptr);
    }
    // R7: `propagate_error` writes `error_val` directly without a compiled store barrier.
    if new_err_val != 0 && is_cycle_capable_elem_tag(new_err_tag) {
        if hazard_shadow_enabled() {
            hazard_shadow_note_runtime_witness(TAG_TASK, task_ptr);
        }
        talqor_sscc_record_witness(TAG_TASK, task_ptr);
    }
}

/// Called by compiled resume code right after a `suspend` to read the
/// awaited child task's result. Returns:
///   0 — child still pending (caller should also return TASK_PENDING)
///   1 — child ready, `*out_i64` populated with the i64-packed result
///   2 — child errored, self-task marked ERROR, caller must return TASK_ERROR
/// After a READY or ERROR outcome, the awaiting child is cleared and released.
#[no_mangle]
pub extern "C" fn talqor_task_await_result(task_ptr: i64, out_i64: i64) -> i64 {
    if task_ptr == 0 {
        return TASK_ERROR;
    }
    // R3: Do not hold `&mut TalqorTask` across `talqor_task_poll(child_ptr)` (may trigger GC).
    let child_ptr = unsafe { (*(task_ptr as *const TalqorTask)).awaiting };
    if child_ptr == 0 {
        return TASK_ERROR;
    }
    let child_status = talqor_task_poll(child_ptr);
    if child_status == TASK_PENDING {
        talqor_task_note_await_pending();
        TASK_PENDING
    } else if child_status == TASK_READY {
        let _defer = GcDeferGuard::enter();
        counter_inc(&READY_AWAIT_FAST_PATH_HITS);
        talqor_task_note_await_ready();
        // T1: Read `prev` and child result before taking `&mut TalqorTask` (safe if `prev == task_ptr`).
        let prev = unsafe { (*(task_ptr as *const TalqorTask)).awaiting };
        if prev != 0 {
            let (res_tag, val) = unsafe {
                let child = &*(prev as *const TalqorTask);
                (child.result_tag, child.result_val)
            };
            talqor_arc_retain(res_tag, val);
            if out_i64 != 0 {
                unsafe {
                    *(out_i64 as *mut i64) = val;
                }
            }
            let was_compressed = {
                let task = unsafe { &mut *(task_ptr as *mut TalqorTask) };
                let was_compressed = (task.gc_flags & GC_FLAG_IN_COMPRESSED_SCC) != 0;
                task.awaiting = 0;
                was_compressed
            };
            unsafe {
                sscc_release_old_from_container(was_compressed, TAG_TASK, prev);
            }
        }
        TASK_READY
    } else {
        let _defer = GcDeferGuard::enter();
        talqor_task_note_await_error();
        // T1: Read `prev` and child error before taking `&mut TalqorTask` (safe if `prev == task_ptr`).
        let prev = unsafe { (*(task_ptr as *const TalqorTask)).awaiting };
        if prev == 0 {
            unsafe {
                (*(task_ptr as *mut TalqorTask)).status = TASK_ERROR;
            }
            return TASK_ERROR;
        }
        let (new_err_tag, new_err_val) = unsafe {
            let child = &*(prev as *const TalqorTask);
            (child.error_tag, child.error_val)
        };
        talqor_arc_retain(new_err_tag, new_err_val);
        let (was_compressed, old_err_tag, old_err_val) = {
            let task = unsafe { &mut *(task_ptr as *mut TalqorTask) };
            let was_compressed = (task.gc_flags & GC_FLAG_IN_COMPRESSED_SCC) != 0;
            let old_err_tag = task.error_tag;
            let old_err_val = task.error_val;
            task.error_tag = new_err_tag;
            task.error_val = new_err_val;
            task.status = TASK_ERROR;
            task.awaiting = 0;
            (was_compressed, old_err_tag, old_err_val)
        };
        unsafe {
            if old_err_val != 0 && is_arc_tag(old_err_tag) {
                sscc_release_old_from_container(was_compressed, old_err_tag, old_err_val);
            }
            sscc_release_old_from_container(was_compressed, TAG_TASK, prev);
        }
        if new_err_val != 0 && is_cycle_capable_elem_tag(new_err_tag) {
            if hazard_shadow_enabled() {
                hazard_shadow_note_runtime_witness(TAG_TASK, task_ptr);
            }
            talqor_sscc_record_witness(TAG_TASK, task_ptr);
        }
        TASK_ERROR
    }
}

/// Compiled resume code calls this just before returning `TASK_READY`
/// to publish the final result into the task's result slot.
#[no_mangle]
pub extern "C" fn talqor_task_set_result_i64(task_ptr: i64, tag: i64, value: i64) {
    if task_ptr == 0 {
        return;
    }
    let flush_on_exit = runtime_cycle_collector_mode() != CYCLE_COLLECTOR_SSCC
        || value == 0
        || !is_cycle_capable_elem_tag(tag);
    let _defer = GcStoreDeferGuard::enter(flush_on_exit);
    // T2: Retain before taking `&mut TalqorTask` (avoids aliasing when `value == task_ptr`).
    talqor_arc_retain(tag, value);
    let (was_compressed, old_tag, old_val) = {
        let task = unsafe { &mut *(task_ptr as *mut TalqorTask) };
        let was_compressed = (task.gc_flags & GC_FLAG_IN_COMPRESSED_SCC) != 0;
        let old_tag = task.result_tag;
        let old_val = task.result_val;
        task.result_tag = tag;
        task.result_val = value;
        task.status = TASK_READY;
        (was_compressed, old_tag, old_val)
    };
    if old_val != 0 && is_arc_tag(old_tag) {
        unsafe {
            sscc_release_old_from_container(was_compressed, old_tag, old_val);
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_task_set_result_f64(task_ptr: i64, value: f64) {
    if task_ptr == 0 {
        return;
    }
    let _defer = GcStoreDeferGuard::enter(true);
    let (was_compressed, old_tag, old_val) = {
        let task = unsafe { &mut *(task_ptr as *mut TalqorTask) };
        let was_compressed = (task.gc_flags & GC_FLAG_IN_COMPRESSED_SCC) != 0;
        let old_tag = task.result_tag;
        let old_val = task.result_val;
        task.result_tag = TAG_FLOAT;
        task.result_val = value.to_bits() as i64;
        task.status = TASK_READY;
        (was_compressed, old_tag, old_val)
    };
    if old_val != 0 && is_arc_tag(old_tag) {
        unsafe {
            sscc_release_old_from_container(was_compressed, old_tag, old_val);
        }
    }
}

/// Read back a task's i64-packed result. For f64 results the caller
/// must `f64::from_bits` the returned value.
#[no_mangle]
pub extern "C" fn talqor_task_get_result_i64(task_ptr: i64) -> i64 {
    if task_ptr == 0 {
        return 0;
    }
    let task = unsafe { &*(task_ptr as *const TalqorTask) };
    talqor_arc_retain(task.result_tag, task.result_val);
    task.result_val
}

#[no_mangle]
pub extern "C" fn talqor_task_get_result_f64(task_ptr: i64) -> f64 {
    if task_ptr == 0 {
        return 0.0;
    }
    let bits = unsafe { (*(task_ptr as *const TalqorTask)).result_val };
    f64::from_bits(bits as u64)
}

#[no_mangle]
pub extern "C" fn talqor_task_get_status(task_ptr: i64) -> i64 {
    if task_ptr == 0 {
        return TASK_ERROR;
    }
    unsafe { (*(task_ptr as *const TalqorTask)).status }
}

/// Cancel a task and synchronously tear down resources owned by its suspended
/// frame. Cancellation is idempotent. The task object itself remains alive
/// until its final `TAG_TASK` reference is released, so callers may safely
/// inspect the terminal status after requesting cancellation.
#[no_mangle]
pub extern "C" fn talqor_task_cancel(task_ptr: i64) -> i64 {
    if task_ptr == 0 {
        return TASK_ERROR;
    }
    let _defer = GcDeferGuard::enter();
    // R3: Mark `TASK_ERROR` and detach all owned slots before dropping `&mut TalqorTask`
    // so recursive cancellation on task cycles terminates immediately and never aliases.
    let (was_compressed, child, local_tags, local_vals, res_tag, res_val, err_tag, err_val) = {
        let task = unsafe { &mut *(task_ptr as *mut TalqorTask) };
        if task.status != TASK_PENDING {
            return task.status;
        }
        counter_inc(&TASK_CANCELLATIONS);
        task.status = TASK_ERROR;
        let was_compressed = (task.gc_flags & GC_FLAG_IN_COMPRESSED_SCC) != 0;
        let child = task.awaiting;
        task.awaiting = 0;
        let local_tags = std::mem::take(&mut task.local_ptr_tags);
        let local_vals = std::mem::take(&mut task.local_ptr_values);
        let res_tag = task.result_tag;
        let res_val = task.result_val;
        task.result_tag = TAG_NONE;
        task.result_val = 0;
        let err_tag = task.error_tag;
        let err_val = task.error_val;
        task.error_tag = TAG_NONE;
        task.error_val = 0;
        (
            was_compressed,
            child,
            local_tags,
            local_vals,
            res_tag,
            res_val,
            err_tag,
            err_val,
        )
    };
    if child != 0 {
        if child != task_ptr {
            talqor_task_cancel(child);
        }
        unsafe {
            sscc_release_old_from_container(was_compressed, TAG_TASK, child);
        }
    }
    for (&tag, &value) in local_tags.iter().zip(&local_vals) {
        if value != 0 && is_arc_tag(tag) {
            unsafe {
                sscc_release_old_from_container(was_compressed, tag, value);
            }
        }
    }
    if res_val != 0 && is_arc_tag(res_tag) {
        unsafe {
            sscc_release_old_from_container(was_compressed, res_tag, res_val);
        }
    }
    if err_val != 0 && is_arc_tag(err_tag) {
        unsafe {
            sscc_release_old_from_container(was_compressed, err_tag, err_val);
        }
    }
    TASK_ERROR
}

/// Poll a task once. Drives any awaited child, checks timer deadlines,
/// and invokes the resume function for user tasks.
#[no_mangle]
pub extern "C" fn talqor_task_poll(task_ptr: i64) -> i64 {
    counter_inc(&TASK_POLLS);
    if task_ptr == 0 {
        return TASK_ERROR;
    }
    // Raw pointer — we re-borrow as needed to keep the borrow checker happy
    // across the potential resume_fn call-through.
    let kind = unsafe { (*(task_ptr as *const TalqorTask)).kind };
    let status = unsafe { (*(task_ptr as *const TalqorTask)).status };
    if status == TASK_READY || status == TASK_ERROR {
        return status;
    }
    if kind == TASK_KIND_READY {
        TASK_READY
    } else if kind == TASK_KIND_TIMER {
        let deadline = unsafe { (*(task_ptr as *const TalqorTask)).timer_deadline_ms };
        if now_ms() >= deadline {
            unsafe {
                let t = &mut *(task_ptr as *mut TalqorTask);
                t.status = TASK_READY;
                t.result_tag = TAG_NONE;
                t.result_val = 0;
            }
            TASK_READY
        } else {
            TASK_PENDING
        }
    } else if kind == TASK_KIND_IO_READ_LINE {
        use std::sync::{Arc, Mutex};

        let shared_ptr = unsafe { (*(task_ptr as *const TalqorTask)).io_state };
        if shared_ptr == 0 {
            return TASK_ERROR;
        }
        let shared = unsafe { &*(shared_ptr as *const Arc<Mutex<TalqorIoReadLineState>>) };
        let mut state = shared.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(err) = state.error.take() {
            let err_ptr = string_ptr(err);
            unsafe {
                let task = &mut *(task_ptr as *mut TalqorTask);
                task.status = TASK_ERROR;
                task.error_tag = TAG_STRING;
                task.error_val = err_ptr;
            }
            TASK_ERROR
        } else if let Some(line) = state.line.take() {
            let line_ptr = string_ptr(line);
            unsafe {
                let task = &mut *(task_ptr as *mut TalqorTask);
                task.status = TASK_READY;
                task.result_tag = TAG_STRING;
                task.result_val = line_ptr;
            }
            TASK_READY
        } else {
            TASK_PENDING
        }
    } else {
        let fn_ptr = unsafe { (*(task_ptr as *const TalqorTask)).resume_fn };
        if fn_ptr == 0 {
            return TASK_ERROR;
        }
        let f: extern "C" fn(i64) -> i64 = unsafe { std::mem::transmute(fn_ptr as usize) };
        let rc = f(task_ptr);
        if rc == TASK_READY || rc == TASK_ERROR {
            unsafe {
                (*(task_ptr as *mut TalqorTask)).status = rc;
            }
        }
        rc
    }
}

/// Walk the wait chain starting at `root` and return the earliest
/// future timer deadline in ms, or 0 if none is pending.
fn earliest_deadline(root: i64) -> i64 {
    let mut cur = root;
    let mut best: i64 = 0;
    while cur != 0 {
        let t = unsafe { &*(cur as *const TalqorTask) };
        if t.kind == TASK_KIND_TIMER && t.status == TASK_PENDING && t.timer_deadline_ms != 0 {
            if best == 0 || t.timer_deadline_ms < best {
                best = t.timer_deadline_ms;
            }
        }
        cur = t.awaiting;
    }
    best
}

/// Blocking driver: repeatedly polls `root_task` until it reaches
/// READY or ERROR. Parks the host thread on the earliest timer deadline
/// when the top poll returns PENDING. Returns the final status code.
#[no_mangle]
pub extern "C" fn talqor_task_run(root_task: i64) -> i64 {
    if root_task == 0 {
        return TASK_ERROR;
    }
    loop {
        let rc = talqor_task_poll(root_task);
        if rc != TASK_PENDING {
            return rc;
        }
        let deadline = earliest_deadline(root_task);
        let now = now_ms();
        if deadline > now {
            let sleep_ms = (deadline - now).min(1000);
            std::thread::sleep(std::time::Duration::from_millis(sleep_ms as u64));
        } else if deadline == 0 {
            // No timer in the wait chain and still pending → nothing to wait
            // on. v1 has no external wakers, so treat this as progress-less
            // and yield the CPU briefly to avoid a hot spin.
            std::thread::yield_now();
        }
    }
}

// ---------------------------------------------------------------------------
// Python embedding bridge (ADR 0004)
// ---------------------------------------------------------------------------

#[cfg(feature = "python")]
use pyo3::IntoPyObjectExt;

/// Heap wrapper for a Python object managed by Talqor's ARC.
/// `inner` is a GIL-independent owned reference (`Py<PyAny>`).
/// Dropping the wrapper decrements the CPython reference count.
#[cfg(feature = "python")]
pub struct TalqorPyObject {
    pub ref_count: i64,
    pub inner: pyo3::Py<pyo3::PyAny>,
}

/// Helper: read a Talqor heap string (`TalqorString` ptr) as a Rust `&str`.
#[cfg(feature = "python")]
unsafe fn read_talqor_str<'a>(ptr: i64) -> &'a str {
    if ptr == 0 {
        ""
    } else {
        string_ref(ptr).as_str()
    }
}

/// Helper: allocate a TalqorPyObject on the heap with ref_count = 1.
#[cfg(feature = "python")]
fn wrap_py_object(obj: pyo3::Py<pyo3::PyAny>) -> i64 {
    let wrapper = Box::new(TalqorPyObject {
        ref_count: 1,
        inner: obj,
    });
    Box::into_raw(wrapper) as i64
}

/// Helper: raise a Talqor exception from a Python error.
#[cfg(feature = "python")]
fn raise_from_py_err(e: pyo3::PyErr) {
    raise_runtime_error(format!("Python error: {}", e));
}

// -- Import / Call / Attribute access --

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_import(name_ptr: i64) -> i64 {
    use pyo3::prelude::*;
    Python::with_gil(|py| {
        let name = unsafe { read_talqor_str(name_ptr) };
        match py.import(name) {
            Ok(module) => wrap_py_object(module.into_any().unbind()),
            Err(e) => {
                raise_from_py_err(e);
                0
            }
        }
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_call(obj_ptr: i64, method_ptr: i64, args_list: i64) -> i64 {
    use pyo3::prelude::*;
    if obj_ptr == 0 {
        raise_runtime_error("Python error: null PyObject pointer");
        return 0;
    }
    Python::with_gil(|py| {
        let wrapper = unsafe { &*(obj_ptr as *const TalqorPyObject) };
        let method = unsafe { read_talqor_str(method_ptr) };
        let py_args = list_to_py_tuple(py, args_list);
        match wrapper.inner.call_method1(py, method, py_args) {
            Ok(result) => wrap_py_object(result),
            Err(e) => {
                raise_from_py_err(e);
                0
            }
        }
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_call_func(func_ptr: i64, args_list: i64) -> i64 {
    use pyo3::prelude::*;
    if func_ptr == 0 {
        raise_runtime_error("Python error: null PyObject pointer");
        return 0;
    }
    Python::with_gil(|py| {
        let wrapper = unsafe { &*(func_ptr as *const TalqorPyObject) };
        let py_args = list_to_py_tuple(py, args_list);
        match wrapper.inner.call1(py, py_args) {
            Ok(result) => wrap_py_object(result),
            Err(e) => {
                raise_from_py_err(e);
                0
            }
        }
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_getattr(obj_ptr: i64, name_ptr: i64) -> i64 {
    use pyo3::prelude::*;
    if obj_ptr == 0 {
        raise_runtime_error("Python error: null PyObject pointer");
        return 0;
    }
    Python::with_gil(|py| {
        let wrapper = unsafe { &*(obj_ptr as *const TalqorPyObject) };
        let name = unsafe { read_talqor_str(name_ptr) };
        match wrapper.inner.getattr(py, name) {
            Ok(attr) => wrap_py_object(attr),
            Err(e) => {
                raise_from_py_err(e);
                0
            }
        }
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_setattr(obj_ptr: i64, name_ptr: i64, val_ptr: i64) -> i64 {
    use pyo3::prelude::*;
    if obj_ptr == 0 || val_ptr == 0 {
        raise_runtime_error("Python error: null PyObject pointer");
        return 0;
    }
    Python::with_gil(|py| {
        let wrapper = unsafe { &*(obj_ptr as *const TalqorPyObject) };
        let name = unsafe { read_talqor_str(name_ptr) };
        let val_wrapper = unsafe { &*(val_ptr as *const TalqorPyObject) };
        match wrapper.inner.setattr(py, name, &val_wrapper.inner) {
            Ok(_) => 0,
            Err(e) => {
                raise_from_py_err(e);
                0
            }
        }
    })
}

// -- Python → Talqor type conversion --

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_to_int(obj_ptr: i64) -> i64 {
    use pyo3::prelude::*;
    if obj_ptr == 0 {
        raise_runtime_error("Python error: null PyObject pointer");
        return 0;
    }
    Python::with_gil(|py| {
        let wrapper = unsafe { &*(obj_ptr as *const TalqorPyObject) };
        match wrapper.inner.extract::<i64>(py) {
            Ok(v) => v,
            Err(e) => {
                raise_from_py_err(e);
                0
            }
        }
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_to_float(obj_ptr: i64) -> f64 {
    use pyo3::prelude::*;
    if obj_ptr == 0 {
        raise_runtime_error("Python error: null PyObject pointer");
        return 0.0;
    }
    Python::with_gil(|py| {
        let wrapper = unsafe { &*(obj_ptr as *const TalqorPyObject) };
        match wrapper.inner.extract::<f64>(py) {
            Ok(v) => v,
            Err(e) => {
                raise_from_py_err(e);
                0.0
            }
        }
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_to_str(obj_ptr: i64) -> i64 {
    use pyo3::prelude::*;
    if obj_ptr == 0 {
        raise_runtime_error("Python error: null PyObject pointer");
        return string_ptr("");
    }
    Python::with_gil(|py| {
        let wrapper = unsafe { &*(obj_ptr as *const TalqorPyObject) };
        match wrapper.inner.bind(py).str() {
            Ok(s) => {
                let rs = s.to_str().unwrap_or("<py str error>").to_string();
                string_ptr(rs)
            }
            Err(e) => {
                raise_from_py_err(e);
                string_ptr("")
            }
        }
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_to_bool(obj_ptr: i64) -> i64 {
    use pyo3::prelude::*;
    if obj_ptr == 0 {
        raise_runtime_error("Python error: null PyObject pointer");
        return 0;
    }
    Python::with_gil(|py| {
        let wrapper = unsafe { &*(obj_ptr as *const TalqorPyObject) };
        match wrapper.inner.extract::<bool>(py) {
            Ok(v) => {
                if v {
                    1
                } else {
                    0
                }
            }
            Err(e) => {
                raise_from_py_err(e);
                0
            }
        }
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_to_list(obj_ptr: i64) -> i64 {
    use pyo3::prelude::*;
    use pyo3::types::PyList;
    if obj_ptr == 0 {
        raise_runtime_error("Python error: null PyObject pointer");
        return 0;
    }
    Python::with_gil(|py| {
        let wrapper = unsafe { &*(obj_ptr as *const TalqorPyObject) };
        let bound = wrapper.inner.bind(py);
        let Ok(py_list) = bound.downcast::<PyList>() else {
            raise_from_py_err(pyo3::exceptions::PyTypeError::new_err("expected a list").into());
            return 0;
        };
        let tq_list = talqor_list_new();
        for item in py_list.iter() {
            // Wrap each item as a PyObject and add it to the Talqor list.
            let py_obj: pyo3::Py<pyo3::PyAny> = item.unbind();
            let wrapped = wrap_py_object(py_obj);
            talqor_list_push(tq_list, TAG_PYOBJECT, wrapped);
            talqor_arc_release(TAG_PYOBJECT, wrapped);
        }
        tq_list
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_to_dict(obj_ptr: i64) -> i64 {
    use pyo3::prelude::*;
    use pyo3::types::PyDict;
    if obj_ptr == 0 {
        raise_runtime_error("Python error: null PyObject pointer");
        return 0;
    }
    Python::with_gil(|py| {
        let wrapper = unsafe { &*(obj_ptr as *const TalqorPyObject) };
        let bound = wrapper.inner.bind(py);
        let Ok(py_dict) = bound.downcast::<PyDict>() else {
            raise_from_py_err(pyo3::exceptions::PyTypeError::new_err("expected a dict").into());
            return 0;
        };
        let tq_dict = talqor_dict_new();
        for (key, val) in py_dict.iter() {
            // Convert key to string (v1 dicts have string keys).
            let key_str = key.str().map(|s| s.to_string()).unwrap_or_default();
            let key_ptr = string_ptr(key_str);
            let val_py: pyo3::Py<pyo3::PyAny> = val.unbind();
            let val_wrapped = wrap_py_object(val_py);
            talqor_dict_set(tq_dict, key_ptr, TAG_PYOBJECT, val_wrapped);
            talqor_arc_release(TAG_STRING, key_ptr);
            talqor_arc_release(TAG_PYOBJECT, val_wrapped);
        }
        tq_dict
    })
}

// -- Talqor → Python type conversion --

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_from_int(val: i64) -> i64 {
    use pyo3::prelude::*;
    Python::with_gil(|py| match val.into_py_any(py) {
        Ok(obj) => wrap_py_object(obj),
        Err(e) => {
            raise_from_py_err(e);
            0
        }
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_from_float(val: f64) -> i64 {
    use pyo3::prelude::*;
    Python::with_gil(|py| match val.into_py_any(py) {
        Ok(obj) => wrap_py_object(obj),
        Err(e) => {
            raise_from_py_err(e);
            0
        }
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_from_str(str_ptr: i64) -> i64 {
    use pyo3::prelude::*;
    Python::with_gil(|py| {
        let s = unsafe { read_talqor_str(str_ptr) };
        match s.into_py_any(py) {
            Ok(obj) => wrap_py_object(obj),
            Err(e) => {
                raise_from_py_err(e);
                0
            }
        }
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_from_bool(val: i64) -> i64 {
    use pyo3::prelude::*;
    Python::with_gil(|py| {
        let b = val != 0;
        match b.into_py_any(py) {
            Ok(obj) => wrap_py_object(obj),
            Err(e) => {
                raise_from_py_err(e);
                0
            }
        }
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_from_list(list_ptr: i64) -> i64 {
    use pyo3::prelude::*;
    use pyo3::types::PyList;
    if list_ptr == 0 {
        raise_runtime_error("Python error: null list pointer");
        return 0;
    }
    Python::with_gil(|py| {
        let tq_list = unsafe { &*(list_ptr as *const TalqorList) };
        let slice = talqor_list_data_slice(tq_list);
        let items: Vec<pyo3::Py<pyo3::PyAny>> = slice
            .iter()
            .enumerate()
            .map(|(idx, &val)| {
                let tag = talqor_list_tag_at(tq_list, idx, val);
                tagged_to_py(py, tag, val)
            })
            .collect();
        match PyList::new(py, items) {
            Ok(py_list) => wrap_py_object(py_list.into_any().unbind()),
            Err(e) => {
                raise_from_py_err(e);
                0
            }
        }
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_from_dict(dict_ptr: i64) -> i64 {
    use pyo3::prelude::*;
    use pyo3::types::PyDict;
    if dict_ptr == 0 {
        raise_runtime_error("Python error: null dict pointer");
        return 0;
    }
    Python::with_gil(|py| {
        let tq_dict = unsafe { &*(dict_ptr as *const TalqorDict) };
        let py_dict = PyDict::new(py);
        let len = tq_dict
            .keys
            .len()
            .min(tq_dict.value_tags.len())
            .min(tq_dict.value_data.len());
        for i in 0..len {
            let key = &tq_dict.keys[i];
            let tag = tq_dict.value_tags[i];
            let val = tq_dict.value_data[i];
            let py_val = tagged_to_py(py, tag, val);
            if let Err(e) = py_dict.set_item(key.as_str(), py_val) {
                raise_from_py_err(e);
                return 0;
            }
        }
        wrap_py_object(py_dict.into_any().unbind())
    })
}

// -- Helpers --

/// Convert a tagged Talqor value to a Python object.
#[cfg(feature = "python")]
fn tagged_to_py(py: pyo3::Python<'_>, tag: i64, val: i64) -> pyo3::Py<pyo3::PyAny> {
    let result = match tag {
        TAG_INT => val.into_py_any(py),
        TAG_FLOAT => {
            let f = f64::from_bits(val as u64);
            f.into_py_any(py)
        }
        TAG_BOOL => {
            let b = val != 0;
            b.into_py_any(py)
        }
        TAG_STRING => {
            let s = unsafe { read_talqor_str(val) };
            s.into_py_any(py)
        }
        TAG_PYOBJECT => {
            return if val == 0 {
                py.None()
            } else {
                let wrapper = unsafe { &*(val as *const TalqorPyObject) };
                wrapper.inner.clone_ref(py)
            };
        }
        TAG_NONE => return py.None(),
        _ => return py.None(),
    };
    match result {
        Ok(obj) => obj,
        Err(e) => {
            raise_from_py_err(e);
            py.None()
        }
    }
}

/// Convert a TalqorList into a Python tuple (for function call arguments).
#[cfg(feature = "python")]
fn list_to_py_tuple<'py>(
    py: pyo3::Python<'py>,
    list_ptr: i64,
) -> pyo3::Bound<'py, pyo3::types::PyTuple> {
    use pyo3::types::PyTuple;
    if list_ptr == 0 {
        return PyTuple::empty(py);
    }
    let tq_list = unsafe { &*(list_ptr as *const TalqorList) };
    let slice = talqor_list_data_slice(tq_list);
    let items: Vec<pyo3::Py<pyo3::PyAny>> = slice
        .iter()
        .enumerate()
        .map(|(idx, &val)| {
            let tag = talqor_list_tag_at(tq_list, idx, val);
            tagged_to_py(py, tag, val)
        })
        .collect();
    match PyTuple::new(py, items) {
        Ok(tuple) => tuple,
        Err(e) => {
            raise_from_py_err(e);
            PyTuple::empty(py)
        }
    }
}

// ---------------------------------------------------------------------------
// Unit tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    /// A no-op resume function for testing: immediately returns TASK_READY.
    extern "C" fn dummy_resume(task_ptr: i64) -> i64 {
        talqor_task_set_result_i64(task_ptr, TAG_INT, 99);
        TASK_READY
    }

    #[test]
    fn container_headers_have_backend_stable_offsets() {
        assert_eq!(std::mem::offset_of!(TalqorString, value), 0);
        assert_eq!(
            std::mem::offset_of!(TalqorList, ref_count),
            TALQOR_LIST_REF_COUNT_OFFSET
        );
        assert_eq!(TALQOR_LIST_REF_COUNT_OFFSET, 0);
        assert_eq!(
            std::mem::offset_of!(TalqorList, len),
            TALQOR_LIST_LEN_OFFSET
        );
        assert_eq!(TALQOR_LIST_LEN_OFFSET, 8);
        assert_eq!(
            std::mem::offset_of!(TalqorList, data_ptr),
            TALQOR_LIST_DATA_PTR_OFFSET
        );
        assert_eq!(TALQOR_LIST_DATA_PTR_OFFSET, 16);
        assert_eq!(
            std::mem::offset_of!(TalqorList, cap),
            TALQOR_LIST_CAP_OFFSET
        );
        assert_eq!(TALQOR_LIST_CAP_OFFSET, 24);
        assert_eq!(
            std::mem::offset_of!(TalqorList, elem_tag),
            TALQOR_LIST_ELEM_TAG_OFFSET
        );
        assert_eq!(TALQOR_LIST_ELEM_TAG_OFFSET, 32);
        assert_eq!(
            std::mem::offset_of!(TalqorList, flags),
            TALQOR_LIST_FLAGS_OFFSET
        );
        assert_eq!(TALQOR_LIST_FLAGS_OFFSET, 40);
        assert_eq!(size_of::<TalqorList>(), 56);
        assert_eq!(LIST_FLAG_GC_BUFFERED, 2);
        assert_eq!(LIST_FLAG_ACYCLIC, 64);
        assert_eq!(LIST_FLAG_FAST_DEC_MASK, 66);
        assert_eq!(std::mem::offset_of!(TalqorVector, len), 8);
        assert_eq!(std::mem::offset_of!(TalqorVector, data_ptr), 16);
    }

    #[test]
    fn test_io_read_line_task_pending_to_ready() {
        use std::sync::{Arc, Mutex};

        let shared = Arc::new(Mutex::new(TalqorIoReadLineState {
            line: None,
            error: None,
        }));
        let ptr = Box::into_raw(Box::new(talqor_task_object(
            TASK_KIND_IO_READ_LINE,
            TASK_PENDING,
            TAG_NONE,
            0,
            0,
            0,
            0,
            0,
            Box::into_raw(Box::new(Arc::clone(&shared))) as i64,
        ))) as i64;

        assert_eq!(talqor_task_poll(ptr), TASK_PENDING);

        {
            let mut state = shared.lock().unwrap_or_else(|e| e.into_inner());
            state.line = Some("phase4".to_string());
        }

        assert_eq!(talqor_task_poll(ptr), TASK_READY);
        assert_eq!(
            unsafe { &*(talqor_task_get_result_i64(ptr) as *const String) },
            "phase4"
        );

        talqor_arc_release(TAG_TASK, ptr);
    }

    #[test]
    fn test_task_new_and_poll() {
        let ptr = talqor_task_new(dummy_resume as *const () as i64, 2, 1);
        assert_ne!(ptr, 0);
        let task = unsafe { &*(ptr as *const TalqorTask) };
        assert_eq!(task.ref_count, 1);
        assert_eq!(task.state, 0);
        assert_eq!(task.status, TASK_PENDING);
        assert_eq!(task.i64_slot_count(), 2);
        assert_eq!(task.f64_slot_count(), 1);
        assert!(task.locals_i64.is_empty());
        assert!(task.locals_f64.is_empty());

        // Poll drives the dummy resume → READY with result 99.
        let status = talqor_task_poll(ptr);
        assert_eq!(status, TASK_READY);
        assert_eq!(talqor_task_get_result_i64(ptr), 99);

        // Cleanup.
        talqor_arc_release(TAG_TASK, ptr);
    }

    #[test]
    fn test_zero_timer_is_ready_without_poll_delay() {
        let ptr = talqor_timer_new(0);
        assert_ne!(ptr, 0);
        let task = unsafe { &*(ptr as *const TalqorTask) };
        assert_eq!(task.kind, TASK_KIND_READY);
        assert_eq!(task.status, TASK_READY);
        assert_eq!(talqor_task_poll(ptr), TASK_READY);
        talqor_arc_release(TAG_TASK, ptr);
    }

    #[test]
    fn test_task_set_get_locals() {
        let ptr = talqor_task_new(dummy_resume as *const () as i64, 4, 2);

        talqor_task_set_local_i64(ptr, 0, 42);
        talqor_task_set_local_i64(ptr, 3, -7);
        assert_eq!(talqor_task_get_local_i64(ptr, 0), 42);
        assert_eq!(talqor_task_get_local_i64(ptr, 3), -7);
        // Unset slots remain zero.
        assert_eq!(talqor_task_get_local_i64(ptr, 1), 0);

        talqor_task_set_local_f64(ptr, 0, 3.14);
        talqor_task_set_local_f64(ptr, 1, -2.718);
        assert!((talqor_task_get_local_f64(ptr, 0) - 3.14).abs() < 1e-10);
        assert!((talqor_task_get_local_f64(ptr, 1) - (-2.718)).abs() < 1e-10);

        talqor_arc_release(TAG_TASK, ptr);

        let overflow_ptr = talqor_task_new(dummy_resume as *const () as i64, 6, 3);
        talqor_task_set_local_i64(overflow_ptr, 5, 1234);
        talqor_task_set_local_f64(overflow_ptr, 2, 6.25);
        assert_eq!(talqor_task_get_local_i64(overflow_ptr, 5), 1234);
        assert!((talqor_task_get_local_f64(overflow_ptr, 2) - 6.25).abs() < 1e-10);
        assert_eq!(talqor_task_get_local_i64(overflow_ptr, 6), 0);
        assert_eq!(talqor_task_get_local_f64(overflow_ptr, 3), 0.0);

        let overflow_task = unsafe { &*(overflow_ptr as *const TalqorTask) };
        assert_eq!(overflow_task.i64_slot_count(), 6);
        assert_eq!(overflow_task.f64_slot_count(), 3);
        assert_eq!(overflow_task.locals_i64.len(), 2);
        assert_eq!(overflow_task.locals_f64.len(), 1);
        talqor_arc_release(TAG_TASK, overflow_ptr);
    }

    #[test]
    fn test_task_set_awaiting_releases_prev() {
        let parent = talqor_task_new(dummy_resume as *const () as i64, 0, 0);
        let child1 = talqor_task_new(dummy_resume as *const () as i64, 0, 0);
        let child2 = talqor_task_new(dummy_resume as *const () as i64, 0, 0);

        // Bump child1 so it survives the first set_awaiting swap.
        talqor_arc_retain(TAG_TASK, child1);
        assert_eq!(unsafe { (*(child1 as *const TalqorTask)).ref_count }, 2);

        talqor_task_set_awaiting(parent, child1);
        assert_eq!(unsafe { (*(parent as *const TalqorTask)).awaiting }, child1);

        // Replace with child2 — should release child1 once (rc 2→1).
        talqor_task_set_awaiting(parent, child2);
        assert_eq!(unsafe { (*(parent as *const TalqorTask)).awaiting }, child2);
        assert_eq!(unsafe { (*(child1 as *const TalqorTask)).ref_count }, 1);

        // Cleanup: release child1 manually, parent release chain frees child2.
        talqor_arc_release(TAG_TASK, child1);
        talqor_arc_release(TAG_TASK, parent);
    }

    #[test]
    fn test_vec_with_capacity_and_bulk_kernels_preserve_semantics() {
        let vec = talqor_vec_with_capacity(4);
        talqor_vec_push(vec, 1.0);
        talqor_vec_push(vec, 2.0);
        talqor_vec_push(vec, 3.0);
        talqor_vec_push(vec, 4.0);

        assert_eq!(talqor_vec_len(vec), 4);
        {
            let raw = unsafe { &*(vec as *const TalqorVector) };
            assert_eq!(raw.len, 4);
            assert_eq!(raw.data_ptr, raw.elements.as_ptr());
        }
        assert!((talqor_vec_sum(vec) - 10.0).abs() < 1e-10);
        assert!((talqor_vec_mean(vec) - 2.5).abs() < 1e-10);
        assert!((talqor_vec_std(vec) - 1.118033988749895).abs() < 1e-10);

        let scaled = talqor_vec_scale(vec, 2.0);
        assert_eq!(talqor_vec_len(scaled), 4);
        assert!((talqor_vec_get(scaled, 0) - 2.0).abs() < 1e-10);
        assert!((talqor_vec_get(scaled, 3) - 8.0).abs() < 1e-10);

        let added = talqor_vec_add(vec, scaled);
        assert_eq!(talqor_vec_len(added), 4);
        assert!((talqor_vec_get(added, 2) - 9.0).abs() < 1e-10);
        assert!((talqor_vec_dot(vec, scaled) - 60.0).abs() < 1e-10);

        talqor_arc_release(TAG_VECTOR, added);
        talqor_arc_release(TAG_VECTOR, scaled);
        talqor_arc_release(TAG_VECTOR, vec);
    }

    #[test]
    fn unchecked_vector_intrinsic_loads_without_counting_a_bounds_check() {
        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);
        let vec = talqor_vec_with_capacity(2);
        talqor_vec_push(vec, 4.0);
        talqor_vec_push(vec, 9.0);

        assert_eq!(talqor_intrinsic_vector_load_unchecked(vec, 1), 9.0);
        runtime_counters_set_enabled(false);
        let counters = runtime_counters_snapshot();
        assert_eq!(counters.bounds_checks, 0);
        assert_eq!(counters.fused_element_loads, 1);
        assert_eq!(counters.typed_container_hits, 1);
        talqor_arc_release(TAG_VECTOR, vec);
    }

    #[test]
    fn test_list_with_capacity_preserves_push_semantics() {
        let list = talqor_list_with_capacity(4);
        {
            let raw = unsafe { &*(list as *const TalqorList) };
            assert!(raw.cap >= 4);
            assert!(raw.has_tags());
        }

        talqor_list_push(list, TAG_INT, 7);
        talqor_list_push_f64(list, 2.5);
        assert_eq!(talqor_list_len(list), 2);
        {
            let raw = unsafe { &*(list as *const TalqorList) };
            assert_eq!(raw.len, 2);
        }
        assert_eq!(talqor_list_get_tag(list, 0), TAG_INT);
        assert_eq!(talqor_list_get_data(list, 0), 7);
        assert_eq!(talqor_list_get_tag(list, 1), TAG_FLOAT);
        assert!((talqor_list_get_data_f64(list, 1) - 2.5).abs() < 1e-10);

        talqor_arc_release(TAG_LIST, list);
    }

    #[test]
    fn runtime_counters_are_disabled_by_default() {
        let _guard = runtime_counter_test_lock();
        runtime_counters_set_enabled(false);
        runtime_counters_reset();

        let list = talqor_list_new();
        talqor_list_push(list, TAG_INT, 1);
        talqor_arc_release(TAG_LIST, list);

        assert_eq!(runtime_counters_snapshot(), RuntimeCounters::default());
    }

    #[test]
    fn runtime_counters_increment_on_representative_paths() {
        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        let list = talqor_list_new();
        talqor_list_push(list, TAG_INT, 1);
        assert_eq!(talqor_list_get_data(list, 0), 1);
        assert_eq!(talqor_intrinsic_list_len_known(list), 1);

        let hello = talqor_str_lit(b"hello".as_ptr(), 5);
        let world = talqor_str_lit(b"world".as_ptr(), 5);
        let joined = talqor_str_concat(hello, world);
        assert_eq!(talqor_str_len(joined), 10);

        let task = talqor_timer_new(0);
        assert_eq!(talqor_task_poll(task), TASK_READY);

        talqor_arc_retain(TAG_LIST, list);
        talqor_arc_release(TAG_LIST, list);
        talqor_arc_release(TAG_LIST, list);
        talqor_arc_release(TAG_TASK, task);

        runtime_counters_set_enabled(false);
        let counters = runtime_counters_snapshot();
        assert!(counters.allocation_count >= 4, "{counters:?}");
        assert!(counters.allocation_bytes > 0, "{counters:?}");
        assert!(counters.bounds_checks >= 1, "{counters:?}");
        assert!(counters.arc_retain_calls >= 1, "{counters:?}");
        assert!(counters.arc_release_calls >= 3, "{counters:?}");
        assert!(counters.string_allocations >= 3, "{counters:?}");
        assert!(counters.string_bytes_copied >= 20, "{counters:?}");
        assert!(counters.task_allocations >= 1, "{counters:?}");
        assert!(counters.task_polls >= 1, "{counters:?}");
        assert!(counters.runtime_intrinsic_calls >= 1, "{counters:?}");
    }

    #[test]
    fn typed_i64_buffer_runtime_fallback_has_one_data_plane() {
        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);
        let buffer = talqor_intrinsic_buffer_i64_new(4);
        talqor_intrinsic_buffer_i64_push_unchecked(buffer, 11);
        talqor_intrinsic_buffer_i64_push_unchecked(buffer, 17);
        assert_eq!(talqor_intrinsic_buffer_i64_load_unchecked(buffer, 0), 11);
        assert_eq!(talqor_intrinsic_buffer_i64_load_unchecked(buffer, 1), 17);
        let raw = unsafe { &*(buffer as *const TalqorList) };
        assert_eq!(raw.len, 2);
        assert!(!raw.has_tags());
        runtime_counters_set_enabled(false);
        let counters = runtime_counters_snapshot();
        assert_eq!(counters.allocation_count, 1, "{counters:?}");
        assert_eq!(counters.typed_container_hits, 1, "{counters:?}");
        assert_eq!(counters.list_capacity_grows, 0, "{counters:?}");
        assert_eq!(counters.bounds_checks, 0, "{counters:?}");
        talqor_arc_release(TAG_LIST, buffer);
    }

    #[test]
    fn typed_f64_and_bool_buffers_preserve_edge_bits_and_canonicalize_bool() {
        let f64_buffer = talqor_intrinsic_buffer_f64_new(4);
        for value in [f64::NAN, -0.0, f64::INFINITY, f64::NEG_INFINITY] {
            talqor_intrinsic_buffer_f64_push_unchecked(f64_buffer, value);
        }
        assert!(talqor_intrinsic_buffer_f64_load_unchecked(f64_buffer, 0).is_nan());
        assert_eq!(
            talqor_intrinsic_buffer_f64_load_unchecked(f64_buffer, 1).to_bits(),
            (-0.0f64).to_bits()
        );
        assert_eq!(
            talqor_intrinsic_buffer_f64_load_unchecked(f64_buffer, 2),
            f64::INFINITY
        );
        assert_eq!(
            talqor_intrinsic_buffer_f64_load_unchecked(f64_buffer, 3),
            f64::NEG_INFINITY
        );

        let bool_buffer = talqor_intrinsic_buffer_bool_new(3);
        for value in [0, -9, 42] {
            talqor_intrinsic_buffer_bool_push_unchecked(bool_buffer, value);
        }
        assert_eq!(
            talqor_intrinsic_buffer_bool_load_unchecked(bool_buffer, 0),
            0
        );
        assert_eq!(
            talqor_intrinsic_buffer_bool_load_unchecked(bool_buffer, 1),
            1
        );
        assert_eq!(
            talqor_intrinsic_buffer_bool_load_unchecked(bool_buffer, 2),
            1
        );
        talqor_arc_release(TAG_LIST, f64_buffer);
        talqor_arc_release(TAG_LIST, bool_buffer);
    }

    #[test]
    fn v15_runtime_counter_families_smoke() {
        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        let builder = talqor_intrinsic_string_builder_new(1);
        let builder =
            talqor_intrinsic_string_builder_append_literal(builder, b"talqor".as_ptr(), 6);
        let builder = talqor_intrinsic_string_builder_append_int(builder, 42);
        let builder = talqor_intrinsic_string_builder_append_float(builder, 3.0);
        let builder = talqor_intrinsic_string_builder_append_bool(builder, 1);
        let finished = talqor_intrinsic_string_builder_finish(builder);
        assert_eq!(talqor_str_len(finished), 15);

        let list = talqor_list_with_capacity(1);
        talqor_intrinsic_list_push_reserved(list, TAG_INT, 7);
        assert_eq!(talqor_intrinsic_list_get_data_fused_i64(list, 0), 7);
        let buffer = talqor_intrinsic_buffer_i64_new(1);
        talqor_intrinsic_buffer_i64_push_unchecked(buffer, 9);
        assert_eq!(talqor_intrinsic_buffer_i64_load_unchecked(buffer, 0), 9);
        talqor_arc_release(TAG_LIST, buffer);
        counter_inc(&BORROWED_SLICE_INVALIDATIONS);
        counter_inc(&TYPED_CONTAINER_MATERIALIZATIONS);
        counter_inc(&REGION_ALLOCATIONS);
        counter_add(&REGION_ALLOCATION_BYTES, 64);
        counter_inc(&JSON_LITERAL_SPECIALIZATION_HITS);
        counter_inc(&SYNC_SHADOW_CLONE_HITS);
        counter_inc(&TASK_ELISIONS);

        runtime_counters_set_enabled(false);
        let counters = runtime_counters_snapshot();
        assert!(counters.string_builder_grows >= 1, "{counters:?}");
        assert_eq!(counters.text_sink_appends, 4, "{counters:?}");
        assert_eq!(counters.text_materializations, 1, "{counters:?}");
        assert_eq!(counters.direct_numeric_appends, 3, "{counters:?}");
        assert_eq!(counters.static_string_view_hits, 1, "{counters:?}");
        assert_eq!(counters.borrowed_slice_hits, 1, "{counters:?}");
        assert_eq!(counters.borrowed_slice_invalidations, 1, "{counters:?}");
        assert_eq!(counters.typed_container_hits, 2, "{counters:?}");
        assert_eq!(counters.typed_container_materializations, 1, "{counters:?}");
        assert_eq!(counters.fused_element_loads, 1, "{counters:?}");
        assert_eq!(counters.reserved_list_pushes, 2, "{counters:?}");
        assert_eq!(counters.region_allocations, 1, "{counters:?}");
        assert_eq!(counters.region_allocation_bytes, 64, "{counters:?}");
        assert_eq!(counters.json_literal_specialization_hits, 1, "{counters:?}");
        assert_eq!(counters.sync_shadow_clone_hits, 1, "{counters:?}");
        assert_eq!(counters.task_elisions, 1, "{counters:?}");
    }

    #[test]
    fn string_builder_len_and_clear_reuse_the_allocation() {
        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);
        let builder = talqor_intrinsic_string_builder_new(64);
        let builder = talqor_intrinsic_string_builder_append_int(builder, -42);
        assert_eq!(talqor_intrinsic_string_builder_len(builder), 3);
        let capacity = unsafe { (&*(builder as *const String)).capacity() };

        let builder = talqor_intrinsic_string_builder_clear(builder);
        assert_eq!(talqor_intrinsic_string_builder_len(builder), 0);
        assert_eq!(
            unsafe { (&*(builder as *const String)).capacity() },
            capacity
        );

        let builder = talqor_intrinsic_string_builder_append_bool(builder, 1);
        assert_eq!(unsafe { &*(builder as *const String) }, "true");
        runtime_counters_set_enabled(false);
        let counters = runtime_counters_snapshot();
        assert_eq!(counters.text_sink_len_reads, 2);
        assert_eq!(counters.text_sink_clears, 1);
    }

    #[test]
    fn string_builder_decimal_conversion_covers_i64_edges_and_templates() {
        for (value, expected) in [
            (i64::MIN, "-9223372036854775808"),
            (-1, "-1"),
            (0, "0"),
            (7, "7"),
            (i64::MAX, "9223372036854775807"),
        ] {
            let builder = talqor_intrinsic_string_builder_new(32);
            let builder = talqor_intrinsic_string_builder_append_int(builder, value);
            assert_eq!(unsafe { &*(builder as *const String) }, expected);
        }

        let builder = talqor_intrinsic_string_builder_new(32);
        let builder = talqor_intrinsic_string_builder_append_decorated_int(
            builder,
            b"value=".as_ptr(),
            6,
            i64::MIN,
            b";".as_ptr(),
            1,
        );
        assert_eq!(
            unsafe { &*(builder as *const String) },
            "value=-9223372036854775808;"
        );
    }

    #[test]
    fn test_vec_from_list_converts_numeric_tags() {
        let list = talqor_list_new();
        talqor_list_push(list, TAG_INT, 3);
        talqor_list_push(list, TAG_FLOAT, 2.5f64.to_bits() as i64);
        talqor_list_push(list, TAG_BOOL, 1);

        let vec = talqor_vec_from_list(list);
        assert_eq!(talqor_vec_len(vec), 3);
        assert!((talqor_vec_get(vec, 0) - 3.0).abs() < 1e-10);
        assert!((talqor_vec_get(vec, 1) - 2.5).abs() < 1e-10);
        assert!((talqor_vec_get(vec, 2) - 1.0).abs() < 1e-10);

        talqor_arc_release(TAG_VECTOR, vec);
        talqor_arc_release(TAG_LIST, list);
    }

    #[test]
    fn arc_strings_survive_aliases_and_recursive_list_overwrite() {
        let first = string_ptr("first");
        let second = string_ptr("second");
        let list = talqor_list_new();

        talqor_list_push(list, TAG_STRING, first);
        assert_eq!(unsafe { (*(first as *const TalqorString)).ref_count }, 2);

        talqor_list_set(list, 0, TAG_STRING, second);
        assert_eq!(unsafe { (*(first as *const TalqorString)).ref_count }, 1);
        assert_eq!(unsafe { (*(second as *const TalqorString)).ref_count }, 2);
        let borrowed_copy = talqor_list_get_data(list, 0);
        assert_eq!(clone_string(borrowed_copy), "second");
        talqor_arc_release(TAG_STRING, borrowed_copy);

        talqor_arc_release(TAG_STRING, first);
        talqor_arc_release(TAG_STRING, second);
        talqor_arc_release(TAG_LIST, list);
    }

    #[test]
    fn arc_closure_capture_overwrite_retains_new_and_releases_old() {
        let first = string_ptr("captured-a");
        let second = string_ptr("captured-b");
        let closure = talqor_closure_new(0, 1);

        talqor_closure_set_env(closure, 0, first);
        talqor_closure_set_env_tag(closure, 0, TAG_STRING);
        assert_eq!(unsafe { (*(first as *const TalqorString)).ref_count }, 2);

        talqor_closure_set_env(closure, 0, second);
        talqor_closure_set_env_tag(closure, 0, TAG_STRING);
        assert_eq!(unsafe { (*(first as *const TalqorString)).ref_count }, 1);
        assert_eq!(unsafe { (*(second as *const TalqorString)).ref_count }, 2);

        talqor_arc_release(TAG_STRING, first);
        talqor_arc_release(TAG_STRING, second);
        talqor_arc_release(TAG_CLOSURE, closure);
    }

    #[test]
    fn arc_object_field_and_task_pointer_slot_own_overwrites() {
        let first = string_ptr("owned-a");
        let second = string_ptr("owned-b");
        let object = talqor_obj_new(1, 1);

        talqor_obj_set(object, 0, first);
        talqor_obj_set_tag(object, 0, TAG_STRING);
        assert_eq!(unsafe { (*(first as *const TalqorString)).ref_count }, 2);
        talqor_obj_set(object, 0, second);
        talqor_obj_set_tag(object, 0, TAG_STRING);
        assert_eq!(unsafe { (*(first as *const TalqorString)).ref_count }, 1);
        assert_eq!(unsafe { (*(second as *const TalqorString)).ref_count }, 2);

        let task = talqor_task_new_with_ptrs(0, 0, 0, 1);
        talqor_task_set_local_ptr(task, 0, TAG_STRING, first);
        assert_eq!(talqor_task_get_local_ptr(task, 0), first);
        assert_eq!(unsafe { (*(first as *const TalqorString)).ref_count }, 2);
        talqor_task_set_local_ptr(task, 0, TAG_STRING, second);
        assert_eq!(unsafe { (*(first as *const TalqorString)).ref_count }, 1);
        assert_eq!(unsafe { (*(second as *const TalqorString)).ref_count }, 3);

        talqor_arc_release(TAG_STRING, first);
        talqor_arc_release(TAG_STRING, second);
        talqor_arc_release(TAG_OBJECT, object);
        talqor_arc_release(TAG_TASK, task);
    }

    #[test]
    fn task_cancellation_releases_await_chain_and_pointer_spills_once() {
        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);
        let captured = string_ptr("cancelled-frame");
        let parent = talqor_task_new_with_ptrs(dummy_resume as *const () as i64, 0, 0, 1);
        let child = talqor_timer_new(60_000);
        talqor_arc_retain(TAG_TASK, child);
        talqor_task_set_local_ptr(parent, 0, TAG_STRING, captured);
        talqor_task_set_awaiting(parent, child);
        assert_eq!(unsafe { (*(captured as *const TalqorString)).ref_count }, 2);
        assert_eq!(unsafe { (*(child as *const TalqorTask)).ref_count }, 2);

        assert_eq!(talqor_task_cancel(parent), TASK_ERROR);
        assert_eq!(talqor_task_cancel(parent), TASK_ERROR);
        assert_eq!(talqor_task_get_status(parent), TASK_ERROR);
        assert_eq!(talqor_task_get_status(child), TASK_ERROR);
        assert_eq!(unsafe { (*(captured as *const TalqorString)).ref_count }, 1);
        assert_eq!(unsafe { (*(child as *const TalqorTask)).ref_count }, 1);
        let counters = runtime_counters_snapshot();
        assert_eq!(counters.task_allocations, 2);
        assert!(counters.task_allocation_bytes >= 2 * size_of::<TalqorTask>() as u64);
        assert_eq!(counters.task_cancellations, 2);

        talqor_arc_release(TAG_STRING, captured);
        talqor_arc_release(TAG_TASK, child);
        talqor_arc_release(TAG_TASK, parent);
        runtime_counters_set_enabled(false);
    }

    #[test]
    fn ownership_stress_balances_nested_container_and_cancelled_frame_allocations() {
        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);
        for index in 0..2_000 {
            let value = string_ptr(format!("owned-{index}"));
            let list = talqor_list_new();
            talqor_list_push(list, TAG_STRING, value);
            let task = talqor_task_new_with_ptrs(dummy_resume as *const () as i64, 0, 0, 1);
            talqor_task_set_local_ptr(task, 0, TAG_LIST, list);

            talqor_arc_release(TAG_STRING, value);
            talqor_arc_release(TAG_LIST, list);
            assert_eq!(talqor_task_cancel(task), TASK_ERROR);
            talqor_arc_release(TAG_TASK, task);
        }
        let counters = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        assert_eq!(counters.allocation_count, 6_000);
        assert_eq!(counters.arc_deallocations, 6_000);
        assert_eq!(counters.task_allocations, 2_000);
        assert_eq!(counters.task_cancellations, 2_000);
    }

    #[test]
    fn immortal_literal_arc_and_builder_copy_on_write() {
        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);
        let literal = talqor_str_lit_immortal(b"literal".as_ptr(), 7);
        assert_eq!(
            unsafe { (*(literal as *const TalqorString)).ref_count },
            IMMORTAL_STRING_REFCOUNT
        );
        talqor_arc_retain(TAG_STRING, literal);
        talqor_arc_release(TAG_STRING, literal);
        assert_eq!(
            unsafe { (*(literal as *const TalqorString)).ref_count },
            IMMORTAL_STRING_REFCOUNT
        );

        let list = talqor_list_new();
        talqor_list_push(list, TAG_STRING, literal);
        talqor_arc_release(TAG_LIST, list);
        assert_eq!(clone_string(literal), "literal");

        let mutable = talqor_intrinsic_string_builder_append_literal(literal, b"!".as_ptr(), 1);
        assert_ne!(mutable, literal);
        assert_eq!(clone_string(literal), "literal");
        assert_eq!(clone_string(mutable), "literal!");
        talqor_arc_release(TAG_STRING, mutable);
        let counters = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        assert_eq!(counters.string_allocations, 2); // one immortal header + one COW builder
    }

    #[test]
    fn type_of_and_io_read_file_return_arc_managed_talqor_strings() {
        for (tag, expected) in [
            (TAG_INT, "Number.int32"),
            (TAG_STRING, "Character.string"),
            (TAG_TENSOR, "Dataset.tensor"),
        ] {
            let ptr = talqor_type_of(tag);
            assert_ne!(ptr, 0);
            assert_eq!(unsafe { (*(ptr as *const TalqorString)).ref_count }, 1);
            assert_eq!(unsafe { string_ref(ptr) }, expected);

            talqor_arc_retain(TAG_STRING, ptr);
            assert_eq!(unsafe { (*(ptr as *const TalqorString)).ref_count }, 2);
            assert_eq!(unsafe { string_ref(ptr) }, expected);

            talqor_arc_release(TAG_STRING, ptr);
            assert_eq!(unsafe { (*(ptr as *const TalqorString)).ref_count }, 1);
            assert_eq!(unsafe { string_ref(ptr) }, expected);

            talqor_arc_release(TAG_STRING, ptr);
        }

        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let temp_path = std::env::temp_dir().join(format!(
            "talqor_runtime_io_read_file_{}_{}.txt",
            std::process::id(),
            unique
        ));
        let expected_content = "talqor arc string payload\nline two";
        std::fs::write(&temp_path, expected_content).expect("write temp file");

        let path_ptr = string_ptr(temp_path.to_string_lossy().to_string());
        let file_str_ptr = talqor_io_read_file(path_ptr);
        let _ = std::fs::remove_file(&temp_path);

        assert_ne!(file_str_ptr, 0);
        assert_eq!(
            unsafe { (*(file_str_ptr as *const TalqorString)).ref_count },
            1
        );
        assert_eq!(unsafe { string_ref(file_str_ptr) }, expected_content);

        talqor_arc_retain(TAG_STRING, file_str_ptr);
        assert_eq!(
            unsafe { (*(file_str_ptr as *const TalqorString)).ref_count },
            2
        );
        assert_eq!(unsafe { string_ref(file_str_ptr) }, expected_content);

        talqor_arc_release(TAG_STRING, file_str_ptr);
        assert_eq!(
            unsafe { (*(file_str_ptr as *const TalqorString)).ref_count },
            1
        );
        assert_eq!(unsafe { string_ref(file_str_ptr) }, expected_content);

        talqor_arc_release(TAG_STRING, file_str_ptr);
        talqor_arc_release(TAG_STRING, path_ptr);
    }

    #[test]
    fn list_slice_handles_inverted_negative_and_extreme_bounds_without_panic() {
        let list = talqor_list_new();
        talqor_list_push(list, TAG_INT, 10);
        talqor_list_push(list, TAG_INT, 20);
        talqor_list_push(list, TAG_INT, 30);

        for (start, end) in [
            (2, 1),
            (3, 0),
            (-1, -3),
            (-100, -50),
            (i64::MIN, -10),
            (i64::MIN, i64::MIN),
            (i64::MAX, i64::MAX),
            (10, i64::MAX),
            (i64::MAX, 0),
        ] {
            let empty_slice = talqor_list_slice(list, start, end);
            assert_ne!(empty_slice, 0);
            assert_eq!(talqor_list_len(empty_slice), 0);
            talqor_arc_release(TAG_LIST, empty_slice);
        }

        let full_slice = talqor_list_slice(list, i64::MIN, i64::MAX);
        assert_eq!(talqor_list_len(full_slice), 3);
        assert_eq!(talqor_list_get_data(full_slice, 0), 10);
        assert_eq!(talqor_list_get_data(full_slice, 2), 30);
        talqor_arc_release(TAG_LIST, full_slice);

        talqor_arc_release(TAG_LIST, list);
    }

    #[test]
    fn str_lit_null_and_range_extremes_do_not_panic() {
        let null_zero = talqor_str_lit(std::ptr::null(), 0);
        assert_ne!(null_zero, 0);
        assert_eq!(unsafe { string_ref(null_zero) }, "");
        talqor_arc_release(TAG_STRING, null_zero);

        let null_neg = talqor_str_lit(std::ptr::null(), -8);
        assert_ne!(null_neg, 0);
        assert_eq!(unsafe { string_ref(null_neg) }, "");
        talqor_arc_release(TAG_STRING, null_neg);

        let hi_iter = talqor_iter_from_range(i64::MAX - 2, i64::MAX, 5);
        assert_eq!(talqor_iter_has_next(hi_iter), 1);
        assert_eq!(talqor_iter_next_data(hi_iter), i64::MAX - 2);
        assert_eq!(talqor_iter_has_next(hi_iter), 0);
        talqor_arc_release(TAG_ITERATOR, hi_iter);

        let lo_iter = talqor_iter_from_range(i64::MIN + 2, i64::MIN, -5);
        assert_eq!(talqor_iter_has_next(lo_iter), 1);
        assert_eq!(talqor_iter_next_data(lo_iter), i64::MIN + 2);
        assert_eq!(talqor_iter_has_next(lo_iter), 0);
        talqor_arc_release(TAG_ITERATOR, lo_iter);
    }

    #[test]
    fn vec_set_normalizes_negative_indices_and_ignores_out_of_bounds() {
        let vec = talqor_vec_with_capacity(3);
        talqor_vec_push(vec, 1.0);
        talqor_vec_push(vec, 2.0);
        talqor_vec_push(vec, 3.0);

        talqor_vec_set(vec, -1, 9.0);
        talqor_vec_set(vec, -3, 7.0);
        talqor_vec_set(vec, -4, 99.0);
        talqor_vec_set(vec, i64::MIN, 99.0);
        talqor_vec_set(vec, 3, 99.0);
        talqor_vec_set(vec, i64::MAX, 99.0);

        assert_eq!(talqor_vec_get(vec, 0), 7.0);
        assert_eq!(talqor_vec_get(vec, 1), 2.0);
        assert_eq!(talqor_vec_get(vec, -1), 9.0);

        talqor_arc_release(TAG_VECTOR, vec);
    }

    #[test]
    fn list_set_f64_releases_overwritten_arc_slots_and_preserves_exact_f64() {
        let str_slot = string_ptr("overwritten-string");
        let obj_slot = talqor_obj_new(1, 1);
        let list = talqor_list_new();

        talqor_list_push(list, TAG_STRING, str_slot);
        talqor_list_push(list, TAG_OBJECT, obj_slot);
        assert_eq!(unsafe { (*(str_slot as *const TalqorString)).ref_count }, 2);
        assert_eq!(unsafe { (*(obj_slot as *const TalqorObject)).ref_count }, 2);

        let exact_pi = std::f64::consts::PI;
        let neg_zero = -0.0_f64;
        talqor_list_set_f64(list, 0, exact_pi);
        talqor_list_set_f64(list, -1, neg_zero);

        assert_eq!(unsafe { (*(str_slot as *const TalqorString)).ref_count }, 1);
        assert_eq!(unsafe { (*(obj_slot as *const TalqorObject)).ref_count }, 1);
        assert_eq!(talqor_list_get_tag(list, 0), TAG_FLOAT);
        assert_eq!(talqor_list_get_tag(list, 1), TAG_FLOAT);
        assert_eq!(
            talqor_list_get_data_f64(list, 0).to_bits(),
            exact_pi.to_bits()
        );
        assert_eq!(
            talqor_list_get_data_f64(list, 1).to_bits(),
            neg_zero.to_bits()
        );

        talqor_arc_release(TAG_STRING, str_slot);
        talqor_arc_release(TAG_OBJECT, obj_slot);
        talqor_arc_release(TAG_LIST, list);
    }

    #[test]
    fn null_object_pointer_operations_raise_exception_without_ub() {
        talqor_clear_exception();

        assert_eq!(talqor_obj_get(0, 0), 0);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();

        assert_eq!(talqor_obj_get_f64(0, 0).to_bits(), 0.0_f64.to_bits());
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();

        assert_eq!(talqor_obj_get_tag(0, 0), TAG_NONE);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();

        talqor_obj_set(0, 0, 42);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();

        talqor_obj_set_f64(0, 0, 3.5);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();

        talqor_obj_set_tag(0, 0, TAG_INT);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();
    }

    #[test]
    fn fixed_object_layout_header_offsets_and_arc_drop_work() {
        assert_eq!(TALQOR_OBJ_HEADER_BYTES, 24);
        assert_eq!(TALQOR_TYPE_META_HEADER_BYTES, 32);
        assert_eq!(std::mem::offset_of!(TalqorObjectHeader, ref_count), 0);
        assert_eq!(std::mem::offset_of!(TalqorObjectHeader, type_id), 8);
        assert_eq!(std::mem::offset_of!(TalqorObjectHeader, vtable_ptr), 16);
        assert_eq!(std::mem::offset_of!(TalqorTypeMeta, type_id), 0);
        assert_eq!(std::mem::offset_of!(TalqorTypeMeta, num_slots), 8);
        assert_eq!(std::mem::offset_of!(TalqorTypeMeta, flags), 16);
        assert_eq!(std::mem::offset_of!(TalqorTypeMeta, vtable_len), 24);

        // Build a 5-slot static TalqorTypeMeta:
        // slot 0: int, slot 1: float, slot 2: str (ARC), slots 3..4: DynamicAny (payload + tag)
        let meta_words: [i64; 9] = [
            77, // type_id
            5,  // num_slots
            0,  // flags (has ARC slots)
            0,  // vtable_len
            TAG_INT,
            TAG_FLOAT,
            TAG_STRING,
            SLOT_TAG_DYNAMIC_PAYLOAD,
            SLOT_TAG_DYNAMIC_TAG,
        ];
        let meta_ptr = meta_words.as_ptr() as i64;
        let obj = talqor_obj_alloc_meta(meta_ptr);
        assert_ne!(obj, 0);

        let header = unsafe { &*(obj as *const TalqorObjectHeader) };
        assert_eq!(header.ref_count, 1);
        assert_eq!(header.type_id, 77);
        assert_eq!(header.vtable_ptr, meta_ptr | HDR_VTABLE_FLAG_ACYCLIC);
        assert_eq!(header_meta_ptr(header.vtable_ptr) as i64, meta_ptr);

        let s1 = string_ptr("hello-fixed");
        let s2 = string_ptr("any-payload");
        talqor_intrinsic_mem_store_i64(obj, 24, 12345, 1);
        talqor_intrinsic_mem_store_f64(obj, 32, -6.25, 1);
        talqor_intrinsic_obj_store_ptr(obj, 40, TAG_STRING, s1, 1, 1);
        // DynamicAny at slots 3..4 (+48 payload, +56 runtime tag)
        talqor_arc_retain(TAG_STRING, s2);
        talqor_intrinsic_mem_store_i64(obj, 48, s2, 1);
        talqor_intrinsic_mem_store_i64(obj, 56, TAG_STRING, 1);

        assert_eq!(unsafe { (*(s1 as *const TalqorString)).ref_count }, 2);
        assert_eq!(unsafe { (*(s2 as *const TalqorString)).ref_count }, 2);
        assert_eq!(talqor_intrinsic_mem_load_i64(obj, 24, 1), 12345);
        assert_eq!(talqor_intrinsic_mem_load_f64(obj, 32, 1), -6.25);

        let loaded_s1 = talqor_intrinsic_obj_load_ptr(obj, 40, TAG_STRING, 1);
        assert_eq!(loaded_s1, s1);
        assert_eq!(unsafe { (*(s1 as *const TalqorString)).ref_count }, 3);
        talqor_arc_release(TAG_STRING, loaded_s1);

        // Releasing obj drops both static TAG_STRING slot 2 and dynamic TAG_STRING slot 3..4
        talqor_arc_release(TAG_OBJECT, obj);
        assert_eq!(unsafe { (*(s1 as *const TalqorString)).ref_count }, 1);
        assert_eq!(unsafe { (*(s2 as *const TalqorString)).ref_count }, 1);

        talqor_arc_release(TAG_STRING, s1);
        talqor_arc_release(TAG_STRING, s2);
    }

    #[test]
    fn struct_box_and_unbox_meta_preserve_independent_copies_and_arc_counts() {
        let meta_words: [i64; 6] = [88, 2, META_IS_STRUCTURE, 0, TAG_INT, TAG_STRING];
        let meta_ptr = meta_words.as_ptr() as i64;

        let s_orig = string_ptr("boxed-struct-str");
        let s_prev = string_ptr("prev-stack-str");
        let mut src_stack: [i64; 2] = [42, s_orig];
        let mut dst_stack: [i64; 2] = [99, s_prev];

        let boxed = talqor_struct_box_meta(src_stack.as_ptr() as i64, meta_ptr);
        assert_ne!(boxed, 0);
        assert_eq!(unsafe { (*(s_orig as *const TalqorString)).ref_count }, 2);

        // Mutating src_stack does not mutate boxed copy
        src_stack[0] = 777;
        talqor_struct_unbox_meta(dst_stack.as_mut_ptr() as i64, boxed, meta_ptr);
        assert_eq!(dst_stack[0], 42);
        assert_eq!(dst_stack[1], s_orig);
        // s_orig now owned by src_stack + boxed + dst_stack = 3; s_prev was released on overwrite (drop -> 0)
        assert_eq!(unsafe { (*(s_orig as *const TalqorString)).ref_count }, 3);

        // Self-unbox / overwrite with same pointer stays balanced
        talqor_struct_unbox_meta(dst_stack.as_mut_ptr() as i64, boxed, meta_ptr);
        assert_eq!(unsafe { (*(s_orig as *const TalqorString)).ref_count }, 3);

        talqor_arc_release(TAG_OBJECT, boxed);
        assert_eq!(unsafe { (*(s_orig as *const TalqorString)).ref_count }, 2);

        // Clean up stack slots' references
        talqor_arc_release(TAG_STRING, dst_stack[1]);
        talqor_arc_release(TAG_STRING, src_stack[1]);
    }

    #[test]
    fn ptr_offset_and_unlowered_struct_box_unbox_fallbacks_behave_safely() {
        assert_eq!(talqor_intrinsic_ptr_offset(1000, 24), 1024);
        assert_eq!(talqor_intrinsic_ptr_offset(1000, -16), 984);
        assert_eq!(talqor_intrinsic_ptr_offset(i64::MAX, 1), i64::MIN);

        talqor_clear_exception();
        assert_eq!(talqor_intrinsic_struct_box(0, 1), 0);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();

        talqor_intrinsic_struct_unbox(0, 0, 1);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();
    }

    #[test]
    fn typed_list_tagless_operations_inline_header_sync_and_nullable_json() {
        // Scalar int/float/bool typed lists and intrinsic loads/stores.
        let ints = talqor_typed_list_with_capacity(TAG_INT, 4);
        talqor_typed_list_push_i64(ints, 10);
        talqor_typed_list_push_i64(ints, 20);
        talqor_typed_list_push_i64(ints, 30);
        {
            let raw = unsafe { &*(ints as *const TalqorList) };
            assert_eq!(raw.elem_tag, TAG_INT);
            assert!(!raw.has_tags());
            assert!(raw.cap >= 4);
        }
        assert_eq!(talqor_intrinsic_typed_list_load_i64(ints, 0, 0), 10);
        assert_eq!(talqor_intrinsic_typed_list_load_i64(ints, -1, 0), 30);
        assert_eq!(talqor_intrinsic_typed_list_load_i64(ints, 99, 0), 0);
        assert_eq!(talqor_intrinsic_typed_list_load_i64(ints, i64::MIN, 0), 0);
        assert_eq!(talqor_intrinsic_typed_list_load_i64(0, 0, 0), 0);
        talqor_intrinsic_typed_list_store_i64(ints, -2, 250, 0);
        talqor_intrinsic_typed_list_store_i64(ints, 99, 999, 0);
        assert_eq!(talqor_list_get_data(ints, 1), 250);
        assert_eq!(talqor_list_get_tag(ints, 1), TAG_INT);

        let bools = talqor_typed_list_with_capacity(TAG_BOOL, 2);
        talqor_typed_list_push_i64(bools, -7);
        talqor_typed_list_push_i64(bools, 0);
        talqor_intrinsic_typed_list_store_i64(bools, 1, 42, 0);
        assert_eq!(talqor_intrinsic_typed_list_load_i64(bools, 0, 0), 1);
        assert_eq!(talqor_intrinsic_typed_list_load_i64(bools, 1, 0), 1);

        let floats = talqor_typed_list_with_capacity(TAG_FLOAT, 2);
        talqor_typed_list_push_f64(floats, -0.0);
        talqor_typed_list_push_f64(floats, 3.25);
        talqor_intrinsic_typed_list_store_f64(floats, -1, 6.5, 0);
        assert_eq!(
            talqor_intrinsic_typed_list_load_f64(floats, 0, 0).to_bits(),
            (-0.0_f64).to_bits()
        );
        assert_eq!(talqor_intrinsic_typed_list_load_f64(floats, 1, 0), 6.5);

        let vec_from_floats = talqor_vec_from_list(floats);
        assert_eq!(talqor_vec_len(vec_from_floats), 2);
        assert_eq!(talqor_vec_get(vec_from_floats, 1), 6.5);
        talqor_arc_release(TAG_VECTOR, vec_from_floats);

        // Simulate inline codegen fast-path append into `list[str?]` (updating header `len`
        // and writing via `data_ptr` directly).
        let nullable_strs = talqor_typed_list_with_capacity(TAG_STRING, 4);
        let s_alpha = string_ptr("alpha");
        let s_beta = string_ptr("beta");
        let s_gamma = string_ptr("gamma");
        unsafe {
            let raw = &mut *(nullable_strs as *mut TalqorList);
            assert_eq!(raw.len, 0);
            *raw.data_ptr.add(0) = s_alpha;
            *raw.data_ptr.add(1) = 0; // none inside list[str?]
            *raw.data_ptr.add(2) = s_beta;
            raw.len = 3;
        }
        assert_eq!(talqor_list_get_tag(nullable_strs, 0), TAG_STRING);
        assert_eq!(talqor_list_get_tag(nullable_strs, 1), TAG_NONE);
        assert_eq!(talqor_list_get_tag(nullable_strs, 2), TAG_STRING);

        let json_ptr = talqor_json_dumps_list(nullable_strs);
        assert_eq!(clone_string(json_ptr), "[\"alpha\",null,\"beta\"]");
        talqor_arc_release(TAG_STRING, json_ptr);

        // Slicing a tagless list preserves elem_tag and empty tags while retaining non-null ARC slots.
        let sub = talqor_list_slice(nullable_strs, 0, 2);
        {
            let sub_raw = unsafe { &*(sub as *const TalqorList) };
            assert_eq!(sub_raw.elem_tag, TAG_STRING);
            assert!(!sub_raw.has_tags());
            assert_eq!(sub_raw.len, 2);
        }
        assert_eq!(unsafe { (*(s_alpha as *const TalqorString)).ref_count }, 2);
        assert_eq!(talqor_list_get_tag(sub, 1), TAG_NONE);
        talqor_arc_release(TAG_LIST, sub);
        assert_eq!(unsafe { (*(s_alpha as *const TalqorString)).ref_count }, 1);

        // Reconciling push + intrinsic load_ptr / store_ptr (including move-elided OOB/null safety).
        talqor_typed_list_push_ptr(nullable_strs, TAG_STRING, s_gamma, 0);
        assert_eq!(talqor_list_len(nullable_strs), 4);
        let loaded = talqor_intrinsic_typed_list_load_ptr(nullable_strs, 3, TAG_STRING, 0);
        assert_eq!(loaded, s_gamma);
        assert_eq!(unsafe { (*(s_gamma as *const TalqorString)).ref_count }, 2);
        talqor_arc_release(TAG_STRING, loaded);

        // Self-overwrite with retain_new = 1 preserves ref_count == 1.
        talqor_intrinsic_typed_list_store_ptr(nullable_strs, 0, TAG_STRING, s_alpha, 1, 0);
        assert_eq!(unsafe { (*(s_alpha as *const TalqorString)).ref_count }, 1);

        // Move-elided (`retain_new == 0`) store/push on OOB or null list releases temp without leak.
        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);
        let oob_temp = string_ptr("oob-temp");
        talqor_intrinsic_typed_list_store_ptr(nullable_strs, 99, TAG_STRING, oob_temp, 0, 0);
        let null_store_temp = string_ptr("null-store-temp");
        talqor_intrinsic_typed_list_store_ptr(0, 0, TAG_STRING, null_store_temp, 0, 0);
        let null_push_temp = string_ptr("null-push-temp");
        talqor_typed_list_push_ptr(0, TAG_STRING, null_push_temp, 0);
        let snap = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        drop(_guard);
        assert_eq!(snap.allocation_count, 3);
        assert_eq!(snap.arc_deallocations, 3);

        // `talqor_str_split` returns tagless `TAG_STRING` even when `s == 0`, and moves +1 part refs.
        let empty_split = talqor_str_split(0, 0);
        assert_eq!(
            unsafe { (*(empty_split as *const TalqorList)).elem_tag },
            TAG_STRING
        );
        assert_eq!(talqor_list_len(empty_split), 0);
        talqor_arc_release(TAG_LIST, empty_split);

        let csv = string_ptr("x,y,z");
        let comma = string_ptr(",");
        let parts = talqor_str_split(csv, comma);
        {
            let raw_parts = unsafe { &*(parts as *const TalqorList) };
            assert_eq!(raw_parts.elem_tag, TAG_STRING);
            assert!(!raw_parts.has_tags());
            assert_eq!(raw_parts.len, 3);
            assert_eq!(
                unsafe { (*(talqor_list_data_slice(raw_parts)[0] as *const TalqorString)).ref_count },
                1
            );
        }
        talqor_arc_release(TAG_LIST, parts);
        talqor_arc_release(TAG_STRING, comma);
        talqor_arc_release(TAG_STRING, csv);

        // `talqor_iter_from_range` backs iterator with tagless `TAG_INT` list.
        let range_iter = talqor_iter_from_range(2, 6, 2);
        {
            let raw_iter = unsafe { &*(range_iter as *const TalqorIterator) };
            let backing = unsafe { &*(raw_iter.list_ptr as *const TalqorList) };
            assert_eq!(backing.elem_tag, TAG_INT);
            assert!(!backing.has_tags());
        }
        assert_eq!(talqor_iter_next_tag(range_iter), TAG_INT);
        assert_eq!(talqor_iter_next_data(range_iter), 2);
        assert_eq!(talqor_iter_next_tag(range_iter), TAG_INT);
        assert_eq!(talqor_iter_next_data(range_iter), 4);
        assert_eq!(talqor_iter_has_next(range_iter), 0);
        talqor_arc_release(TAG_ITERATOR, range_iter);

        // Dropping `nullable_strs` drops inline-pushed `s_alpha`, `s_beta`, and pushed `s_gamma`.
        talqor_arc_release(TAG_LIST, nullable_strs);
        talqor_arc_release(TAG_LIST, floats);
        talqor_arc_release(TAG_LIST, bools);
        talqor_arc_release(TAG_LIST, ints);
    }

    #[test]
    fn dynamic_none_fill_upgrades_to_arc_tagless_and_materializes_on_heterogeneous_write() {
        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        let piles = talqor_list_fill_dynamic(TAG_NONE, 0, 3);
        {
            let raw = unsafe { &*(piles as *const TalqorList) };
            assert_eq!(raw.elem_tag, TAG_NONE);
            assert!(!raw.has_tags());
            assert_eq!(raw.len, 3);
        }
        assert_eq!(talqor_list_get_tag(piles, 0), TAG_NONE);

        // Storing an ARC pointer (`TAG_OBJECT`) into `[none; 3]` upgrades `elem_tag` in-place
        // without allocating `tags`!
        let disk = talqor_obj_new(1, 1);
        talqor_list_set(piles, 1, TAG_OBJECT, disk);
        {
            let raw = unsafe { &*(piles as *const TalqorList) };
            assert_eq!(raw.elem_tag, TAG_OBJECT);
            assert!(!raw.has_tags());
        }
        assert_eq!(talqor_list_get_tag(piles, 0), TAG_NONE);
        assert_eq!(talqor_list_get_tag(piles, 1), TAG_OBJECT);
        assert_eq!(talqor_list_get_tag(piles, 2), TAG_NONE);
        assert_eq!(runtime_counters_snapshot().typed_container_materializations, 0);

        // Storing `none` (`TAG_NONE`, `0`) into `TAG_OBJECT` list keeps it tagless.
        talqor_list_set(piles, 0, TAG_NONE, 0);
        assert_eq!(
            unsafe { (*(piles as *const TalqorList)).elem_tag },
            TAG_OBJECT
        );
        assert_eq!(runtime_counters_snapshot().typed_container_materializations, 0);

        // Storing a scalar `TAG_INT` materializes `tags` preserving `[TAG_NONE, TAG_OBJECT, TAG_INT]`
        // and does NOT inflate `allocation_count`.
        talqor_list_set(piles, 2, TAG_INT, 77);
        {
            let raw = unsafe { &*(piles as *const TalqorList) };
            assert_eq!(raw.elem_tag, LIST_ELEM_DYNAMIC);
            assert!(raw.has_tags());
            let tags_vec: Vec<i64> = (0..3)
                .map(|i| talqor_list_tag_at(raw, i, talqor_list_data_slice(raw)[i]))
                .collect();
            assert_eq!(tags_vec, vec![TAG_NONE, TAG_OBJECT, TAG_INT]);
        }

        talqor_arc_release(TAG_OBJECT, disk);
        talqor_arc_release(TAG_LIST, piles);

        let counters = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        assert_eq!(counters.typed_container_materializations, 1);
        assert_eq!(counters.allocation_count, 2); // piles + disk
        assert_eq!(counters.arc_deallocations, 2);
    }

    #[test]
    fn typed_list_bulk_fill_conserves_arc_counts_and_skips_immortal_strings() {
        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        let item = string_ptr("bulk-arc");
        let filled = talqor_typed_list_fill_i64(TAG_STRING, item, 50);
        assert_eq!(talqor_list_len(filled), 50);
        assert_eq!(unsafe { (*(item as *const TalqorString)).ref_count }, 51);

        talqor_arc_release(TAG_STRING, item);
        assert_eq!(unsafe { (*(item as *const TalqorString)).ref_count }, 50);
        talqor_arc_release(TAG_LIST, filled);

        let counters = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        assert_eq!(counters.allocation_count, 2);
        assert_eq!(counters.arc_deallocations, 2);
        assert_eq!(counters.arc_retain_calls, 50);
        assert_eq!(
            counters.arc_release_calls,
            counters.arc_retain_calls + counters.arc_deallocations
        );

        // Immortal string ref_count stays `IMMORTAL_STRING_REFCOUNT` across bulk fill & drop.
        let immortal = talqor_str_lit_immortal(b"const".as_ptr(), 5);
        let imm_list = talqor_typed_list_fill_i64(TAG_STRING, immortal, 16);
        assert_eq!(
            unsafe { (*(immortal as *const TalqorString)).ref_count },
            IMMORTAL_STRING_REFCOUNT
        );
        talqor_arc_release(TAG_LIST, imm_list);
        assert_eq!(
            unsafe { (*(immortal as *const TalqorString)).ref_count },
            IMMORTAL_STRING_REFCOUNT
        );

        // Float fill and negative repeat count error handling.
        let f_list = talqor_typed_list_fill_f64(-2.5, 4);
        assert_eq!(talqor_list_len(f_list), 4);
        assert_eq!(talqor_intrinsic_typed_list_load_f64(f_list, 3, 0), -2.5);
        talqor_arc_release(TAG_LIST, f_list);

        talqor_clear_exception();
        let neg_list = talqor_typed_list_fill_i64(TAG_INT, 1, -3);
        assert_eq!(talqor_has_exception(), 1);
        assert_eq!(talqor_list_len(neg_list), 0);
        assert_eq!(unsafe { (*(neg_list as *const TalqorList)).elem_tag }, TAG_INT);
        talqor_clear_exception();
        talqor_arc_release(TAG_LIST, neg_list);
    }

    #[test]
    fn list_clone_to_dynamic_clone_to_typed_and_cast_from_tagged_semantics() {
        talqor_clear_exception();
        assert_eq!(talqor_list_clone_to_dynamic(0), 0);
        assert_eq!(talqor_list_clone_to_typed(0, TAG_INT), 0);
        assert_eq!(talqor_list_cast_from_tagged(TAG_NONE, 0, TAG_INT), 0);
        assert_eq!(talqor_list_cast_from_tagged(TAG_LIST, 0, TAG_INT), 0);
        assert_eq!(talqor_list_cast_from_tagged(TAG_UNKNOWN_ANY, 0, TAG_INT), 0);
        assert_eq!(
            talqor_list_cast_from_tagged(TAG_UNKNOWN_ANY_CONSUME, 0, LIST_ELEM_DYNAMIC),
            0
        );
        assert_eq!(talqor_has_exception(), 0);

        // Non-list cast raises runtime error and returns empty fallback list with requested elem_tag.
        let bad_typed = talqor_list_cast_from_tagged(
            TAG_INT,
            42,
            pack_typed_list_elem_spec(TAG_FLOAT, false, 0),
        );
        assert_eq!(talqor_has_exception(), 1);
        assert_eq!(
            unsafe { (*(bad_typed as *const TalqorList)).elem_tag },
            TAG_FLOAT
        );
        assert_eq!(talqor_list_len(bad_typed), 0);
        talqor_arc_release(TAG_LIST, bad_typed);
        talqor_clear_exception();

        let bad_dyn = talqor_list_cast_from_tagged(TAG_INT, 42, LIST_ELEM_DYNAMIC);
        assert_eq!(talqor_has_exception(), 1);
        assert_eq!(
            unsafe { (*(bad_dyn as *const TalqorList)).elem_tag },
            LIST_ELEM_DYNAMIC
        );
        talqor_arc_release(TAG_LIST, bad_dyn);
        talqor_clear_exception();

        // Clone `list[str?]` -> dynamic `list`, mutate dynamic clone independently, then clone back to `list[str?]`.
        let s1 = string_ptr("one");
        let typed_strs = talqor_typed_list_with_capacity(TAG_STRING, 2);
        assert!(is_live_list_ptr(typed_strs));
        assert!(unsafe { (*(typed_strs as *const TalqorList)).is_static_typed() });
        talqor_typed_list_push_ptr(typed_strs, TAG_STRING, s1, 1);
        talqor_typed_list_push_ptr(typed_strs, TAG_STRING, 0, 0);

        let dyn_clone = talqor_list_cast_from_tagged(TAG_LIST, typed_strs, LIST_ELEM_DYNAMIC);
        assert_ne!(dyn_clone, typed_strs);
        assert!(is_live_list_ptr(dyn_clone));
        {
            let raw_dyn = unsafe { &*(dyn_clone as *const TalqorList) };
            assert_eq!(raw_dyn.elem_tag, LIST_ELEM_DYNAMIC);
            assert!(!raw_dyn.is_static_typed());
            let tags_vec: Vec<i64> = (0..2)
                .map(|i| talqor_list_tag_at(raw_dyn, i, talqor_list_data_slice(raw_dyn)[i]))
                .collect();
            assert_eq!(tags_vec, vec![TAG_STRING, TAG_NONE]);
        }
        assert_eq!(unsafe { (*(s1 as *const TalqorString)).ref_count }, 3);

        // 1. Rejecting `none` when `allow_null == false` (both from dynamic `list` and from tagless `src.elem_tag == elem_tag`).
        let reject_null_from_dyn = talqor_list_cast_from_tagged(
            TAG_LIST,
            dyn_clone,
            pack_typed_list_elem_spec(TAG_STRING, false, 0),
        );
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();
        assert_eq!(talqor_list_len(reject_null_from_dyn), 0);
        assert_eq!(unsafe { (*(s1 as *const TalqorString)).ref_count }, 3);
        talqor_arc_release(TAG_LIST, reject_null_from_dyn);

        let reject_null_from_same_tag = talqor_list_clone_to_typed(
            typed_strs,
            pack_typed_list_elem_spec(TAG_STRING, false, 0),
        );
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();
        assert_eq!(talqor_list_len(reject_null_from_same_tag), 0);
        assert_eq!(unsafe { (*(s1 as *const TalqorString)).ref_count }, 3);
        talqor_arc_release(TAG_LIST, reject_null_from_same_tag);

        // `clone_to_typed` accepts `[TAG_STRING, TAG_NONE]` when `allow_null == true` (`list[str?]`).
        let back_to_typed = talqor_list_cast_from_tagged(
            TAG_LIST,
            dyn_clone,
            pack_typed_list_elem_spec(TAG_STRING, true, 0),
        );
        assert_eq!(talqor_has_exception(), 0);
        assert_eq!(
            unsafe { (*(back_to_typed as *const TalqorList)).elem_tag },
            TAG_STRING
        );
        assert!(unsafe { (*(back_to_typed as *const TalqorList)).is_static_typed() });
        assert_eq!(talqor_list_get_tag(back_to_typed, 0), TAG_STRING);
        assert_eq!(talqor_list_get_tag(back_to_typed, 1), TAG_NONE);
        assert_eq!(unsafe { (*(s1 as *const TalqorString)).ref_count }, 4);
        talqor_arc_release(TAG_LIST, back_to_typed);

        // 2. Nullable `[none, obj]` with `pack_typed_list_elem_spec(TAG_OBJECT, true, small_tid)`
        // and rejecting wrong nominal `type_id` (`Small` vs `Large` `TAG_OBJECT`).
        let small_tid: i64 = 101;
        let large_tid: i64 = 202;
        let small_obj = talqor_obj_new(small_tid, 1);
        let large_obj = talqor_obj_new(large_tid, 2);

        let nullable_objs_dyn = talqor_list_new();
        talqor_list_push(nullable_objs_dyn, TAG_NONE, 0);
        talqor_list_push(nullable_objs_dyn, TAG_OBJECT, small_obj);
        assert_eq!(
            unsafe { (*(small_obj as *const TalqorObjectHeader)).ref_count },
            2
        );

        let ok_nullable_small = talqor_list_cast_from_tagged(
            TAG_LIST,
            nullable_objs_dyn,
            pack_typed_list_elem_spec(TAG_OBJECT, true, small_tid),
        );
        assert_eq!(talqor_has_exception(), 0);
        assert_eq!(talqor_list_len(ok_nullable_small), 2);
        assert_eq!(talqor_list_get_tag(ok_nullable_small, 0), TAG_NONE);
        assert_eq!(talqor_list_get_tag(ok_nullable_small, 1), TAG_OBJECT);
        assert_eq!(
            unsafe { (*(small_obj as *const TalqorObjectHeader)).ref_count },
            3
        );

        let reject_non_null_small = talqor_list_clone_to_typed(
            nullable_objs_dyn,
            pack_typed_list_elem_spec(TAG_OBJECT, false, small_tid),
        );
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();
        assert_eq!(talqor_list_len(reject_non_null_small), 0);
        assert_eq!(
            unsafe { (*(small_obj as *const TalqorObjectHeader)).ref_count },
            3
        );
        talqor_arc_release(TAG_LIST, reject_non_null_small);

        // Even when `src.elem_tag == TAG_OBJECT`, wrong nominal `type_id` (`Large` vs `Small`) is rejected in Pass 1!
        let mixed_objs_tagless = talqor_typed_list_with_capacity(TAG_OBJECT, 2);
        talqor_typed_list_push_ptr(mixed_objs_tagless, TAG_OBJECT, small_obj, 1);
        talqor_typed_list_push_ptr(mixed_objs_tagless, TAG_OBJECT, large_obj, 1);
        assert_eq!(
            unsafe { (*(small_obj as *const TalqorObjectHeader)).ref_count },
            4
        );
        assert_eq!(
            unsafe { (*(large_obj as *const TalqorObjectHeader)).ref_count },
            2
        );

        let reject_wrong_nominal = talqor_list_clone_to_typed(
            mixed_objs_tagless,
            pack_typed_list_elem_spec(TAG_OBJECT, false, small_tid),
        );
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();
        assert_eq!(talqor_list_len(reject_wrong_nominal), 0);
        // Pass 1 must fail on `large_obj` before Pass 2 retains `small_obj`!
        assert_eq!(
            unsafe { (*(small_obj as *const TalqorObjectHeader)).ref_count },
            4
        );
        assert_eq!(
            unsafe { (*(large_obj as *const TalqorObjectHeader)).ref_count },
            2
        );
        talqor_arc_release(TAG_LIST, reject_wrong_nominal);
        talqor_arc_release(TAG_LIST, mixed_objs_tagless);
        talqor_arc_release(TAG_LIST, ok_nullable_small);
        talqor_arc_release(TAG_LIST, nullable_objs_dyn);
        talqor_arc_release(TAG_OBJECT, large_obj);
        talqor_arc_release(TAG_OBJECT, small_obj);

        // 3. Deep-cloning nested `list[list[int]]` in `talqor_list_clone_to_dynamic`.
        let inner_typed = talqor_typed_list_with_capacity(TAG_INT, 2);
        talqor_typed_list_push_i64(inner_typed, 10);
        talqor_typed_list_push_i64(inner_typed, 20);
        let outer_typed = talqor_typed_list_with_capacity(TAG_LIST, 1);
        talqor_typed_list_push_ptr(outer_typed, TAG_LIST, inner_typed, 1);
        assert_eq!(unsafe { (*(inner_typed as *const TalqorList)).ref_count }, 2);

        let outer_dyn = talqor_list_clone_to_dynamic(outer_typed);
        assert_ne!(outer_dyn, outer_typed);
        assert!(!unsafe { (*(outer_dyn as *const TalqorList)).is_static_typed() });
        // `inner_typed` must NOT be aliased inside `outer_dyn`!
        assert_eq!(unsafe { (*(inner_typed as *const TalqorList)).ref_count }, 2);
        let inner_dyn = talqor_list_get_data(outer_dyn, 0);
        assert_ne!(inner_dyn, inner_typed);
        assert!(!unsafe { (*(inner_dyn as *const TalqorList)).is_static_typed() });
        assert_eq!(
            unsafe { (*(inner_dyn as *const TalqorList)).elem_tag },
            LIST_ELEM_DYNAMIC
        );
        let nested_str = string_ptr("nested-dyn");
        talqor_append(inner_dyn, TAG_STRING, nested_str);
        talqor_list_set(inner_dyn, 0, TAG_STRING, nested_str);
        assert_eq!(talqor_has_exception(), 0);
        // Original `inner_typed: list[int]` is completely uncorrupted!
        assert_eq!(talqor_list_len(inner_typed), 2);
        assert_eq!(
            unsafe { (*(inner_typed as *const TalqorList)).elem_tag },
            TAG_INT
        );
        assert_eq!(talqor_intrinsic_typed_list_load_i64(inner_typed, 0, 0), 10);
        assert_eq!(talqor_intrinsic_typed_list_load_i64(inner_typed, 1, 0), 20);
        talqor_arc_release(TAG_STRING, nested_str);
        talqor_arc_release(TAG_LIST, inner_dyn);
        talqor_arc_release(TAG_LIST, outer_dyn);
        talqor_arc_release(TAG_LIST, outer_typed);
        talqor_arc_release(TAG_LIST, inner_typed);

        // 4. `TAG_UNKNOWN_ANY` rejecting `0x41414141` without segfaulting, and
        // `TAG_UNKNOWN_ANY_CONSUME` releasing the consumed `+1` source list.
        let bogus_ptr: i64 = 0x4141_4141;
        let bogus_cast = talqor_list_cast_from_tagged(
            TAG_UNKNOWN_ANY,
            bogus_ptr,
            pack_typed_list_elem_spec(TAG_INT, false, 0),
        );
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();
        assert_eq!(talqor_list_len(bogus_cast), 0);
        assert_eq!(
            unsafe { (*(bogus_cast as *const TalqorList)).elem_tag },
            TAG_INT
        );
        talqor_arc_release(TAG_LIST, bogus_cast);

        let bogus_consume =
            talqor_list_cast_from_tagged(TAG_UNKNOWN_ANY_CONSUME, bogus_ptr, LIST_ELEM_DYNAMIC);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();
        assert_eq!(talqor_list_len(bogus_consume), 0);
        talqor_arc_release(TAG_LIST, bogus_consume);

        let ephem_item = string_ptr("ephemeral-closure-ret");
        let ephem_list = talqor_list_new();
        talqor_list_push(ephem_list, TAG_STRING, ephem_item);
        assert_eq!(unsafe { (*(ephem_item as *const TalqorString)).ref_count }, 2);
        assert!(is_live_list_ptr(ephem_list));

        let non_consuming = talqor_list_cast_from_tagged(
            TAG_UNKNOWN_ANY,
            ephem_list,
            pack_typed_list_elem_spec(TAG_STRING, false, 0),
        );
        assert_eq!(talqor_has_exception(), 0);
        assert!(is_live_list_ptr(ephem_list));
        assert_eq!(unsafe { (*(ephem_item as *const TalqorString)).ref_count }, 3);
        talqor_arc_release(TAG_LIST, non_consuming);
        assert_eq!(unsafe { (*(ephem_item as *const TalqorString)).ref_count }, 2);

        let consumed_into_typed = talqor_list_cast_from_tagged(
            TAG_UNKNOWN_ANY_CONSUME,
            ephem_list,
            pack_typed_list_elem_spec(TAG_STRING, false, 0),
        );
        assert_eq!(talqor_has_exception(), 0);
        assert!(!is_live_list_ptr(ephem_list));
        assert!(is_live_list_ptr(consumed_into_typed));
        assert_eq!(talqor_list_len(consumed_into_typed), 1);
        // `ephem_list` was released, so `ephem_item` is owned solely by `ephem_item` local + `consumed_into_typed`!
        assert_eq!(unsafe { (*(ephem_item as *const TalqorString)).ref_count }, 2);
        talqor_arc_release(TAG_LIST, consumed_into_typed);
        assert_eq!(unsafe { (*(ephem_item as *const TalqorString)).ref_count }, 1);
        talqor_arc_release(TAG_STRING, ephem_item);

        // 5. `append` / `talqor_list_push` / `talqor_list_set` refusing to dynamically mutate
        // `is_static_typed == true` lists or non-list pointers (`0x41414141`).
        talqor_append(0, TAG_INT, 1);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();

        talqor_append(bogus_ptr, TAG_INT, 1);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();

        talqor_list_push(bogus_ptr, TAG_INT, 1);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();

        talqor_list_push_f64(bogus_ptr, 1.5);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();

        talqor_list_set(bogus_ptr, 0, TAG_INT, 1);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();

        let static_ints = talqor_typed_list_with_capacity(TAG_INT, 2);
        talqor_typed_list_push_i64(static_ints, 42);
        let stray_str = string_ptr("illegal-elem");
        assert_eq!(unsafe { (*(stray_str as *const TalqorString)).ref_count }, 1);

        talqor_append(static_ints, TAG_STRING, stray_str);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();
        assert_eq!(unsafe { (*(stray_str as *const TalqorString)).ref_count }, 1);

        talqor_list_push(static_ints, TAG_STRING, stray_str);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();
        assert_eq!(unsafe { (*(stray_str as *const TalqorString)).ref_count }, 1);

        talqor_list_push_f64(static_ints, 9.5);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();

        talqor_list_set(static_ints, 0, TAG_STRING, stray_str);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();
        assert_eq!(unsafe { (*(stray_str as *const TalqorString)).ref_count }, 1);
        assert_eq!(
            unsafe { (*(static_ints as *const TalqorList)).elem_tag },
            TAG_INT
        );
        assert_eq!(talqor_list_len(static_ints), 1);
        assert_eq!(talqor_intrinsic_typed_list_load_i64(static_ints, 0, 0), 42);

        let sliced_static = talqor_list_slice(static_ints, 0, 1);
        assert!(unsafe { (*(sliced_static as *const TalqorList)).is_static_typed() });
        talqor_append(sliced_static, TAG_INT, 7);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();
        talqor_arc_release(TAG_LIST, sliced_static);
        talqor_arc_release(TAG_STRING, stray_str);
        talqor_arc_release(TAG_LIST, static_ints);
        assert!(!is_live_list_ptr(static_ints));

        // Mutating `dyn_clone` with an incompatible tag does not affect `typed_strs`,
        // and narrowing `dyn_clone` to `list[str?]` fails in pass 1 BEFORE retaining `s1`!
        talqor_list_push(dyn_clone, TAG_INT, 99);
        assert_eq!(talqor_list_len(typed_strs), 2);
        assert_eq!(unsafe { (*(s1 as *const TalqorString)).ref_count }, 3);

        let failed_narrow = talqor_list_clone_to_typed(
            dyn_clone,
            pack_typed_list_elem_spec(TAG_STRING, true, 0),
        );
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();
        assert_eq!(talqor_list_len(failed_narrow), 0);
        assert_eq!(
            unsafe { (*(failed_narrow as *const TalqorList)).elem_tag },
            TAG_STRING
        );
        // `s1` ref_count must still be 3 (pass 1 rejected before pass 2 retained `s1`).
        assert_eq!(unsafe { (*(s1 as *const TalqorString)).ref_count }, 3);
        talqor_arc_release(TAG_LIST, failed_narrow);

        // `TAG_INT -> TAG_FLOAT` promotion works in `talqor_list_clone_to_typed`.
        let mixed_num = talqor_list_new();
        talqor_list_push(mixed_num, TAG_INT, 7);
        talqor_list_push_f64(mixed_num, 2.5);
        let promoted = talqor_list_clone_to_typed(mixed_num, TAG_FLOAT);
        assert_eq!(talqor_has_exception(), 0);
        assert_eq!(
            unsafe { (*(promoted as *const TalqorList)).elem_tag },
            TAG_FLOAT
        );
        assert_eq!(talqor_intrinsic_typed_list_load_f64(promoted, 0, 0), 7.0);
        assert_eq!(talqor_intrinsic_typed_list_load_f64(promoted, 1, 0), 2.5);

        talqor_arc_release(TAG_LIST, promoted);
        talqor_arc_release(TAG_LIST, mixed_num);
        talqor_arc_release(TAG_LIST, dyn_clone);
        talqor_arc_release(TAG_LIST, typed_strs);
        talqor_arc_release(TAG_STRING, s1);
    }

    #[test]
    fn string_byte_primitives_and_char_at_enforce_utf8_boundaries_and_zero_alloc_byte_ops() {
        talqor_clear_exception();

        // "aé🚀z" -> 'a' (0..1), 'é' (1..3: C3 A9), '🚀' (3..7: F0 9F 9A 80), 'z' (7..8: 7A)
        let sample = string_ptr("aé🚀z");
        let empty = string_ptr("");
        assert_eq!(talqor_str_byte_len(0), 0);
        assert_eq!(talqor_str_byte_len(empty), 0);
        assert_eq!(talqor_str_byte_len(sample), 8);

        // Zero-allocation verification for `talqor_str_byte_len` and `talqor_str_byte_at`.
        let expected_bytes: [i64; 8] = [0x61, 0xC3, 0xA9, 0xF0, 0x9F, 0x9A, 0x80, 0x7A];
        {
            let _guard = runtime_counter_test_lock();
            runtime_counters_reset();
            runtime_counters_set_enabled(true);

            assert_eq!(talqor_str_byte_len(sample), 8);
            for (idx, &expected) in expected_bytes.iter().enumerate() {
                assert_eq!(talqor_str_byte_at(sample, idx as i64), expected);
            }
            assert_eq!(talqor_str_byte_at(sample, -1), 0x7A);
            assert_eq!(talqor_str_byte_at(sample, -7), 0xC3);
            assert_eq!(talqor_str_byte_at(sample, -8), 0x61);

            let snap = runtime_counters_snapshot();
            runtime_counters_set_enabled(false);
            assert_eq!(snap.allocation_count, 0);
            assert_eq!(snap.string_allocations, 0);
            assert_eq!(snap.string_bytes_copied, 0);
        }
        assert_eq!(talqor_has_exception(), 0);

        // `talqor_str_byte_at` null and out-of-bounds checks.
        for (ptr, bad_idx) in [
            (0, 0),
            (empty, 0),
            (sample, 8),
            (sample, -9),
            (sample, i64::MIN),
            (sample, i64::MAX),
        ] {
            assert_eq!(talqor_str_byte_at(ptr, bad_idx), 0);
            assert_eq!(talqor_has_exception(), 1);
            let exc = talqor_get_exception();
            assert_eq!(clone_string(exc), "string byte index out of bounds");
            talqor_arc_release(TAG_STRING, exc);
            talqor_clear_exception();
        }

        // `talqor_str_byte_slice` valid slices (positive, negative, open-ended `i64::MAX`, null).
        let null_slice = talqor_str_byte_slice(0, 0, 4);
        assert_eq!(talqor_has_exception(), 0);
        assert_eq!(clone_string(null_slice), "");
        talqor_arc_release(TAG_STRING, null_slice);

        for (start, end, expected) in [
            (0, 1, "a"),
            (1, 3, "é"),
            (3, 7, "🚀"),
            (0, i64::MAX, "aé🚀z"),
            (3, i64::MAX, "🚀z"),
            (-5, -1, "🚀"),
            (-1, i64::MAX, "z"),
            (-100, 3, "aé"),
            (3, 1, ""),
        ] {
            let sliced = talqor_str_byte_slice(sample, start, end);
            assert_eq!(talqor_has_exception(), 0);
            assert_eq!(clone_string(sliced), expected);
            talqor_arc_release(TAG_STRING, sliced);
        }

        // `talqor_str_byte_slice` UTF-8 boundary violations (including reversed `end < start`
        // where `end` splits a multi-byte scalar, such as `"aé🚀z"[3:2]`).
        for (bad_start, bad_end) in [(2, 3), (1, 2), (3, 5), (-3, 8), (2, 0), (3, 2), (3, -6)] {
            let fallback = talqor_str_byte_slice(sample, bad_start, bad_end);
            assert_eq!(talqor_has_exception(), 1);
            let exc = talqor_get_exception();
            assert_eq!(
                clone_string(exc),
                "string slice index is not on a UTF-8 character boundary"
            );
            talqor_arc_release(TAG_STRING, exc);
            talqor_clear_exception();
            assert_eq!(clone_string(fallback), "");
            talqor_arc_release(TAG_STRING, fallback);
        }

        // `talqor_str_byte_slice_checked` strict bounds + UTF-8 boundary enforcement.
        let checked_null_empty = talqor_str_byte_slice_checked(0, 0, 0);
        assert_eq!(talqor_has_exception(), 0);
        assert_eq!(clone_string(checked_null_empty), "");
        talqor_arc_release(TAG_STRING, checked_null_empty);

        for (start, end, expected) in [
            (0, 0, ""),
            (0, 1, "a"),
            (1, 3, "é"),
            (3, 7, "🚀"),
            (7, 8, "z"),
            (0, 8, "aé🚀z"),
            (8, 8, ""),
        ] {
            let sliced = talqor_str_byte_slice_checked(sample, start, end);
            assert_eq!(talqor_has_exception(), 0);
            assert_eq!(clone_string(sliced), expected);
            talqor_arc_release(TAG_STRING, sliced);
        }

        for (ptr, oob_start, oob_end) in [
            (0, 0, 1),
            (0, -1, 0),
            (empty, 0, 1),
            (sample, -1, 3),
            (sample, 3, 1),
            (sample, 3, 2),
            (sample, 0, 9),
            (sample, 9, 9),
            (sample, i64::MIN, 0),
            (sample, 0, i64::MAX),
        ] {
            let fallback = talqor_str_byte_slice_checked(ptr, oob_start, oob_end);
            assert_eq!(talqor_has_exception(), 1);
            let exc = talqor_get_exception();
            assert_eq!(clone_string(exc), "string slice index out of bounds");
            talqor_arc_release(TAG_STRING, exc);
            talqor_clear_exception();
            assert_eq!(clone_string(fallback), "");
            talqor_arc_release(TAG_STRING, fallback);
        }

        for (bad_start, bad_end) in [(1, 2), (2, 2), (2, 3), (3, 5), (4, 7)] {
            let fallback = talqor_str_byte_slice_checked(sample, bad_start, bad_end);
            assert_eq!(talqor_has_exception(), 1);
            let exc = talqor_get_exception();
            assert_eq!(
                clone_string(exc),
                "string slice index is not on a UTF-8 character boundary"
            );
            talqor_arc_release(TAG_STRING, exc);
            talqor_clear_exception();
            assert_eq!(clone_string(fallback), "");
            talqor_arc_release(TAG_STRING, fallback);
        }

        // `talqor_str_char_at` valid scalar extraction.
        for (idx, expected) in [
            (0, "a"),
            (1, "é"),
            (3, "🚀"),
            (7, "z"),
            (-1, "z"),
            (-5, "🚀"),
            (-7, "é"),
            (-8, "a"),
        ] {
            let ch = talqor_str_char_at(sample, idx);
            assert_eq!(talqor_has_exception(), 0);
            assert_eq!(clone_string(ch), expected);
            talqor_arc_release(TAG_STRING, ch);
        }

        // `talqor_str_char_at` non-UTF-8 boundary vs out-of-bounds errors.
        for mid_utf8_idx in [2, 4, 5, 6, -2, -4] {
            let fallback = talqor_str_char_at(sample, mid_utf8_idx);
            assert_eq!(talqor_has_exception(), 1);
            let exc = talqor_get_exception();
            assert_eq!(
                clone_string(exc),
                "string index is not on a UTF-8 character boundary"
            );
            talqor_arc_release(TAG_STRING, exc);
            talqor_clear_exception();
            assert_eq!(clone_string(fallback), "");
            talqor_arc_release(TAG_STRING, fallback);
        }

        for (ptr, oob_idx) in [
            (0, 0),
            (empty, 0),
            (sample, 8),
            (sample, -9),
            (sample, i64::MIN),
            (sample, i64::MAX),
        ] {
            let fallback = talqor_str_char_at(ptr, oob_idx);
            assert_eq!(talqor_has_exception(), 1);
            let exc = talqor_get_exception();
            assert_eq!(clone_string(exc), "string index out of bounds");
            talqor_arc_release(TAG_STRING, exc);
            talqor_clear_exception();
            assert_eq!(clone_string(fallback), "");
            talqor_arc_release(TAG_STRING, fallback);
        }

        talqor_arc_release(TAG_STRING, empty);
        talqor_arc_release(TAG_STRING, sample);
    }

    #[test]
    fn module_const_storage_normalizes_scalars_and_conserves_arc_across_overwrites_and_clear() {
        const K_MISSING: i64 = -910_001;
        const K_INT: i64 = -910_002;
        const K_BOOL: i64 = -910_003;
        const K_STR: i64 = -910_004;
        const K_LIST: i64 = -910_005;

        clear_module_consts_for_test(&[K_MISSING, K_INT, K_BOOL, K_STR, K_LIST]);

        assert_eq!(talqor_module_const_get_tag(K_MISSING), TAG_NONE);
        assert_eq!(talqor_module_const_get(K_MISSING), 0);

        talqor_module_const_set(K_INT, TAG_INT, 123_456);
        assert_eq!(talqor_module_const_get_tag(K_INT), TAG_INT);
        assert_eq!(talqor_module_const_get(K_INT), 123_456);

        talqor_module_const_set(K_BOOL, TAG_BOOL, -99);
        assert_eq!(talqor_module_const_get_tag(K_BOOL), TAG_BOOL);
        assert_eq!(talqor_module_const_get(K_BOOL), 1);
        talqor_module_const_set(K_BOOL, TAG_BOOL, 0);
        assert_eq!(talqor_module_const_get(K_BOOL), 0);

        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        let s1 = string_ptr("tier2-const-1");
        let s2 = string_ptr("tier2-const-2");
        let xs = talqor_typed_list_with_capacity(TAG_STRING, 1);
        talqor_typed_list_push_ptr(xs, TAG_STRING, s1, 1);

        // Store `s1` into `K_STR`, then drop local `s1` (still held by `K_STR` and `xs`).
        talqor_module_const_set(K_STR, TAG_STRING, s1);
        assert_eq!(unsafe { (*(s1 as *const TalqorString)).ref_count }, 3);
        talqor_arc_release(TAG_STRING, s1);
        assert_eq!(unsafe { (*(s1 as *const TalqorString)).ref_count }, 2);

        // `get` retains +1 before returning.
        let loaded_s1 = talqor_module_const_get(K_STR);
        assert_eq!(loaded_s1, s1);
        assert_eq!(talqor_module_const_get_tag(K_STR), TAG_STRING);
        assert_eq!(unsafe { (*(s1 as *const TalqorString)).ref_count }, 3);
        talqor_arc_release(TAG_STRING, loaded_s1);
        assert_eq!(unsafe { (*(s1 as *const TalqorString)).ref_count }, 2);

        // Self-overwrite retains before releasing old entry.
        talqor_module_const_set(K_STR, TAG_STRING, s1);
        assert_eq!(unsafe { (*(s1 as *const TalqorString)).ref_count }, 2);

        // Overwriting `K_STR` with `s2` releases `s1` (leaving only `xs`'s ref) and retains `s2`.
        talqor_module_const_set(K_STR, TAG_STRING, s2);
        assert_eq!(unsafe { (*(s1 as *const TalqorString)).ref_count }, 1);
        assert_eq!(unsafe { (*(s2 as *const TalqorString)).ref_count }, 2);
        talqor_arc_release(TAG_STRING, s2);
        assert_eq!(unsafe { (*(s2 as *const TalqorString)).ref_count }, 1);

        // Store `xs` into `K_LIST` and release local `xs`.
        talqor_module_const_set(K_LIST, TAG_LIST, xs);
        assert_eq!(unsafe { (*(xs as *const TalqorList)).ref_count }, 2);
        talqor_arc_release(TAG_LIST, xs);
        assert_eq!(unsafe { (*(xs as *const TalqorList)).ref_count }, 1);

        let loaded_xs = talqor_module_const_get(K_LIST);
        assert_eq!(loaded_xs, xs);
        assert_eq!(talqor_module_const_get_tag(K_LIST), TAG_LIST);
        assert_eq!(talqor_list_len(loaded_xs), 1);
        talqor_arc_release(TAG_LIST, loaded_xs);

        // Clearing test keys releases all remaining ARC entries (`s2` and `xs` -> `s1`).
        clear_module_consts_for_test(&[K_INT, K_BOOL, K_STR, K_LIST]);
        assert_eq!(talqor_module_const_get_tag(K_STR), TAG_NONE);
        assert_eq!(talqor_module_const_get(K_STR), 0);
        assert_eq!(talqor_module_const_get_tag(K_LIST), TAG_NONE);
        assert_eq!(talqor_module_const_get(K_LIST), 0);

        let snap = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        assert_eq!(snap.allocation_count, 3);
        assert_eq!(snap.arc_deallocations, 3);
    }

    #[test]
    fn any_call_return_tag_channel_is_zero_alloc_consumes_slots_and_bounds_checks_indices() {
        // Clean any prior state across all 32 parameter slots and return slot.
        for slot in 0..MAX_ANY_ARG_TAG_SLOTS as i64 {
            let _ = talqor_take_any_arg_tag(slot);
        }
        let _ = talqor_take_any_ret_tag();

        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        // Default unpopulated slots return TAG_INT.
        for slot in 0..MAX_ANY_ARG_TAG_SLOTS as i64 {
            assert_eq!(talqor_take_any_arg_tag(slot), TAG_INT);
        }
        assert_eq!(talqor_take_any_ret_tag(), TAG_INT);

        // Set and take across first, middle, and last valid parameter slots plus return slot.
        talqor_set_any_arg_tag(0, TAG_STRING);
        talqor_set_any_arg_tag(15, TAG_FLOAT);
        talqor_set_any_arg_tag(31, TAG_OBJECT);
        talqor_set_any_ret_tag(TAG_LIST);

        // Out-of-bounds parameter slot indices safely no-op and return TAG_INT.
        for bad_slot in [-1, -99, 32, 100, i64::MIN, i64::MAX] {
            talqor_set_any_arg_tag(bad_slot, TAG_DICT);
            assert_eq!(talqor_take_any_arg_tag(bad_slot), TAG_INT);
        }

        // Taking consumes each tag once and resets the slot back to TAG_INT.
        assert_eq!(talqor_take_any_arg_tag(0), TAG_STRING);
        assert_eq!(talqor_take_any_arg_tag(0), TAG_INT);
        assert_eq!(talqor_take_any_arg_tag(15), TAG_FLOAT);
        assert_eq!(talqor_take_any_arg_tag(15), TAG_INT);
        assert_eq!(talqor_take_any_arg_tag(31), TAG_OBJECT);
        assert_eq!(talqor_take_any_arg_tag(31), TAG_INT);
        assert_eq!(talqor_take_any_ret_tag(), TAG_LIST);
        assert_eq!(talqor_take_any_ret_tag(), TAG_INT);

        let snap = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        assert_eq!(snap.allocation_count, 0);
        assert_eq!(snap.allocation_bytes, 0);
        assert_eq!(snap.string_allocations, 0);
    }

    #[test]
    fn weak_control_block_lifecycle_case_a_case_b_obj_slots_closure_and_null_guards() {
        let _ = talqor_gc_collect();
        talqor_clear_exception();

        assert_eq!(TAG_WEAK, 15);
        assert_eq!(SLOT_TAG_WEAK, TAG_WEAK);
        assert!(is_arc_tag(TAG_WEAK));
        assert_eq!(talqor_weak_downgrade(0), 0);
        assert_eq!(talqor_weak_load(0), 0);

        let weak_ty_str = talqor_type_of(TAG_WEAK);
        assert_eq!(clone_string(weak_ty_str), "weak");
        talqor_arc_release(TAG_STRING, weak_ty_str);

        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        // Acyclic class metadata: 1 int slot.
        let scalar_meta: [i64; 5] = [501, 1, META_NO_ARC_SLOTS, 0, TAG_INT];
        let scalar_meta_ptr = scalar_meta.as_ptr() as i64;

        // Case A: Weak reference(s) drop while strong target is still alive.
        let target_a = talqor_obj_alloc_meta(scalar_meta_ptr);
        assert_eq!(
            unsafe { (*(target_a as *const TalqorObjectHeader)).vtable_ptr }
                & HDR_VTABLE_FLAG_HAS_WEAK,
            0
        );
        let w1 = talqor_weak_downgrade(target_a);
        assert_ne!(w1, 0);
        assert_ne!(
            unsafe { (*(target_a as *const TalqorObjectHeader)).vtable_ptr }
                & HDR_VTABLE_FLAG_HAS_WEAK,
            0
        );
        assert_eq!(unsafe { (*(w1 as *const WeakControlBlock)).weak_count }, 1);
        assert_eq!(
            unsafe { (*(w1 as *const WeakControlBlock)).target_ptr },
            target_a
        );

        // Second downgrade reuses the same WeakControlBlock and bumps weak_count.
        let w2 = talqor_weak_downgrade(target_a);
        assert_eq!(w1, w2);
        assert_eq!(unsafe { (*(w1 as *const WeakControlBlock)).weak_count }, 2);

        talqor_arc_retain(TAG_WEAK, w1);
        talqor_arc_retain_n(TAG_WEAK, w1, 2);
        assert_eq!(unsafe { (*(w1 as *const WeakControlBlock)).weak_count }, 5);
        for _ in 0..4 {
            talqor_arc_release(TAG_WEAK, w1);
        }
        assert_eq!(unsafe { (*(w1 as *const WeakControlBlock)).weak_count }, 1);

        // Upgrade-on-load returns +1 owned strong TAG_OBJECT.
        let upgraded = talqor_weak_load(w1);
        assert_eq!(upgraded, target_a);
        assert_eq!(
            unsafe { (*(target_a as *const TalqorObjectHeader)).ref_count },
            2
        );
        talqor_arc_release(TAG_OBJECT, upgraded);
        assert_eq!(
            unsafe { (*(target_a as *const TalqorObjectHeader)).ref_count },
            1
        );

        // Releasing last weak ref immediately frees WeakControlBlock and clears HAS_WEAK on live target_a.
        talqor_arc_release(TAG_WEAK, w1);
        assert_eq!(
            unsafe { (*(target_a as *const TalqorObjectHeader)).vtable_ptr },
            scalar_meta_ptr | HDR_VTABLE_FLAG_ACYCLIC
        );
        assert!(WEAK_TARGETS.with(|m| !m.borrow().contains_key(&(target_a as usize))));
        talqor_arc_release(TAG_OBJECT, target_a);

        // Case B: Strong target drops while weak reference is still alive (+ talqor_obj_clone masking).
        let target_b = talqor_obj_alloc_meta(scalar_meta_ptr);
        talqor_intrinsic_mem_store_i64(target_b, 24, 9876, 1);
        let wb = talqor_weak_downgrade(target_b);
        let cloned_b = talqor_obj_clone(target_b);
        assert_ne!(cloned_b, target_b);
        // Fresh clone must NOT inherit HAS_WEAK or PURPLE low bits, while preserving ACYCLIC.
        assert_eq!(
            unsafe { (*(cloned_b as *const TalqorObjectHeader)).vtable_ptr },
            scalar_meta_ptr | HDR_VTABLE_FLAG_ACYCLIC
        );
        assert_eq!(talqor_intrinsic_mem_load_i64(cloned_b, 24, 1), 9876);
        talqor_arc_release(TAG_OBJECT, cloned_b);

        talqor_arc_release(TAG_OBJECT, target_b);
        assert_eq!(unsafe { (*(wb as *const WeakControlBlock)).target_ptr }, 0);
        assert_eq!(unsafe { (*(wb as *const WeakControlBlock)).weak_count }, 1);
        assert_eq!(talqor_weak_load(wb), 0);
        talqor_arc_release(TAG_WEAK, wb);

        // Object weak slot (`SLOT_TAG_WEAK`), self-overwrite, closure capture, and task spill slot.
        let child_meta: [i64; 6] = [502, 2, 0, 0, SLOT_TAG_WEAK, TAG_INT];
        let child_meta_ptr = child_meta.as_ptr() as i64;
        let parent = talqor_obj_alloc_meta(scalar_meta_ptr);
        let child = talqor_obj_alloc_meta(child_meta_ptr);

        assert_eq!(talqor_obj_load_weak(child, 24, 1), 0);
        talqor_obj_store_weak(child, 24, parent, 1);
        // Self-overwrite `child.parent = parent` must safely downgrade before releasing old cb.
        talqor_obj_store_weak(child, 24, parent, 1);
        let loaded_parent = talqor_obj_load_weak(child, 24, 1);
        assert_eq!(loaded_parent, parent);
        assert_eq!(
            unsafe { (*(parent as *const TalqorObjectHeader)).ref_count },
            2
        );
        talqor_arc_release(TAG_OBJECT, loaded_parent);

        // Capture weak handle in TalqorClosure and spill in TalqorTask.
        let raw_cb = talqor_intrinsic_mem_load_i64(child, 24, 1);
        let closure = talqor_closure_new(0, 1);
        talqor_closure_set_env(closure, 0, raw_cb);
        talqor_closure_set_env_tag(closure, 0, TAG_WEAK);
        let task = talqor_task_new_with_ptrs(0, 0, 0, 1);
        talqor_task_set_local_ptr(task, 0, TAG_WEAK, raw_cb);
        assert_eq!(
            unsafe { (*(raw_cb as *const WeakControlBlock)).weak_count },
            3
        );

        let env_cb = talqor_closure_get_env(closure, 0);
        assert_eq!(env_cb, raw_cb);
        let env_upgraded = talqor_weak_load(env_cb);
        assert_eq!(env_upgraded, parent);
        talqor_arc_release(TAG_OBJECT, env_upgraded);
        talqor_arc_release(TAG_WEAK, env_cb);

        // Drop strong parent first: child slot, closure capture, and task slot all observe invalidated 0.
        talqor_arc_release(TAG_OBJECT, parent);
        assert_eq!(talqor_obj_load_weak(child, 24, 1), 0);
        assert_eq!(talqor_weak_load(talqor_task_get_local_ptr(task, 0)), 0);

        // Releasing child, closure, and task releases all remaining TAG_WEAK handles and frees cb.
        talqor_arc_release(TAG_OBJECT, child);
        talqor_arc_release(TAG_CLOSURE, closure);
        talqor_arc_release(TAG_TASK, task);

        let snap = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        drop(_guard);

        assert_eq!(snap.allocation_count, snap.arc_deallocations, "{snap:?}");
        assert_eq!(
            snap.arc_release_calls,
            snap.arc_retain_calls + snap.arc_deallocations,
            "{snap:?}"
        );

        // Null receiver guards on talqor_obj_load_weak / talqor_obj_store_weak.
        assert_eq!(talqor_obj_load_weak(0, 24, 0), 0);
        assert_eq!(talqor_has_exception(), 0);
        talqor_obj_store_weak(0, 24, 0, 0);
        assert_eq!(talqor_has_exception(), 0);

        assert_eq!(talqor_obj_load_weak(0, 24, 1), 0);
        assert_eq!(talqor_has_exception(), 1);
        let exc1 = talqor_get_exception();
        assert_eq!(clone_string(exc1), "null object dereference");
        talqor_arc_release(TAG_STRING, exc1);
        talqor_clear_exception();

        talqor_obj_store_weak(0, 24, 0, 1);
        assert_eq!(talqor_has_exception(), 1);
        let exc2 = talqor_get_exception();
        assert_eq!(clone_string(exc2), "null object dereference");
        talqor_arc_release(TAG_STRING, exc2);
        talqor_clear_exception();
    }

    #[test]
    fn gc_collect_reclaims_self_two_node_and_three_node_object_cycles_and_rescues_anchored_cycles()
    {
        let _ = talqor_gc_collect();

        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        // 0. Acyclic scalar class and scalar list[int] NEVER buffer into PURPLE_ROOTS on 2 -> 1 decrement.
        let acyclic_meta: [i64; 5] = [601, 1, META_NO_ARC_SLOTS, 0, TAG_INT];
        let acyclic_obj = talqor_obj_alloc_meta(acyclic_meta.as_ptr() as i64);
        talqor_arc_retain(TAG_OBJECT, acyclic_obj);
        talqor_arc_release(TAG_OBJECT, acyclic_obj);
        assert_eq!(PURPLE_COUNT.with(Cell::get), 0);
        assert_eq!(
            unsafe { (*(acyclic_obj as *const TalqorObjectHeader)).vtable_ptr }
                & HDR_VTABLE_FLAG_PURPLE,
            0
        );
        talqor_arc_release(TAG_OBJECT, acyclic_obj);

        let scalar_ints = talqor_typed_list_with_capacity(TAG_INT, 2);
        talqor_typed_list_push_i64(scalar_ints, 42);
        talqor_arc_retain(TAG_LIST, scalar_ints);
        talqor_arc_release(TAG_LIST, scalar_ints);
        assert_eq!(PURPLE_COUNT.with(Cell::get), 0);
        assert!(!unsafe { (*(scalar_ints as *const TalqorList)).is_gc_buffered() });
        talqor_arc_release(TAG_LIST, scalar_ints);

        // Cycle-capable Node metadata: 2 strong TAG_OBJECT slots.
        let node_meta: [i64; 6] = [602, 2, META_MAY_CYCLE, 0, TAG_OBJECT, TAG_OBJECT];
        let node_meta_ptr = node_meta.as_ptr() as i64;

        // 1. Self-loop (`s -> s`).
        let self_node = talqor_obj_alloc_meta(node_meta_ptr);
        talqor_intrinsic_obj_store_ptr(self_node, 24, TAG_OBJECT, self_node, 1, 1);
        talqor_arc_release(TAG_OBJECT, self_node);
        assert_eq!(PURPLE_COUNT.with(Cell::get), 1);
        assert_eq!(talqor_gc_collect(), 1);
        assert_eq!(PURPLE_COUNT.with(Cell::get), 0);

        // 2. 2-node mutual cycle with parallel edges (`a.left = b; a.right = b; b.left = a`).
        let a = talqor_obj_alloc_meta(node_meta_ptr);
        let b = talqor_obj_alloc_meta(node_meta_ptr);
        talqor_intrinsic_obj_store_ptr(a, 24, TAG_OBJECT, b, 1, 1);
        talqor_intrinsic_obj_store_ptr(a, 32, TAG_OBJECT, b, 1, 1);
        talqor_intrinsic_obj_store_ptr(b, 24, TAG_OBJECT, a, 1, 1);
        talqor_arc_release(TAG_OBJECT, a);
        talqor_arc_release(TAG_OBJECT, b);
        assert_eq!(talqor_gc_collect(), 2);

        // 3. 3-node cycle (`n1 -> n2 -> n3 -> n1`).
        let n1 = talqor_obj_alloc_meta(node_meta_ptr);
        let n2 = talqor_obj_alloc_meta(node_meta_ptr);
        let n3 = talqor_obj_alloc_meta(node_meta_ptr);
        talqor_intrinsic_obj_store_ptr(n1, 24, TAG_OBJECT, n2, 1, 1);
        talqor_intrinsic_obj_store_ptr(n2, 24, TAG_OBJECT, n3, 1, 1);
        talqor_intrinsic_obj_store_ptr(n3, 24, TAG_OBJECT, n1, 1, 1);
        talqor_arc_release(TAG_OBJECT, n1);
        talqor_arc_release(TAG_OBJECT, n2);
        talqor_arc_release(TAG_OBJECT, n3);
        assert_eq!(talqor_gc_collect(), 3);

        // 4. Externally anchored cycle (`anchor -> c1 <-> c2`): rescued black while anchor lives,
        // then collected after external strong reference is released.
        let c1 = talqor_obj_alloc_meta(node_meta_ptr);
        let c2 = talqor_obj_alloc_meta(node_meta_ptr);
        talqor_intrinsic_obj_store_ptr(c1, 24, TAG_OBJECT, c2, 1, 1);
        talqor_intrinsic_obj_store_ptr(c2, 24, TAG_OBJECT, c1, 1, 1);
        // Drop local c2 (`c2.ref_count: 2 -> 1`, buffered purple), but keep local c1 (`c1.ref_count == 2`).
        talqor_arc_release(TAG_OBJECT, c2);
        assert_eq!(PURPLE_COUNT.with(Cell::get), 1);
        assert_eq!(talqor_gc_collect(), 0);
        assert_eq!(unsafe { (*(c1 as *const TalqorObjectHeader)).ref_count }, 2);
        assert_eq!(unsafe { (*(c2 as *const TalqorObjectHeader)).ref_count }, 1);
        assert_eq!(talqor_intrinsic_mem_load_i64(c1, 24, 1), c2);
        assert_eq!(talqor_intrinsic_mem_load_i64(c2, 24, 1), c1);

        // Now drop external anchor c1 (`c1.ref_count: 2 -> 1`, re-buffering c1 as purple).
        talqor_arc_release(TAG_OBJECT, c1);
        assert_eq!(talqor_gc_collect(), 2);

        let snap = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        assert_eq!(snap.allocation_count, 10, "{snap:?}");
        assert_eq!(snap.arc_deallocations, 10, "{snap:?}");
    }

    #[test]
    fn gc_collect_handles_weak_back_edges_external_strings_scalar_lists_and_live_black_neighbors() {
        let _ = talqor_gc_collect();

        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        // 6-slot mixed Node metadata:
        // slot 0 (+24): strong TAG_OBJECT (`next`)
        // slot 1 (+32): weak SLOT_TAG_WEAK (`weak_peer`)
        // slot 2 (+40): strong TAG_STRING (`label`)
        // slot 3 (+48): strong TAG_LIST (`nums`)
        // slots 4..5 (+56, +64): DynamicAny (`SLOT_TAG_DYNAMIC_PAYLOAD`, `SLOT_TAG_DYNAMIC_TAG`)
        let mixed_meta: [i64; 10] = [
            603,
            6,
            META_MAY_CYCLE,
            0,
            TAG_OBJECT,
            SLOT_TAG_WEAK,
            TAG_STRING,
            TAG_LIST,
            SLOT_TAG_DYNAMIC_PAYLOAD,
            SLOT_TAG_DYNAMIC_TAG,
        ];
        let mixed_meta_ptr = mixed_meta.as_ptr() as i64;

        let a = talqor_obj_alloc_meta(mixed_meta_ptr);
        let b = talqor_obj_alloc_meta(mixed_meta_ptr);
        let live_x = talqor_obj_alloc_meta(mixed_meta_ptr);

        // External weak observer watching white node `a`, plus internal weak back-edge `b.weak_peer = a`
        // and weak edge `a.weak_peer = live_x`.
        let ext_weak_a = talqor_weak_downgrade(a);
        talqor_obj_store_weak(b, 32, a, 1);
        talqor_obj_store_weak(a, 32, live_x, 1);

        // Form strong cycle `a <-> b`.
        talqor_intrinsic_obj_store_ptr(a, 24, TAG_OBJECT, b, 1, 1);
        talqor_intrinsic_obj_store_ptr(b, 24, TAG_OBJECT, a, 1, 1);

        // Attach external TalqorString, scalar list[int], and live black neighbor `live_x` via DynamicAny.
        let s_a = string_ptr("cycle-owned-str");
        talqor_intrinsic_obj_store_ptr(a, 40, TAG_STRING, s_a, 0, 1);

        let ints_b = talqor_typed_list_with_capacity(TAG_INT, 3);
        talqor_typed_list_push_i64(ints_b, 100);
        talqor_typed_list_push_i64(ints_b, 200);
        talqor_intrinsic_obj_store_ptr(b, 48, TAG_LIST, ints_b, 0, 1);

        // Store `live_x` in `a`'s DynamicAny slot (+56/+64) with +1 retain, and a string in `b`'s DynamicAny.
        talqor_arc_retain(TAG_OBJECT, live_x);
        talqor_intrinsic_mem_store_i64(a, 56, live_x, 1);
        talqor_intrinsic_mem_store_i64(a, 64, TAG_OBJECT, 1);

        let s_any = string_ptr("cycle-dynamic-any-str");
        talqor_intrinsic_mem_store_i64(b, 56, s_any, 1);
        talqor_intrinsic_mem_store_i64(b, 64, TAG_STRING, 1);

        assert_eq!(
            unsafe { (*(live_x as *const TalqorObjectHeader)).ref_count },
            2
        );

        // Drop external strong refs to `a` and `b` while keeping `live_x` and `ext_weak_a`.
        talqor_arc_release(TAG_OBJECT, a);
        talqor_arc_release(TAG_OBJECT, b);

        // Also test that weak references alone do NOT keep an acyclic object alive or prevent cycle collection,
        // and that `weak` edges are NOT counted as strong edges when `live_x` holds weak ref to `b`!
        assert_eq!(talqor_gc_collect(), 2);

        // White node `a`'s WeakControlBlock was invalidated to 0!
        assert_eq!(talqor_weak_load(ext_weak_a), 0);
        assert_eq!(
            unsafe { (*(ext_weak_a as *const WeakControlBlock)).target_ptr },
            0
        );

        // `live_x` survived with decremented strong ref_count == 1, and its weak control block was cleaned up
        // when `a`'s weak slot released the only weak reference to `live_x`!
        assert_eq!(
            unsafe { (*(live_x as *const TalqorObjectHeader)).ref_count },
            1
        );
        assert_eq!(
            unsafe { (*(live_x as *const TalqorObjectHeader)).vtable_ptr }
                & HDR_VTABLE_FLAG_HAS_WEAK,
            0
        );

        // Release remaining external handles (`live_x` and `ext_weak_a`).
        talqor_arc_release(TAG_OBJECT, live_x);
        talqor_arc_release(TAG_WEAK, ext_weak_a);
        assert_eq!(talqor_gc_collect(), 0);

        let snap = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        assert_eq!(snap.allocation_count, snap.arc_deallocations, "{snap:?}");
    }

    #[test]
    fn gc_collect_reclaims_list_dict_tuple_and_closure_cycles() {
        let _ = talqor_gc_collect();

        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        // 1. Dynamic TalqorList self-cycle (`self_list[0] = self_list`).
        let self_list = talqor_list_new();
        talqor_list_push(self_list, TAG_LIST, self_list);
        assert!(is_live_list_ptr(self_list));
        talqor_arc_release(TAG_LIST, self_list);

        // 2. TalqorList <-> TalqorDict mutual cycle (`list -> dict -> list`) with extra string payload.
        let cyc_list = talqor_typed_list_with_capacity(TAG_DICT, 1);
        let cyc_dict = talqor_dict_new();
        let key_back = string_ptr("back");
        let key_msg = string_ptr("msg");
        let val_msg = string_ptr("dict-payload");
        talqor_typed_list_push_ptr(cyc_list, TAG_DICT, cyc_dict, 1);
        talqor_dict_set(cyc_dict, key_back, TAG_LIST, cyc_list);
        talqor_dict_set(cyc_dict, key_msg, TAG_STRING, val_msg);
        talqor_arc_release(TAG_STRING, key_back);
        talqor_arc_release(TAG_STRING, key_msg);
        talqor_arc_release(TAG_STRING, val_msg);
        talqor_arc_release(TAG_LIST, cyc_list);
        talqor_arc_release(TAG_DICT, cyc_dict);

        // 3. TalqorTuple <-> TalqorClosure mutual cycle (`tup[0] = closure`, `closure.captures[0] = tup`).
        let cyc_tup = talqor_tuple_new(1);
        let cyc_closure = talqor_closure_new(0, 1);
        talqor_tuple_set(cyc_tup, 0, TAG_CLOSURE, cyc_closure);
        talqor_closure_set_env(cyc_closure, 0, cyc_tup);
        talqor_closure_set_env_tag(cyc_closure, 0, TAG_TUPLE);
        talqor_arc_release(TAG_TUPLE, cyc_tup);
        talqor_arc_release(TAG_CLOSURE, cyc_closure);

        assert_eq!(talqor_gc_collect(), 5);
        assert!(!is_live_list_ptr(self_list));
        assert!(!is_live_list_ptr(cyc_list));

        let snap = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        assert_eq!(snap.allocation_count, snap.arc_deallocations, "{snap:?}");
    }

    #[test]
    fn gc_automatic_threshold_bounds_cyclic_garbage_without_explicit_collect() {
        let _ = talqor_gc_collect();

        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        let pair_meta: [i64; 5] = [604, 1, META_MAY_CYCLE, 0, TAG_OBJECT];
        let pair_meta_ptr = pair_meta.as_ptr() as i64;

        // Drop 5,000 2-node cyclic pairs (10,000 allocations) without calling talqor_gc_collect().
        for _ in 0..5_000 {
            let left = talqor_obj_alloc_meta(pair_meta_ptr);
            let right = talqor_obj_alloc_meta(pair_meta_ptr);
            talqor_intrinsic_obj_store_ptr(left, 24, TAG_OBJECT, right, 1, 1);
            talqor_intrinsic_obj_store_ptr(right, 24, TAG_OBJECT, left, 1, 1);
            talqor_arc_release(TAG_OBJECT, left);
            talqor_arc_release(TAG_OBJECT, right);
        }

        let mid_snap = runtime_counters_snapshot();
        assert_eq!(mid_snap.allocation_count, 10_000, "{mid_snap:?}");
        // Threshold (4,096 purple roots = 2,048 pairs) must have fired automatically twice (8,192 freed),
        // keeping uncollected purple roots strictly below GC_PURPLE_THRESHOLD!
        assert!(
            mid_snap.arc_deallocations >= (GC_PURPLE_THRESHOLD * 2) as u64,
            "expected automatic threshold GC during arc_release: {mid_snap:?}"
        );
        assert!(PURPLE_COUNT.with(Cell::get) < GC_PURPLE_THRESHOLD);

        // Final explicit collection reclaims the tail below threshold for 0 leak delta.
        let tail_collected = talqor_gc_collect();
        assert!(tail_collected > 0);
        assert_eq!(PURPLE_COUNT.with(Cell::get), 0);

        let final_snap = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        assert_eq!(final_snap.allocation_count, 10_000, "{final_snap:?}");
        assert_eq!(final_snap.arc_deallocations, 10_000, "{final_snap:?}");
    }

    #[test]
    fn hdr_vtable_acyclic_and_fast_dec_mask_flags_initialize_and_clone_cleanly() {
        assert_eq!(HDR_VTABLE_FLAG_PURPLE, 1);
        assert_eq!(HDR_VTABLE_FLAG_HAS_WEAK, 2);
        assert_eq!(HDR_VTABLE_FLAG_ACYCLIC, 4);
        assert_eq!(HDR_VTABLE_FAST_DEC_MASK, 5);
        assert_eq!(HDR_VTABLE_PTR_MASK, !7);

        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        // 1. Acyclic class & struct metadata set HDR_VTABLE_FLAG_ACYCLIC at allocation.
        let acyc_meta: [i64; 5] = [610, 1, META_NO_ARC_SLOTS, 0, TAG_INT];
        let acyc_meta_ptr = acyc_meta.as_ptr() as i64;
        let acyc_obj = talqor_obj_alloc_meta(acyc_meta_ptr);
        assert_eq!(
            unsafe { (*(acyc_obj as *const TalqorObjectHeader)).vtable_ptr },
            acyc_meta_ptr | HDR_VTABLE_FLAG_ACYCLIC
        );

        // Fallback slow-path marks HDR_VTABLE_FLAG_ACYCLIC if low bit was absent, without purple buffering.
        unsafe {
            (*(acyc_obj as *mut TalqorObjectHeader)).vtable_ptr = acyc_meta_ptr;
        }
        talqor_arc_retain(TAG_OBJECT, acyc_obj);
        talqor_arc_release(TAG_OBJECT, acyc_obj);
        assert_eq!(PURPLE_COUNT.with(Cell::get), 0);
        assert_eq!(
            unsafe { (*(acyc_obj as *const TalqorObjectHeader)).vtable_ptr },
            acyc_meta_ptr | HDR_VTABLE_FLAG_ACYCLIC
        );
        talqor_arc_release(TAG_OBJECT, acyc_obj);

        let acyc_struct_meta: [i64; 5] = [611, 1, META_IS_STRUCTURE | META_NO_ARC_SLOTS, 0, TAG_INT];
        let acyc_struct_meta_ptr = acyc_struct_meta.as_ptr() as i64;
        let stack_word: [i64; 1] = [77];
        let boxed_struct = talqor_struct_box_meta(stack_word.as_ptr() as i64, acyc_struct_meta_ptr);
        assert_eq!(
            unsafe { (*(boxed_struct as *const TalqorObjectHeader)).vtable_ptr },
            acyc_struct_meta_ptr | HDR_VTABLE_FLAG_ACYCLIC
        );
        talqor_arc_release(TAG_OBJECT, boxed_struct);

        // 2. Dynamic-tagged (`talqor_obj_new` / `talqor_struct_new`) and `META_MAY_CYCLE` omit ACYCLIC.
        let dyn_obj = talqor_obj_new(612, 1);
        assert_eq!(
            unsafe { (*(dyn_obj as *const TalqorObjectHeader)).vtable_ptr }
                & (HDR_VTABLE_FLAG_ACYCLIC | HDR_VTABLE_FLAG_PURPLE | HDR_VTABLE_FLAG_HAS_WEAK),
            0
        );
        talqor_arc_release(TAG_OBJECT, dyn_obj);

        let cyc_meta: [i64; 5] = [613, 1, META_MAY_CYCLE, 0, TAG_OBJECT];
        let cyc_meta_ptr = cyc_meta.as_ptr() as i64;
        let cyc_src = talqor_obj_alloc_meta(cyc_meta_ptr);
        assert_eq!(
            unsafe { (*(cyc_src as *const TalqorObjectHeader)).vtable_ptr },
            cyc_meta_ptr
        );

        // Put BOTH PURPLE and HAS_WEAK onto `cyc_src`, then clone: clone must have clean `cyc_meta_ptr`.
        talqor_arc_retain(TAG_OBJECT, cyc_src);
        talqor_arc_release(TAG_OBJECT, cyc_src);
        let weak_cyc = talqor_weak_downgrade(cyc_src);
        assert_eq!(
            unsafe { (*(cyc_src as *const TalqorObjectHeader)).vtable_ptr },
            cyc_meta_ptr | HDR_VTABLE_FLAG_PURPLE | HDR_VTABLE_FLAG_HAS_WEAK
        );
        let cyc_clone = talqor_obj_clone(cyc_src);
        assert_eq!(
            unsafe { (*(cyc_clone as *const TalqorObjectHeader)).vtable_ptr },
            cyc_meta_ptr
        );
        talqor_arc_release(TAG_OBJECT, cyc_clone);
        talqor_arc_release(TAG_OBJECT, cyc_src);
        talqor_arc_release(TAG_WEAK, weak_cyc);
        assert_eq!(PURPLE_COUNT.with(Cell::get), 0);

        let snap = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        assert_eq!(snap.allocation_count, snap.arc_deallocations, "{snap:?}");
    }

    #[test]
    fn gc_collect_reclaims_object_iterator_list_cycles_and_rescues_anchored_iterators() {
        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        let holder_meta: [i64; 5] = [614, 1, META_MAY_CYCLE, 0, TAG_ITERATOR];
        let holder_meta_ptr = holder_meta.as_ptr() as i64;

        // 1. Full 3-node cycle `Holder -> TalqorIterator -> TalqorList -> Holder` (+ external string in list).
        let holder = talqor_obj_alloc_meta(holder_meta_ptr);
        let list = talqor_list_new();
        talqor_list_push(list, TAG_OBJECT, holder);
        let payload = string_ptr("iterator-bridged-cycle");
        talqor_list_push(list, TAG_STRING, payload);
        talqor_arc_release(TAG_STRING, payload);

        talqor_arc_retain(TAG_LIST, list);
        let iter = talqor_iter_from_list(list);
        talqor_intrinsic_obj_store_ptr(holder, 24, TAG_ITERATOR, iter, 1, 1);

        talqor_arc_release(TAG_OBJECT, holder);
        talqor_arc_release(TAG_ITERATOR, iter);
        talqor_arc_release(TAG_LIST, list);

        assert_eq!(talqor_gc_collect(), 3);
        assert!(!is_live_list_ptr(list));
        assert_eq!(PURPLE_COUNT.with(Cell::get), 0);

        // 2. Anchored `Holder -> TalqorIterator -> TalqorList -> Holder` rescued black while iterator lives,
        // then collected when `(TAG_ITERATOR, iter2)` is the SOLE purple root!
        let holder2 = talqor_obj_alloc_meta(holder_meta_ptr);
        let list2 = talqor_typed_list_with_capacity(TAG_OBJECT, 1);
        talqor_typed_list_push_ptr(list2, TAG_OBJECT, holder2, 0);
        let iter2 = talqor_iter_from_list(list2);
        talqor_intrinsic_obj_store_ptr(holder2, 24, TAG_ITERATOR, iter2, 1, 1);

        // Buffer `iter2` while still externally anchored (`rc: 3 -> 2`): cycle must be rescued black.
        talqor_arc_retain(TAG_ITERATOR, iter2);
        talqor_arc_release(TAG_ITERATOR, iter2);
        assert_ne!(
            unsafe { (*(iter2 as *const TalqorIterator)).gc_flags & GC_FLAG_BUFFERED },
            0
        );
        assert_eq!(talqor_gc_collect(), 0);
        assert_eq!(
            unsafe { (*(iter2 as *const TalqorIterator)).gc_flags & GC_FLAG_BUFFERED },
            0
        );

        assert_eq!(talqor_iter_has_next(iter2), 1);
        let yielded = talqor_iter_next_data(iter2);
        assert_eq!(yielded, holder2);
        talqor_arc_release(TAG_OBJECT, yielded);
        assert_eq!(talqor_gc_collect(), 0);
        assert_eq!(PURPLE_COUNT.with(Cell::get), 0);

        // Drop final external ref on `iter2` (`rc: 2 -> 1`): ONLY `(TAG_ITERATOR, iter2)` is buffered purple!
        talqor_arc_release(TAG_ITERATOR, iter2);
        assert_eq!(PURPLE_COUNT.with(Cell::get), 1);
        assert_eq!(talqor_gc_collect(), 3);
        assert!(!is_live_list_ptr(list2));
        assert_eq!(PURPLE_COUNT.with(Cell::get), 0);

        // 3. White `Holder` self-cycle owning a `TalqorIterator` over an acyclic `list[int]` range:
        // `unlink_white_node_slots` releases the external backing `list[int]` cleanly.
        let holder3_meta: [i64; 6] = [615, 2, META_MAY_CYCLE, 0, TAG_OBJECT, TAG_ITERATOR];
        let holder3 = talqor_obj_alloc_meta(holder3_meta.as_ptr() as i64);
        let range_iter = talqor_iter_from_range(0, 3, 1);
        let range_list = unsafe { (*(range_iter as *const TalqorIterator)).list_ptr };
        assert!(is_live_list_ptr(range_list));
        talqor_intrinsic_obj_store_ptr(holder3, 24, TAG_OBJECT, holder3, 1, 1);
        talqor_intrinsic_obj_store_ptr(holder3, 32, TAG_ITERATOR, range_iter, 0, 1);
        talqor_arc_release(TAG_OBJECT, holder3);

        assert_eq!(talqor_gc_collect(), 2);
        assert!(!is_live_list_ptr(range_list));

        let snap = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        assert_eq!(snap.allocation_count, snap.arc_deallocations, "{snap:?}");
    }

    #[test]
    fn runtime_counters_reset_drains_uncollected_garbage_cycles_before_zeroing_counters() {
        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        let pair_meta: [i64; 5] = [616, 1, META_MAY_CYCLE, 0, TAG_OBJECT];
        let pair_meta_ptr = pair_meta.as_ptr() as i64;
        let a = talqor_obj_alloc_meta(pair_meta_ptr);
        let b = talqor_obj_alloc_meta(pair_meta_ptr);
        talqor_intrinsic_obj_store_ptr(a, 24, TAG_OBJECT, b, 1, 1);
        talqor_intrinsic_obj_store_ptr(b, 24, TAG_OBJECT, a, 1, 1);
        talqor_arc_release(TAG_OBJECT, a);
        talqor_arc_release(TAG_OBJECT, b);
        assert_eq!(PURPLE_COUNT.with(Cell::get), 2);

        // Resetting counters must first collect the pending garbage cycle and then zero all counters.
        runtime_counters_reset();
        assert_eq!(PURPLE_COUNT.with(Cell::get), 0);
        let snap = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        assert_eq!(snap, RuntimeCounters::default(), "{snap:?}");
    }

    struct TestRuntimeConfigGuard {
        prev: (i64, i64, i64),
        prev_sscc: (bool, bool),
        prev_sscc_ext: (bool, i64),
        prev_sscc_sched: (i64, u64, bool),
    }

    impl TestRuntimeConfigGuard {
        fn set(cc: i64, alloc: i64, compact: i64) -> Self {
            let prev = runtime_get_config();
            let prev_sscc = runtime_get_sscc_config();
            let prev_sscc_ext = runtime_get_sscc_ext_config();
            let prev_sscc_sched = runtime_get_sscc_schedule_config();
            talqor_rt_configure(cc, alloc, compact);
            talqor_rt_configure_sscc(0, 0);
            talqor_rt_configure_sscc_ext(0, GC_ADJ_CSR);
            talqor_rt_configure_sscc_schedule(SSCC_MAJOR_BUDGET_COUPLED, 0, 0);
            talqor_rt_configure_gc_budget(0, 0, SSCC_CASCADE_DIRTY_SEED);
            Self {
                prev,
                prev_sscc,
                prev_sscc_ext,
                prev_sscc_sched,
            }
        }
    }

    impl Drop for TestRuntimeConfigGuard {
        fn drop(&mut self) {
            gc_round_log_disable();
            let _ = talqor_gc_collect();
            talqor_rt_configure(self.prev.0, self.prev.1, self.prev.2);
            talqor_rt_configure_sscc(i64::from(self.prev_sscc.0), i64::from(self.prev_sscc.1));
            talqor_rt_configure_sscc_ext(i64::from(self.prev_sscc_ext.0), self.prev_sscc_ext.1);
            talqor_rt_configure_sscc_schedule(
                self.prev_sscc_sched.0,
                self.prev_sscc_sched.1.min(i64::MAX as u64) as i64,
                i64::from(self.prev_sscc_sched.2),
            );
            talqor_rt_configure_gc_budget(0, 0, SSCC_CASCADE_DIRTY_SEED);
            runtime_counters_set_enabled(false);
        }
    }

    #[test]
    fn monotonic_now_ns_is_non_decreasing_and_advances() {
        let t0 = talqor_time_now_ns();
        let t1 = talqor_time_now_ns();
        assert!(t0 >= 0);
        assert!(t1 >= t0);
        talqor_time_sleep_ms(2);
        let t2 = talqor_time_now_ns();
        assert!(t2 > t1, "expected monotonic clock to advance: t1={t1}, t2={t2}");
        assert!(t2 - t1 >= 500_000, "expected >=0.5ms elapsed, got {}ns", t2 - t1);
    }

    #[test]
    fn compact_list_inline_growth_tag_materialization_and_ablation_toggle() {
        let _lock = runtime_counter_test_lock();
        let _cfg = TestRuntimeConfigGuard::set(
            CYCLE_COLLECTOR_BR_FIXED,
            ALLOCATOR_SLAB,
            COMPACT_LIST_ON,
        );
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        // 1. Empty list: 56 B header only, non-null dangling data_ptr, cap == 0.
        let empty = talqor_list_new();
        {
            let raw = unsafe { &*(empty as *const TalqorList) };
            assert_eq!(raw.cap, 0);
            assert!(!raw.data_ptr.is_null());
            assert!(!raw.is_inline_buf());
            assert_eq!(raw.header_alloc_bytes as usize, TALQOR_LIST_HEADER_BYTES);
            assert!((raw.flags & LIST_FLAG_ACYCLIC) == 0);
        }
        talqor_list_push(empty, TAG_INT, 11);
        assert_eq!(talqor_list_get_data(empty, 0), 11);
        talqor_arc_release(TAG_LIST, empty);

        // 2. `[none; 4]` (Storage pattern): single inline allocation of 56 + 32 = 88 B.
        let arr = talqor_list_fill_dynamic(TAG_NONE, 0, 4);
        {
            let raw = unsafe { &*(arr as *const TalqorList) };
            assert!(raw.is_inline_buf());
            assert!(!raw.has_tags());
            assert_eq!(raw.header_alloc_bytes, 56 + 4 * 8);
            assert!((raw.flags & LIST_FLAG_ACYCLIC) == 0);
        }
        // Grow past inline capacity -> transitions cleanly to out-of-line buffer while preserving header_alloc_bytes.
        let s_hi = string_ptr("hi");
        talqor_list_push(arr, TAG_STRING, s_hi);
        talqor_list_push(arr, TAG_INT, 99);
        {
            let raw = unsafe { &*(arr as *const TalqorList) };
            assert!(!raw.is_inline_buf());
            assert!(raw.has_tags());
            assert_eq!(raw.header_alloc_bytes, 56 + 4 * 8);
            assert_eq!(raw.len, 6);
            assert!(raw.cap >= 6);
        }
        assert_eq!(talqor_list_get_tag(arr, 4), TAG_STRING);
        assert_eq!(talqor_list_get_tag(arr, 5), TAG_INT);
        assert_eq!(talqor_list_get_data(arr, 5), 99);
        talqor_arc_release(TAG_STRING, s_hi);
        talqor_arc_release(TAG_LIST, arr);

        // 3. Statically typed scalar & string lists set LIST_FLAG_ACYCLIC; list[Object] does not.
        let ints = talqor_typed_list_with_capacity(TAG_INT, 4);
        let strs = talqor_typed_list_with_capacity(TAG_STRING, 4);
        let objs = talqor_typed_list_with_capacity(TAG_OBJECT, 4);
        unsafe {
            assert_ne!((*(ints as *const TalqorList)).flags & LIST_FLAG_ACYCLIC, 0);
            assert_ne!((*(strs as *const TalqorList)).flags & LIST_FLAG_ACYCLIC, 0);
            assert_eq!((*(objs as *const TalqorList)).flags & LIST_FLAG_ACYCLIC, 0);
        }
        talqor_arc_release(TAG_LIST, ints);
        talqor_arc_release(TAG_LIST, strs);
        talqor_arc_release(TAG_LIST, objs);

        // 4. Ablation toggle COMPACT_LIST_OFF disables inline payload.
        talqor_rt_configure(CYCLE_COLLECTOR_BR_FIXED, ALLOCATOR_SYSTEM, COMPACT_LIST_OFF);
        let legacy = talqor_list_fill_dynamic(TAG_NONE, 0, 4);
        {
            let raw = unsafe { &*(legacy as *const TalqorList) };
            assert!(!raw.is_inline_buf());
            assert_eq!(raw.header_alloc_bytes as usize, TALQOR_LIST_HEADER_BYTES);
            assert_eq!(raw.flags & (LIST_FLAG_HDR_SLAB | LIST_FLAG_BUF_SLAB), 0);
        }
        talqor_arc_release(TAG_LIST, legacy);

        let snap = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        assert_eq!(snap.allocation_count, snap.arc_deallocations, "{snap:?}");
    }

    #[test]
    fn slab_allocator_zeroes_recycled_slots_handles_mixed_mode_and_bounds_idle_rss() {
        let _lock = runtime_counter_test_lock();
        let _cfg = TestRuntimeConfigGuard::set(
            CYCLE_COLLECTOR_BR_FIXED,
            ALLOCATOR_SLAB,
            COMPACT_LIST_ON,
        );
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        // 1. Recycled slot zeroing across size classes.
        let meta_4: [i64; 8] = [701, 4, META_NO_ARC_SLOTS, 0, TAG_INT, TAG_INT, TAG_INT, TAG_INT];
        let meta_4_ptr = meta_4.as_ptr() as i64;
        let first = talqor_obj_alloc_meta(meta_4_ptr);
        for slot in 0..4 {
            talqor_intrinsic_mem_store_i64(first, 24 + slot * 8, 0x1234_5678_9ABC_DEF0_u64 as i64, 1);
        }
        talqor_arc_release(TAG_OBJECT, first);

        let recycled = talqor_obj_alloc_meta(meta_4_ptr);
        assert_eq!(recycled, first, "expected LIFO slab slot reuse");
        for slot in 0..4 {
            assert_eq!(
                talqor_intrinsic_mem_load_i64(recycled, 24 + slot * 8, 1),
                0,
                "recycled slab slot {} must be zero-initialized",
                slot
            );
        }
        talqor_arc_release(TAG_OBJECT, recycled);

        // 2. Mixed-mode provenance: allocate in slab, switch to system, allocate in system,
        // form a cycle spanning both, and reclaim via GC + ARC without mismatched dealloc.
        let cyc_meta: [i64; 5] = [702, 1, META_MAY_CYCLE, 0, TAG_OBJECT];
        let cyc_meta_ptr = cyc_meta.as_ptr() as i64;
        let slab_obj = talqor_obj_alloc_meta(cyc_meta_ptr);
        talqor_rt_configure(CYCLE_COLLECTOR_BR_FIXED, ALLOCATOR_SYSTEM, COMPACT_LIST_ON);
        let sys_obj = talqor_obj_alloc_meta(cyc_meta_ptr);
        talqor_intrinsic_obj_store_ptr(slab_obj, 24, TAG_OBJECT, sys_obj, 1, 1);
        talqor_intrinsic_obj_store_ptr(sys_obj, 24, TAG_OBJECT, slab_obj, 1, 1);
        talqor_rt_configure(CYCLE_COLLECTOR_BR_FIXED, ALLOCATOR_SLAB, COMPACT_LIST_ON);
        talqor_arc_release(TAG_OBJECT, slab_obj);
        talqor_arc_release(TAG_OBJECT, sys_obj);
        assert_eq!(talqor_gc_collect(), 2);

        // 3. Large > 256 B object fallback + Storage-scale list churn bounded by idle chunk cap.
        let large_obj = talqor_obj_new(703, 40);
        talqor_arc_release(TAG_OBJECT, large_obj);

        let mut nodes = Vec::with_capacity(2000);
        for _ in 0..2000 {
            nodes.push(talqor_list_fill_dynamic(TAG_NONE, 0, 4));
        }
        for n in nodes {
            talqor_arc_release(TAG_LIST, n);
        }
        THREAD_SLAB.with(|s| {
            assert!(s.borrow().total_idle_chunks <= SLAB_MAX_IDLE_CHUNKS_TOTAL);
        });
        slab_drain_idle();
        THREAD_SLAB.with(|s| {
            assert_eq!(s.borrow().total_idle_chunks, 0);
        });

        let snap = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        assert_eq!(snap.allocation_count, snap.arc_deallocations, "{snap:?}");
    }

    #[test]
    fn cycle_collector_modes_and_full_runtime_counters_json_schema() {
        let _lock = runtime_counter_test_lock();
        let _cfg = TestRuntimeConfigGuard::set(
            CYCLE_COLLECTOR_BR_FIXED,
            ALLOCATOR_SLAB,
            COMPACT_LIST_ON,
        );

        let node_meta: [i64; 5] = [704, 1, META_MAY_CYCLE, 0, TAG_OBJECT];
        let node_meta_ptr = node_meta.as_ptr() as i64;

        // 1. Compare br-fixed vs br-adaptive on 10,000 live acyclic nodes with transient rc 2->1.
        let run_acyclic_burst = |cc_mode: i64| -> RuntimeCounters {
            talqor_rt_configure(cc_mode, ALLOCATOR_SLAB, COMPACT_LIST_ON);
            runtime_counters_reset();
            runtime_counters_set_enabled(true);
            let mut nodes = Vec::with_capacity(10_000);
            for _ in 0..10_000 {
                nodes.push(talqor_obj_alloc_meta(node_meta_ptr));
            }
            for &n in &nodes {
                talqor_arc_retain(TAG_OBJECT, n);
                talqor_arc_release(TAG_OBJECT, n);
            }
            let snap = runtime_counters_snapshot();
            for n in nodes {
                talqor_arc_release(TAG_OBJECT, n);
            }
            let _ = talqor_gc_collect();
            runtime_counters_set_enabled(false);
            snap
        };

        let fixed_snap = run_acyclic_burst(CYCLE_COLLECTOR_BR_FIXED);
        let adapt_snap = run_acyclic_burst(CYCLE_COLLECTOR_BR_ADAPTIVE);
        assert!(
            fixed_snap.gc_collects >= 2,
            "expected br-fixed to trigger >=2 false-positive collects: {fixed_snap:?}"
        );
        assert!(
            adapt_snap.gc_collects < fixed_snap.gc_collects,
            "expected br-adaptive ({}) < br-fixed ({})",
            adapt_snap.gc_collects,
            fixed_snap.gc_collects
        );
        assert_eq!(fixed_snap.purple_enqueued, 10_000);

        // 2. 3C SSCC uses pure-acyclic decref (0 purple) + store-side witnesses + 3C JSON counters.
        talqor_rt_configure(CYCLE_COLLECTOR_SSCC, ALLOCATOR_SLAB, COMPACT_LIST_ON);
        talqor_rt_configure_sscc(0, 0);
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        let self_node = talqor_obj_alloc_meta(node_meta_ptr);
        talqor_intrinsic_obj_store_ptr(self_node, 24, TAG_OBJECT, self_node, 1, 1);
        talqor_sscc_record_witness(TAG_OBJECT, self_node);
        talqor_arc_release(TAG_OBJECT, self_node);
        assert_eq!(talqor_gc_collect(), 1, "3C sscc must collect witnessed self-cycle");

        talqor_rt_record_sscc_compile_stats(11, 2, 3, 4, 5);

        let json_str = runtime_counters_json();
        runtime_counters_set_enabled(false);
        let parsed: serde_json::Value =
            serde_json::from_str(&json_str).expect("runtime_counters_json must be valid JSON");
        assert_eq!(parsed["gc_collects"], 1);
        assert_eq!(parsed["gc_cycles_reclaimed"], 1);
        assert!(parsed["gc_time_ns"].is_u64());
        assert!(parsed["gc_max_pause_ns"].is_u64());
        assert_eq!(parsed["purple_enqueued"], 0);
        assert_eq!(parsed["sscc_witnesses_inserted"], 1);
        assert_eq!(parsed["sscc_minor_collects"], 0);
        assert_eq!(parsed["sscc_major_collects"], 1);
        assert_eq!(parsed["sscc_dyn_barriers_executed"], 1);
        assert_eq!(parsed["sscc_barriers_emitted"], 11);
        assert_eq!(parsed["sscc_barriers_eliminated_diffscc"], 2);
        assert_eq!(parsed["sscc_barriers_eliminated_fresh"], 3);
        assert_eq!(parsed["sscc_barriers_eliminated_unique"], 4);
        assert_eq!(parsed["sscc_barriers_eliminated_leaf"], 5);
        assert_eq!(parsed["total_nodes_visited"], 1);
        assert_eq!(parsed["total_edges_visited"], 1);
        assert_eq!(parsed["repeated_node_visits"], 0);
        assert_eq!(parsed["max_scan_nodes"], 1);
        assert_eq!(parsed["witness_checks"], 1);
        assert_eq!(parsed["witness_insertions"], 1);
        assert_eq!(parsed["witness_retained"], 0);
        assert!(parsed["gc_temp_allocations"].as_u64().unwrap_or(0) >= 1);
        assert!(parsed["gc_temp_bytes"].as_u64().unwrap_or(0) > 0);
        assert!(parsed["trial_time_ns"].is_u64());
        assert!(parsed["rescue_time_ns"].is_u64());
        assert!(parsed["tarjan_time_ns"].is_u64());
        assert!(parsed["cascade_free_time_ns"].is_u64());
        assert_eq!(parsed["allocation_count"], parsed["arc_deallocations"]);
    }

    #[test]
    fn gc_causal_counters_track_repeated_visits_and_evict_freed_nodes() {
        let _lock = runtime_counter_test_lock();
        let _cfg = TestRuntimeConfigGuard::set(
            CYCLE_COLLECTOR_SSCC,
            ALLOCATOR_SLAB,
            COMPACT_LIST_ON,
        );
        talqor_rt_configure_sscc(0, 0);
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        let node_meta: [i64; 5] = [705, 1, META_MAY_CYCLE, 0, TAG_OBJECT];
        let node_meta_ptr = node_meta.as_ptr() as i64;

        // Live self-loop scanned twice via Major GC -> 1 repeated visit, 2 witnesses retained.
        let live = talqor_obj_alloc_meta(node_meta_ptr);
        talqor_intrinsic_obj_store_ptr(live, 24, TAG_OBJECT, live, 1, 1);
        talqor_sscc_record_witness(TAG_OBJECT, live);
        assert_eq!(talqor_gc_collect(), 0);
        assert_eq!(talqor_gc_collect(), 0);

        let snap = runtime_counters_snapshot();
        assert_eq!(snap.repeated_node_visits, 1, "{snap:?}");
        assert_eq!(snap.max_scan_nodes, 1, "{snap:?}");
        assert_eq!(snap.witness_checks, 1, "{snap:?}");
        assert_eq!(snap.witness_insertions, 1, "{snap:?}");
        assert_eq!(snap.witness_retained, 2, "{snap:?}");
        // Default CSR mode eliminates Phase 2b adj-build pass:
        // Phase 1 (1, 1) + Phase 2 (1, 1) + Tarjan DFS (1, 1) = 3 nodes, 3 edges per collect (6 total).
        assert_eq!(snap.total_nodes_visited, 6, "{snap:?}");
        assert_eq!(snap.total_edges_visited, 6, "{snap:?}");
        assert!(snap.gc_temp_allocations >= 2, "{snap:?}");
        assert!(snap.gc_temp_bytes > 0, "{snap:?}");

        // Legacy adj mode (`--sscc-adj=legacy`) still performs Phase 2b adj-build + DFS (4/collect = 4).
        talqor_rt_configure_sscc_ext(0, GC_ADJ_LEGACY);
        assert_eq!(talqor_gc_collect(), 0);
        let legacy_snap = runtime_counters_snapshot();
        assert_eq!(legacy_snap.total_nodes_visited, 10, "{legacy_snap:?}");
        assert_eq!(legacy_snap.total_edges_visited, 10, "{legacy_snap:?}");
        assert_eq!(legacy_snap.repeated_node_visits, 2, "{legacy_snap:?}");
        talqor_rt_configure_sscc_ext(0, GC_ADJ_CSR);

        // Drop and collect `live`: must evict from GC_SEEN_NODES so a subsequent node reusing the
        // slab slot is NOT miscounted as a repeated visit.
        talqor_arc_release(TAG_OBJECT, live);
        assert_eq!(talqor_gc_collect(), 1);
        assert!(GC_SEEN_NODES.with(|s| s.borrow().is_empty()));

        // Verify `br-adaptive` populates Phase 1/2 counters cleanly with tarjan_time_ns == 0 and witness_retained == 0.
        talqor_rt_configure(CYCLE_COLLECTOR_BR_ADAPTIVE, ALLOCATOR_SLAB, COMPACT_LIST_ON);
        runtime_counters_reset();
        runtime_counters_set_enabled(true);
        let n = talqor_obj_alloc_meta(node_meta_ptr);
        talqor_intrinsic_obj_store_ptr(n, 24, TAG_OBJECT, n, 1, 1);
        talqor_arc_release(TAG_OBJECT, n); // rc 2 -> 1 buffers purple
        assert_eq!(talqor_gc_collect(), 1);
        let br_snap = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        assert_eq!(br_snap.tarjan_time_ns, 0, "{br_snap:?}");
        assert_eq!(br_snap.witness_retained, 0, "{br_snap:?}");
        assert_eq!(br_snap.witness_checks, 1, "{br_snap:?}");
        assert_eq!(br_snap.witness_insertions, 1, "{br_snap:?}");
        assert_eq!(br_snap.total_nodes_visited, 1, "{br_snap:?}");
        assert_eq!(br_snap.total_edges_visited, 1, "{br_snap:?}");
        assert_eq!(br_snap.repeated_node_visits, 0, "{br_snap:?}");
        assert_eq!(br_snap.max_scan_nodes, 1, "{br_snap:?}");
    }

    #[test]
    fn overwrite_before_release_setters_and_null_move_elision_have_zero_leaks() {
        let _lock = runtime_counter_test_lock();
        let _cfg = TestRuntimeConfigGuard::set(
            CYCLE_COLLECTOR_BR_FIXED,
            ALLOCATOR_SLAB,
            COMPACT_LIST_ON,
        );
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        // 1. Dynamic-slot object set + set_f64 on SLOT_TAG_DYNAMIC_PAYLOAD.
        let any_meta: [i64; 6] = [
            705,
            2,
            META_MAY_CYCLE,
            0,
            SLOT_TAG_DYNAMIC_PAYLOAD,
            SLOT_TAG_DYNAMIC_TAG,
        ];
        let obj = talqor_obj_alloc_meta(any_meta.as_ptr() as i64);
        let s1 = string_ptr("obj-any");
        talqor_obj_set(obj, 0, s1);
        talqor_obj_set_tag(obj, 0, TAG_STRING);
        talqor_arc_release(TAG_STRING, s1);
        talqor_obj_set_f64(obj, 0, 3.5);
        assert_eq!(talqor_obj_get_tag(obj, 0), TAG_FLOAT);
        assert_eq!(talqor_obj_get_f64(obj, 0), 3.5);
        talqor_arc_release(TAG_OBJECT, obj);

        // 2. Tuple set + set_f64 overwriting ARC string releases old string.
        let tup = talqor_tuple_new(1);
        let s2 = string_ptr("tup-str");
        talqor_tuple_set(tup, 0, TAG_STRING, s2);
        talqor_arc_release(TAG_STRING, s2);
        talqor_tuple_set_f64(tup, 0, 2.25);
        assert_eq!(talqor_tuple_get_tag(tup, 0), TAG_FLOAT);
        talqor_arc_release(TAG_TUPLE, tup);

        // 3. Dict, Closure, Task set overwrite-before-release.
        let dict = talqor_dict_new();
        let k = string_ptr("k");
        let v1 = string_ptr("v1");
        let v2 = string_ptr("v2");
        talqor_dict_set(dict, k, TAG_STRING, v1);
        talqor_dict_set(dict, k, TAG_STRING, v2);
        talqor_arc_release(TAG_STRING, k);
        talqor_arc_release(TAG_STRING, v1);
        talqor_arc_release(TAG_STRING, v2);
        talqor_arc_release(TAG_DICT, dict);

        let clo = talqor_closure_new(0, 1);
        let c1 = string_ptr("c1");
        talqor_closure_set_env(clo, 0, c1);
        talqor_closure_set_env_tag(clo, 0, TAG_STRING);
        talqor_arc_release(TAG_STRING, c1);
        talqor_closure_set_env(clo, 0, 0);
        talqor_arc_release(TAG_CLOSURE, clo);

        let task = talqor_task_new_with_ptrs(dummy_resume as *const () as i64, 0, 0, 1);
        let t1 = string_ptr("t1");
        let t2 = string_ptr("t2");
        talqor_task_set_local_ptr(task, 0, TAG_STRING, t1);
        talqor_task_set_local_ptr(task, 0, TAG_STRING, t2);
        talqor_arc_release(TAG_STRING, t1);
        talqor_arc_release(TAG_STRING, t2);
        talqor_arc_release(TAG_TASK, task);

        // 4. Null base_ptr with retain_new == 0 releases moved incoming pointer.
        talqor_clear_exception();
        let moved_null = string_ptr("null-base-moved");
        talqor_intrinsic_obj_store_ptr(0, 24, TAG_STRING, moved_null, 0, 1);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();

        let snap = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        assert_eq!(snap.allocation_count, snap.arc_deallocations, "{snap:?}");
    }

    #[test]
    fn arc_store_flags_bitmask_covers_retain_skip_old_and_null_oob_drops() {
        assert_eq!(ARC_STORE_FLAG_RETAIN_NEW, 1);
        assert_eq!(ARC_STORE_FLAG_SKIP_RELEASE_OLD, 2);

        let _lock = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        // 1. ObjStorePtr: flags 0 (move+rel), 1 (retain+rel), 2 (move+skip_old), 3 (retain+skip_old).
        let holder_meta: [i64; 5] = [710, 1, 0, 0, TAG_STRING];
        let holder = talqor_obj_alloc_meta(holder_meta.as_ptr() as i64);

        let s_a = string_ptr("obj-a");
        // flags = 0: move s_a into empty slot (rc stays 1).
        talqor_intrinsic_obj_store_ptr(holder, 24, TAG_STRING, s_a, 0, 1);
        assert_eq!(unsafe { (*(s_a as *const TalqorString)).ref_count }, 1);

        // flags = 2 (SKIP_RELEASE_OLD + move): destructive take of s_a, moving s_b in without releasing s_a.
        let taken_a = talqor_intrinsic_mem_load_i64(holder, 24, 1);
        let s_b = string_ptr("obj-b");
        talqor_intrinsic_obj_store_ptr(
            holder,
            24,
            TAG_STRING,
            s_b,
            ARC_STORE_FLAG_SKIP_RELEASE_OLD,
            1,
        );
        assert_eq!(unsafe { (*(taken_a as *const TalqorString)).ref_count }, 1);
        assert_eq!(unsafe { (*(s_b as *const TalqorString)).ref_count }, 1);
        talqor_arc_release(TAG_STRING, taken_a);

        // flags = 3 (RETAIN_NEW | SKIP_RELEASE_OLD): destructive take of s_b, retaining s_c in.
        let taken_b = talqor_intrinsic_mem_load_i64(holder, 24, 1);
        let s_c = string_ptr("obj-c");
        talqor_intrinsic_obj_store_ptr(
            holder,
            24,
            TAG_STRING,
            s_c,
            ARC_STORE_FLAG_RETAIN_NEW | ARC_STORE_FLAG_SKIP_RELEASE_OLD,
            1,
        );
        assert_eq!(unsafe { (*(taken_b as *const TalqorString)).ref_count }, 1);
        assert_eq!(unsafe { (*(s_c as *const TalqorString)).ref_count }, 2);
        talqor_arc_release(TAG_STRING, taken_b);
        talqor_arc_release(TAG_STRING, s_c);

        // Null base with flags = 2 (bit 0 == 0!) MUST still drop moved incoming pointer.
        talqor_clear_exception();
        let null_moved = string_ptr("null-flags2");
        talqor_intrinsic_obj_store_ptr(
            0,
            24,
            TAG_STRING,
            null_moved,
            ARC_STORE_FLAG_SKIP_RELEASE_OLD,
            1,
        );
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();
        talqor_arc_release(TAG_OBJECT, holder);

        // 2. TypedListStorePtr: flags 0, 1, 2, 3 plus OOB and null-list drop on flags = 2.
        let list = talqor_typed_list_with_capacity(TAG_STRING, 1);
        let l_a = string_ptr("list-a");
        talqor_typed_list_push_ptr(list, TAG_STRING, l_a, 0);

        let taken_la = talqor_intrinsic_typed_list_load_i64(list, 0, 0);
        let l_b = string_ptr("list-b");
        talqor_intrinsic_typed_list_store_ptr(
            list,
            0,
            TAG_STRING,
            l_b,
            ARC_STORE_FLAG_SKIP_RELEASE_OLD,
            1,
        );
        assert_eq!(unsafe { (*(taken_la as *const TalqorString)).ref_count }, 1);
        assert_eq!(unsafe { (*(l_b as *const TalqorString)).ref_count }, 1);
        talqor_arc_release(TAG_STRING, taken_la);

        let taken_lb = talqor_intrinsic_typed_list_load_i64(list, 0, 0);
        let l_c = string_ptr("list-c");
        talqor_intrinsic_typed_list_store_ptr(
            list,
            0,
            TAG_STRING,
            l_c,
            ARC_STORE_FLAG_RETAIN_NEW | ARC_STORE_FLAG_SKIP_RELEASE_OLD,
            1,
        );
        assert_eq!(unsafe { (*(taken_lb as *const TalqorString)).ref_count }, 1);
        assert_eq!(unsafe { (*(l_c as *const TalqorString)).ref_count }, 2);
        talqor_arc_release(TAG_STRING, taken_lb);
        talqor_arc_release(TAG_STRING, l_c);

        // OOB and null-list with flags = 2 (bit 0 == 0!) MUST drop moved incoming pointers.
        let oob_moved = string_ptr("oob-flags2");
        talqor_intrinsic_typed_list_store_ptr(
            list,
            99,
            TAG_STRING,
            oob_moved,
            ARC_STORE_FLAG_SKIP_RELEASE_OLD,
            1,
        );
        let null_list_moved = string_ptr("null-list-flags2");
        talqor_intrinsic_typed_list_store_ptr(
            0,
            0,
            TAG_STRING,
            null_list_moved,
            ARC_STORE_FLAG_SKIP_RELEASE_OLD,
            1,
        );
        talqor_arc_release(TAG_LIST, list);

        let snap = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        assert_eq!(snap.allocation_count, snap.arc_deallocations, "{snap:?}");
    }

    #[test]
    fn sscc_runtime_closure_covers_base_compressed_figure8_weak_task_any_and_inline_mut() {
        let _lock = runtime_counter_test_lock();
        let _cfg = TestRuntimeConfigGuard::set(
            CYCLE_COLLECTOR_SSCC,
            ALLOCATOR_SLAB,
            COMPACT_LIST_ON,
        );
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        // 1. Bit-4 (`HDR_VTABLE_FLAG_ACYCLIC`) is suppressed under SSCC, and decref never buffers purple.
        let acyc_meta: [i64; 5] = [711, 1, META_NO_ARC_SLOTS, 0, TAG_INT];
        let acyc_obj = talqor_obj_alloc_meta(acyc_meta.as_ptr() as i64);
        unsafe {
            assert_eq!(
                (*(acyc_obj as *const TalqorObjectHeader)).vtable_ptr & HDR_VTABLE_FLAG_ACYCLIC,
                0,
                "SSCC must not set bit-4 ACYCLIC alias on fresh objects"
            );
        }
        talqor_arc_retain(TAG_OBJECT, acyc_obj);
        talqor_arc_release(TAG_OBJECT, acyc_obj);
        assert_eq!(PURPLE_COUNT.with(Cell::get), 0);
        talqor_arc_release(TAG_OBJECT, acyc_obj);

        // Leaf tags and non-list pointers are safely ignored by `talqor_sscc_record_witness`.
        talqor_sscc_record_witness(TAG_STRING, 0x1000);
        talqor_sscc_record_witness(TAG_LIST, 0x1000);

        // 2. Figure-8 split under opt-in `--sscc-compress-scc` + weak target invalidation:
        //    {a, b} <-> {c, d} compressed to 1 S_OLD rep -> sever bridge via `release_and_guard_compressed`
        //    -> detached {c, d} cycle still reclaims with 0 leaks!
        talqor_rt_configure_sscc(1, 0);
        let pair_meta: [i64; 6] = [712, 2, META_MAY_CYCLE, 0, TAG_OBJECT, TAG_OBJECT];
        let pair_meta_ptr = pair_meta.as_ptr() as i64;
        let a = talqor_obj_alloc_meta(pair_meta_ptr);
        let b = talqor_obj_alloc_meta(pair_meta_ptr);
        let c = talqor_obj_alloc_meta(pair_meta_ptr);
        let d = talqor_obj_alloc_meta(pair_meta_ptr);
        let weak_d = talqor_weak_downgrade(d);

        // Wire {a <-> b} and {c <-> d} and bridges a -> c, d -> a.
        talqor_intrinsic_obj_store_ptr(a, 24, TAG_OBJECT, b, ARC_STORE_FLAG_RETAIN_NEW, 1);
        talqor_sscc_record_witness(TAG_OBJECT, a);
        talqor_intrinsic_obj_store_ptr(b, 24, TAG_OBJECT, a, ARC_STORE_FLAG_RETAIN_NEW, 1);
        talqor_sscc_record_witness(TAG_OBJECT, b);
        talqor_intrinsic_obj_store_ptr(c, 24, TAG_OBJECT, d, ARC_STORE_FLAG_RETAIN_NEW, 1);
        talqor_sscc_record_witness(TAG_OBJECT, c);
        talqor_intrinsic_obj_store_ptr(d, 24, TAG_OBJECT, c, ARC_STORE_FLAG_RETAIN_NEW, 1);
        talqor_sscc_record_witness(TAG_OBJECT, d);
        talqor_intrinsic_obj_store_ptr(a, 32, TAG_OBJECT, c, ARC_STORE_FLAG_RETAIN_NEW, 1);
        talqor_intrinsic_obj_store_ptr(d, 32, TAG_OBJECT, a, ARC_STORE_FLAG_RETAIN_NEW, 1);
        talqor_arc_release(TAG_OBJECT, b);
        talqor_arc_release(TAG_OBJECT, c);
        talqor_arc_release(TAG_OBJECT, d);

        // Live GC compresses {a, b, c, d} to 1 S_OLD witness and sets `IN_COMPRESSED_SCC = 1`.
        assert_eq!(talqor_gc_collect(), 0);
        assert_eq!(SSCC_STATE.with(|s| s.borrow().s_old.len()), 1);
        unsafe {
            assert!(is_node_in_compressed_scc(TAG_OBJECT, a));
            assert!(is_node_in_compressed_scc(TAG_OBJECT, c));
        }

        // Sever both bridges using `talqor_intrinsic_obj_store_ptr` (which runs compressed-SCC guard!).
        talqor_intrinsic_obj_store_ptr(a, 32, TAG_OBJECT, 0, ARC_STORE_FLAG_RETAIN_NEW, 1);
        talqor_intrinsic_obj_store_ptr(d, 32, TAG_OBJECT, 0, ARC_STORE_FLAG_RETAIN_NEW, 1);
        // Detached {c, d} must now reclaim (2 nodes) and invalidate `weak_d`!
        assert_eq!(talqor_gc_collect(), 2);
        assert_eq!(talqor_weak_load(weak_d), 0);
        talqor_arc_release(TAG_WEAK, weak_d);

        // Exercise `enter_inline_mut` / `exit_inline_mut` suppression + whole-object `u32::MAX` sentinel.
        talqor_sscc_enter_inline_mut(a, 0, u32::MAX as i64);
        assert_eq!(SSCC_STATE.with(|s| s.borrow().compress_suppress_depth), 1);
        assert_eq!(talqor_gc_collect(), 0);
        talqor_sscc_exit_inline_mut();
        assert_eq!(SSCC_STATE.with(|s| s.borrow().compress_suppress_depth), 0);

        talqor_arc_release(TAG_OBJECT, a);
        assert_eq!(talqor_gc_collect(), 2);

        // 3. `talqor_intrinsic_obj_store_any` + `ARC_STORE_FLAG_NON_HEAP_BASE` + `TAG_TASK` cycle.
        talqor_rt_configure_sscc(0, 1);
        let any_meta: [i64; 6] = [
            713,
            2,
            META_MAY_CYCLE,
            0,
            SLOT_TAG_DYNAMIC_PAYLOAD,
            SLOT_TAG_DYNAMIC_TAG,
        ];
        let any_obj = talqor_obj_alloc_meta(any_meta.as_ptr() as i64);
        let owner = "AnyBox";
        let field = "v";
        let file = "sscc_test.tq";
        let site_desc = TalqorWitnessSiteDesc {
            owner_type_ptr: owner.as_ptr(),
            owner_type_len: owner.len(),
            field_or_op_ptr: field.as_ptr(),
            field_or_op_len: field.len(),
            file_ptr: file.as_ptr(),
            file_len: file.len(),
            line: 7,
            col: 3,
            suggest_weak: 0,
            _pad: [0; 7],
        };
        talqor_sscc_register_witness_sites(&site_desc as *const TalqorWitnessSiteDesc as i64, 1);
        talqor_intrinsic_obj_store_any(any_obj, 24, any_obj, TAG_OBJECT, ARC_STORE_FLAG_RETAIN_NEW, 1);
        talqor_sscc_record_witness_site(TAG_OBJECT, any_obj, 0);
        talqor_arc_release(TAG_OBJECT, any_obj);
        assert_eq!(talqor_gc_collect(), 1);
        talqor_sscc_register_witness_sites(0, 0);

        // Headerless stack-struct store with `ARC_STORE_FLAG_NON_HEAP_BASE` (never reads +16 header).
        let mut stack_slot: [i64; 2] = [0, TAG_NONE];
        let s_stack = string_ptr("stack-any");
        talqor_intrinsic_obj_store_any(
            stack_slot.as_mut_ptr() as i64,
            0,
            s_stack,
            TAG_STRING,
            ARC_STORE_FLAG_NON_HEAP_BASE,
            0,
        );
        talqor_intrinsic_obj_store_any(
            stack_slot.as_mut_ptr() as i64,
            0,
            0,
            TAG_NONE,
            ARC_STORE_FLAG_NON_HEAP_BASE,
            0,
        );

        // `TAG_TASK` self-awaiting cycle + self-overwrite ref balance.
        let t1 = talqor_task_new_with_ptrs(dummy_resume as *const () as i64, 0, 0, 1);
        talqor_arc_retain(TAG_TASK, t1);
        talqor_task_set_awaiting(t1, t1);
        // Self-overwrite transfers another ref and must release the previous awaiting ref (no leak!).
        talqor_arc_retain(TAG_TASK, t1);
        talqor_task_set_awaiting(t1, t1);
        talqor_sscc_record_witness(TAG_TASK, t1);
        talqor_arc_release(TAG_TASK, t1);
        assert_eq!(talqor_gc_collect(), 1);

        let snap = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        assert_eq!(snap.purple_enqueued, 0, "{snap:?}");
        assert!(snap.sscc_s_old_peak >= 1, "{snap:?}");
        assert_eq!(snap.allocation_count, snap.arc_deallocations, "{snap:?}");

        // B4: `resolve_env_overrides` permits safe switches/downgrades and blocks unsound `0 -> 1` upgrades.
        assert_eq!(
            resolve_env_overrides(
                CYCLE_COLLECTOR_BR_FIXED,
                ALLOCATOR_SLAB,
                COMPACT_LIST_ON,
                false,
                false,
                Some("br-adaptive"),
                Some("system"),
                Some("0"),
                Some("1"),
                Some("1"),
            ),
            (
                CYCLE_COLLECTOR_BR_ADAPTIVE,
                ALLOCATOR_SYSTEM,
                COMPACT_LIST_OFF,
                false,
                false,
            )
        );
        assert_eq!(
            resolve_env_overrides(
                CYCLE_COLLECTOR_BR_FIXED,
                ALLOCATOR_SLAB,
                COMPACT_LIST_ON,
                false,
                false,
                Some("sscc"),
                None,
                None,
                Some("1"),
                None,
            ),
            (
                CYCLE_COLLECTOR_BR_FIXED,
                ALLOCATOR_SLAB,
                COMPACT_LIST_ON,
                false,
                false,
            )
        );
        assert_eq!(
            resolve_env_overrides(
                CYCLE_COLLECTOR_SSCC,
                ALLOCATOR_SLAB,
                COMPACT_LIST_ON,
                false,
                false,
                Some("br-fixed"),
                None,
                None,
                Some("1"),
                Some("1"),
            ),
            (
                CYCLE_COLLECTOR_SSCC,
                ALLOCATOR_SLAB,
                COMPACT_LIST_ON,
                false,
                false,
            )
        );
        assert_eq!(
            resolve_env_overrides(
                CYCLE_COLLECTOR_SSCC,
                ALLOCATOR_SLAB,
                COMPACT_LIST_ON,
                true,
                true,
                None,
                None,
                None,
                Some("0"),
                Some("0"),
            ),
            (
                CYCLE_COLLECTOR_SSCC,
                ALLOCATOR_SLAB,
                COMPACT_LIST_ON,
                false,
                false,
            )
        );
    }

    #[test]
    fn sscc_counterexamples_exhaustive_all_representatives_and_oracle_snapshot() {
        let _lock = runtime_counter_test_lock();
        let _cfg = TestRuntimeConfigGuard::set(
            CYCLE_COLLECTOR_SSCC,
            ALLOCATOR_SLAB,
            COMPACT_LIST_ON,
        );
        let pair_meta: [i64; 6] = [740, 2, META_MAY_CYCLE, 0, TAG_OBJECT, TAG_OBJECT];
        let pair_meta_ptr = pair_meta.as_ptr() as i64;

        // 1. 4-node asymmetric split (`A -> B -> C <-> D, D -> A`) under experimental
        //    `--sscc-compress-scc`: force EVERY representative rep ∈ {A, B, C, D} via a
        //    minor scan witnessing ONLY `rep`, sever `D -> A`, run Major GC #2, drop all
        //    roots, and confirm zero leaks (0 residual, exact white reclamation = 2).
        for rep_idx in 0..4usize {
            runtime_counters_reset();
            runtime_counters_set_enabled(true);
            talqor_rt_configure_sscc(1, 0);
            ORACLE_LIVE_NODES.with(|m| m.borrow_mut().clear());
            oracle_set_enabled(true);

            let nodes = [
                talqor_obj_alloc_meta(pair_meta_ptr),
                talqor_obj_alloc_meta(pair_meta_ptr),
                talqor_obj_alloc_meta(pair_meta_ptr),
                talqor_obj_alloc_meta(pair_meta_ptr),
            ];
            let [a, b, c, d] = nodes;
            for (i, &ptr) in nodes.iter().enumerate() {
                talqor_sscc_oracle_bind(ptr, (i + 1) as i64);
            }
            talqor_intrinsic_obj_store_ptr(a, 24, TAG_OBJECT, b, ARC_STORE_FLAG_RETAIN_NEW, 1);
            talqor_intrinsic_obj_store_ptr(b, 24, TAG_OBJECT, c, ARC_STORE_FLAG_RETAIN_NEW, 1);
            talqor_intrinsic_obj_store_ptr(c, 24, TAG_OBJECT, d, ARC_STORE_FLAG_RETAIN_NEW, 1);
            talqor_intrinsic_obj_store_ptr(d, 24, TAG_OBJECT, c, ARC_STORE_FLAG_RETAIN_NEW, 1);
            talqor_intrinsic_obj_store_ptr(d, 32, TAG_OBJECT, a, ARC_STORE_FLAG_RETAIN_NEW, 1);

            // Force strictly `nodes[rep_idx]` into S_OLD and compress all 4 nodes via real minor GC.
            talqor_sscc_record_witness(TAG_OBJECT, nodes[rep_idx]);
            assert_eq!(run_sscc_collect(false), 0);
            assert_eq!(SSCC_STATE.with(|s| s.borrow().s_old.len()), 1);
            assert!(SSCC_STATE.with(|s| s.borrow().s_old.contains((TAG_OBJECT, nodes[rep_idx] as usize))));

            // Sever `D -> A` via real compressed-SCC overwrite guard.
            talqor_intrinsic_obj_store_ptr(d, 32, TAG_OBJECT, 0, ARC_STORE_FLAG_RETAIN_NEW, 1);
            assert_eq!(talqor_gc_collect(), 0);
            // Verify snapshot JSON serializes cleanly and parses as valid JSON.
            let snap_json = oracle_snapshot_json("step", 1);
            let parsed: serde_json::Value =
                serde_json::from_str(&snap_json).expect("valid oracle snapshot JSON");
            assert_eq!(parsed["nodes"].as_array().unwrap().len(), 4);
            assert_eq!(parsed["s_old"].as_array().unwrap().len(), 1);

            for &ptr in &nodes {
                talqor_arc_release(TAG_OBJECT, ptr);
            }
            assert_eq!(
                talqor_gc_collect(),
                2,
                "4-node split rep_idx={rep_idx} must reclaim {{C, D}}"
            );
            let snap = runtime_counters_snapshot();
            runtime_counters_set_enabled(false);
            oracle_set_enabled(false);
            ORACLE_LIVE_NODES.with(|m| m.borrow_mut().clear());
            assert_eq!(snap.purple_enqueued, 0, "{snap:?}");
            assert_eq!(
                snap.allocation_count, snap.arc_deallocations,
                "4-node split leak for rep_idx={rep_idx}: {snap:?}"
            );
        }

        // 2. 2-node self-loop (`A -> B, B -> A, B -> B`) under `--sscc-compress-scc`:
        //    force BOTH rep ∈ {A, B}, sever `B -> A`, Major GC #2, drop roots, assert 0 leaks.
        for rep_idx in 0..2usize {
            runtime_counters_reset();
            runtime_counters_set_enabled(true);
            talqor_rt_configure_sscc(1, 0);

            let a = talqor_obj_alloc_meta(pair_meta_ptr);
            let b = talqor_obj_alloc_meta(pair_meta_ptr);
            let nodes = [a, b];
            talqor_intrinsic_obj_store_ptr(a, 24, TAG_OBJECT, b, ARC_STORE_FLAG_RETAIN_NEW, 1);
            talqor_intrinsic_obj_store_ptr(b, 24, TAG_OBJECT, a, ARC_STORE_FLAG_RETAIN_NEW, 1);
            talqor_intrinsic_obj_store_ptr(b, 32, TAG_OBJECT, b, ARC_STORE_FLAG_RETAIN_NEW, 1);

            talqor_sscc_record_witness(TAG_OBJECT, nodes[rep_idx]);
            assert_eq!(run_sscc_collect(false), 0);
            assert_eq!(SSCC_STATE.with(|s| s.borrow().s_old.len()), 1);
            assert!(SSCC_STATE.with(|s| s.borrow().s_old.contains((TAG_OBJECT, nodes[rep_idx] as usize))));

            // Sever `B -> A` while `B -> B` remains intact.
            talqor_intrinsic_obj_store_ptr(b, 24, TAG_OBJECT, 0, ARC_STORE_FLAG_RETAIN_NEW, 1);
            assert_eq!(talqor_gc_collect(), 0);
            assert_eq!(
                SSCC_STATE.with(|s| s.borrow().s_old.len()),
                1,
                "2-node self-loop rep_idx={rep_idx} must retain witness for {{B}}"
            );

            talqor_arc_release(TAG_OBJECT, a);
            talqor_arc_release(TAG_OBJECT, b);
            assert_eq!(
                talqor_gc_collect(),
                1,
                "2-node self-loop rep_idx={rep_idx} must reclaim {{B}}"
            );
            let snap = runtime_counters_snapshot();
            runtime_counters_set_enabled(false);
            assert_eq!(snap.purple_enqueued, 0, "{snap:?}");
            assert_eq!(
                snap.allocation_count, snap.arc_deallocations,
                "2-node self-loop leak for rep_idx={rep_idx}: {snap:?}"
            );
        }

        // 3. Base SSCC control (`compress_scc = 0`): zero purple, zero leaks on both topologies.
        runtime_counters_reset();
        runtime_counters_set_enabled(true);
        talqor_rt_configure_sscc(0, 0);
        let a = talqor_obj_alloc_meta(pair_meta_ptr);
        let b = talqor_obj_alloc_meta(pair_meta_ptr);
        talqor_intrinsic_obj_store_ptr(a, 24, TAG_OBJECT, b, ARC_STORE_FLAG_RETAIN_NEW, 1);
        talqor_sscc_record_witness(TAG_OBJECT, a);
        talqor_intrinsic_obj_store_ptr(b, 24, TAG_OBJECT, a, ARC_STORE_FLAG_RETAIN_NEW, 1);
        talqor_sscc_record_witness(TAG_OBJECT, b);
        talqor_intrinsic_obj_store_ptr(b, 32, TAG_OBJECT, b, ARC_STORE_FLAG_RETAIN_NEW, 1);
        talqor_sscc_record_witness(TAG_OBJECT, b);
        talqor_intrinsic_obj_store_ptr(b, 24, TAG_OBJECT, 0, ARC_STORE_FLAG_RETAIN_NEW, 1);
        assert_eq!(talqor_gc_collect(), 0);
        talqor_arc_release(TAG_OBJECT, a);
        talqor_arc_release(TAG_OBJECT, b);
        assert_eq!(talqor_gc_collect(), 1);
        let snap = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        assert_eq!(snap.purple_enqueued, 0, "{snap:?}");
        assert_eq!(snap.allocation_count, snap.arc_deallocations, "{snap:?}");
    }

    #[test]
    fn phase40e_dfs_fvs_intrusive_slot_and_bridged_dirty_seed_cascade() {
        let _lock = runtime_counter_test_lock();
        let _cfg = TestRuntimeConfigGuard::set(
            CYCLE_COLLECTOR_SSCC,
            ALLOCATOR_SLAB,
            COMPACT_LIST_ON,
        );
        // Header size invariants (zero extra bytes on TAG_OBJECT and TAG_LIST).
        assert_eq!(size_of::<TalqorObjectHeader>(), 24);
        assert_eq!(size_of::<TalqorList>(), 56);

        let pair_meta: [i64; 6] = [745, 2, META_MAY_CYCLE, 0, TAG_OBJECT, TAG_OBJECT];
        let pair_meta_ptr = pair_meta.as_ptr() as i64;
        // Acyclic bridge class (`META_MAY_CYCLE == 0`) linking two cyclic clusters.
        let bridge_meta: [i64; 5] = [746, 1, 0, 0, TAG_OBJECT];
        let bridge_meta_ptr = bridge_meta.as_ptr() as i64;

        // 1. Live 3-cycle under `--sscc-compress-fvs` compresses `S_OLD` 3 -> 1, sets TAG_OBJECT
        //    `GC_BUF_SLOT_OLD_BIT`, touches ZERO `IN_COMPRESSED_SCC` bits, and reclaims 100% on drop.
        runtime_counters_reset();
        runtime_counters_set_enabled(true);
        talqor_rt_configure_sscc(0, 0);
        talqor_rt_configure_sscc_ext(1, GC_ADJ_CSR);

        let c0 = talqor_obj_alloc_meta(pair_meta_ptr);
        let c1 = talqor_obj_alloc_meta(pair_meta_ptr);
        let c2 = talqor_obj_alloc_meta(pair_meta_ptr);
        talqor_intrinsic_obj_store_ptr(c0, 24, TAG_OBJECT, c1, ARC_STORE_FLAG_RETAIN_NEW, 1);
        talqor_sscc_record_witness(TAG_OBJECT, c0);
        talqor_intrinsic_obj_store_ptr(c1, 24, TAG_OBJECT, c2, ARC_STORE_FLAG_RETAIN_NEW, 1);
        talqor_sscc_record_witness(TAG_OBJECT, c1);
        talqor_intrinsic_obj_store_ptr(c2, 24, TAG_OBJECT, c0, ARC_STORE_FLAG_RETAIN_NEW, 1);
        talqor_sscc_record_witness(TAG_OBJECT, c2);
        talqor_arc_release(TAG_OBJECT, c1);
        talqor_arc_release(TAG_OBJECT, c2);

        assert_eq!(talqor_gc_collect(), 0);
        assert_eq!(
            SSCC_STATE.with(|s| s.borrow().s_old.len()),
            1,
            "DFS-FVS must compress live 3-cycle 3 -> 1"
        );
        #[cfg(not(feature = "legacy-gc-buffer"))]
        unsafe {
            let old_bits = [c0, c1, c2]
                .iter()
                .filter(|&&p| {
                    ((*(p as *const TalqorObjectHeader)).gc_buf_slot & GC_BUF_SLOT_OLD_BIT) != 0
                })
                .count();
            assert_eq!(old_bits, 1, "exactly 1 object must carry GC_BUF_SLOT_OLD_BIT");
            for &p in &[c0, c1, c2] {
                assert_eq!(
                    (*(p as *const TalqorObjectHeader)).vtable_ptr & HDR_VTABLE_FLAG_IN_COMPRESSED_SCC,
                    0,
                    "DFS-FVS must never set IN_COMPRESSED_SCC"
                );
            }
        }
        talqor_arc_release(TAG_OBJECT, c0);
        assert_eq!(talqor_gc_collect(), 3);

        // 2. 4-node asymmetric split (`A->B->C<->D, D->A`) & 2-node self-loop (`A->B, B->A, B->B`)
        //    under `--sscc-compress-fvs` with ZERO overwrite guards: delete edges, drop roots -> 0 leaks!
        let a = talqor_obj_alloc_meta(pair_meta_ptr);
        let b = talqor_obj_alloc_meta(pair_meta_ptr);
        let c = talqor_obj_alloc_meta(pair_meta_ptr);
        let d = talqor_obj_alloc_meta(pair_meta_ptr);
        talqor_intrinsic_obj_store_ptr(a, 24, TAG_OBJECT, b, ARC_STORE_FLAG_RETAIN_NEW, 1);
        talqor_sscc_record_witness(TAG_OBJECT, a);
        talqor_intrinsic_obj_store_ptr(b, 24, TAG_OBJECT, c, ARC_STORE_FLAG_RETAIN_NEW, 1);
        talqor_sscc_record_witness(TAG_OBJECT, b);
        talqor_intrinsic_obj_store_ptr(c, 24, TAG_OBJECT, d, ARC_STORE_FLAG_RETAIN_NEW, 1);
        talqor_sscc_record_witness(TAG_OBJECT, c);
        talqor_intrinsic_obj_store_ptr(d, 24, TAG_OBJECT, c, ARC_STORE_FLAG_RETAIN_NEW, 1);
        talqor_sscc_record_witness(TAG_OBJECT, d);
        talqor_intrinsic_obj_store_ptr(d, 32, TAG_OBJECT, a, ARC_STORE_FLAG_RETAIN_NEW, 1);
        assert_eq!(talqor_gc_collect(), 0);
        assert!(SSCC_STATE.with(|s| s.borrow().s_old.len()) < 4);
        // Sever D -> A (no overwrite guard in DFS-FVS!).
        talqor_intrinsic_obj_store_ptr(d, 32, TAG_OBJECT, 0, ARC_STORE_FLAG_RETAIN_NEW, 1);
        assert_eq!(talqor_gc_collect(), 0);
        for &p in &[a, b, c, d] {
            talqor_arc_release(TAG_OBJECT, p);
        }
        assert_eq!(talqor_gc_collect(), 2); // {C, D} reclaimed; {A, B} freed by ARC.

        let s_a = talqor_obj_alloc_meta(pair_meta_ptr);
        let s_b = talqor_obj_alloc_meta(pair_meta_ptr);
        talqor_intrinsic_obj_store_ptr(s_a, 24, TAG_OBJECT, s_b, ARC_STORE_FLAG_RETAIN_NEW, 1);
        talqor_sscc_record_witness(TAG_OBJECT, s_a);
        talqor_intrinsic_obj_store_ptr(s_b, 24, TAG_OBJECT, s_a, ARC_STORE_FLAG_RETAIN_NEW, 1);
        talqor_sscc_record_witness(TAG_OBJECT, s_b);
        talqor_intrinsic_obj_store_ptr(s_b, 32, TAG_OBJECT, s_b, ARC_STORE_FLAG_RETAIN_NEW, 1);
        assert_eq!(talqor_gc_collect(), 0);
        // Sever B -> A (no overwrite guard!).
        talqor_intrinsic_obj_store_ptr(s_b, 24, TAG_OBJECT, 0, ARC_STORE_FLAG_RETAIN_NEW, 1);
        assert_eq!(talqor_gc_collect(), 0);
        talqor_arc_release(TAG_OBJECT, s_a);
        talqor_arc_release(TAG_OBJECT, s_b);
        assert_eq!(talqor_gc_collect(), 1); // {B} reclaimed; {A} freed by ARC.

        // 3. Bridged cycle cascade (`K1 -> Bridge -> K2 -> Bridge -> K3`) + unrelated live cycle `Live`:
        //    dirty-seed cascade reclaims K1, K2, K3 in ONE Major GC without leaking or rescanning `Live`!
        talqor_rt_configure_sscc_ext(0, GC_ADJ_CSR);
        let live_x = talqor_obj_alloc_meta(pair_meta_ptr);
        talqor_intrinsic_obj_store_ptr(live_x, 24, TAG_OBJECT, live_x, ARC_STORE_FLAG_RETAIN_NEW, 1);
        talqor_sscc_record_witness(TAG_OBJECT, live_x);

        let k1 = talqor_obj_alloc_meta(pair_meta_ptr);
        let k2 = talqor_obj_alloc_meta(pair_meta_ptr);
        let k3 = talqor_obj_alloc_meta(pair_meta_ptr);
        let br1 = talqor_obj_alloc_meta(bridge_meta_ptr);
        let br2 = talqor_obj_alloc_meta(bridge_meta_ptr);
        for &k in &[k1, k2, k3] {
            talqor_intrinsic_obj_store_ptr(k, 24, TAG_OBJECT, k, ARC_STORE_FLAG_RETAIN_NEW, 1);
            talqor_sscc_record_witness(TAG_OBJECT, k);
        }
        talqor_intrinsic_obj_store_ptr(br1, 24, TAG_OBJECT, k2, ARC_STORE_FLAG_RETAIN_NEW, 1);
        talqor_intrinsic_obj_store_ptr(br2, 24, TAG_OBJECT, k3, ARC_STORE_FLAG_RETAIN_NEW, 1);
        talqor_intrinsic_obj_store_ptr(k1, 32, TAG_OBJECT, br1, ARC_STORE_FLAG_RETAIN_NEW, 1);
        talqor_intrinsic_obj_store_ptr(k2, 32, TAG_OBJECT, br2, ARC_STORE_FLAG_RETAIN_NEW, 1);
        for &p in &[br1, br2, k2, k3] {
            talqor_arc_release(TAG_OBJECT, p);
        }
        // Promote everything to `S_OLD` while `k1` is still live.
        assert_eq!(talqor_gc_collect(), 0);
        // Drop `k1`: single Major GC cascades K1 -> br1 -> K2 -> br2 -> K3 (3 white nodes)!
        talqor_arc_release(TAG_OBJECT, k1);
        assert_eq!(talqor_gc_collect(), 3);
        assert_eq!(SSCC_STATE.with(|s| s.borrow().s_old.len()), 1); // `live_x` intact!
        talqor_arc_release(TAG_OBJECT, live_x);
        assert_eq!(talqor_gc_collect(), 1);

        let snap = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        assert_eq!(snap.purple_enqueued, 0, "{snap:?}");
        assert_eq!(snap.allocation_count, snap.arc_deallocations, "{snap:?}");
    }

    #[test]
    fn phase40f_iterative_worklist_drops_deep_chains_without_stack_overflow() {
        let _lock = runtime_counter_test_lock();

        // 1. 250,000-node singly-linked TAG_OBJECT chain under SSCC + Slab:
        //    direct `rc: 1 -> 0` drop must complete in O(1) call stack with 0 GC collects.
        {
            let _cfg = TestRuntimeConfigGuard::set(
                CYCLE_COLLECTOR_SSCC,
                ALLOCATOR_SLAB,
                COMPACT_LIST_ON,
            );
            runtime_counters_reset();
            runtime_counters_set_enabled(true);
            talqor_rt_configure_sscc(0, 0);
            talqor_rt_configure_sscc_ext(0, GC_ADJ_CSR);

            const DEPTH: usize = 250_000;
            let node_meta: [i64; 5] = [790, 1, META_MAY_CYCLE, 0, TAG_OBJECT];
            let node_meta_ptr = node_meta.as_ptr() as i64;

            let mut head: i64 = 0;
            let mut tail_weak: i64 = 0;
            for i in 0..DEPTH {
                let n = talqor_obj_alloc_meta(node_meta_ptr);
                if i == 0 {
                    tail_weak = talqor_weak_downgrade(n);
                }
                if head != 0 {
                    // Move ownership of `head` into `n.slot[0]` (`RETAIN_NEW = 0`).
                    talqor_intrinsic_obj_store_ptr(n, 24, TAG_OBJECT, head, 0, 1);
                }
                head = n;
            }
            assert_eq!(LIVE_CYCLE_CAPABLE_OBJECTS.with(Cell::get), DEPTH);
            let loaded_tail = talqor_weak_load(tail_weak);
            assert_ne!(loaded_tail, 0);
            talqor_arc_release(TAG_OBJECT, loaded_tail);

            talqor_arc_release(TAG_OBJECT, head);

            assert_eq!(talqor_weak_load(tail_weak), 0);
            talqor_arc_release(TAG_WEAK, tail_weak);
            assert_eq!(LIVE_CYCLE_CAPABLE_OBJECTS.with(Cell::get), 0);

            let snap = runtime_counters_snapshot();
            runtime_counters_set_enabled(false);
            assert_eq!(snap.gc_collects, 0, "pure acyclic chain drop needs 0 GC: {snap:?}");
            assert_eq!(snap.purple_enqueued, 0, "{snap:?}");
            assert_eq!(snap.allocation_count, (DEPTH as u64) + 1, "{snap:?}");
            assert_eq!(snap.allocation_count, snap.arc_deallocations, "{snap:?}");
        }

        // 2. 250,000-deep nested TAG_LIST chain (`[[...[none]...]]`) under SSCC + Slab.
        {
            let _cfg = TestRuntimeConfigGuard::set(
                CYCLE_COLLECTOR_SSCC,
                ALLOCATOR_SLAB,
                COMPACT_LIST_ON,
            );
            runtime_counters_reset();
            runtime_counters_set_enabled(true);
            talqor_rt_configure_sscc(0, 0);
            talqor_rt_configure_sscc_ext(0, GC_ADJ_CSR);

            const LIST_DEPTH: usize = 250_000;
            let mut head = talqor_list_with_capacity(1);
            for _ in 1..LIST_DEPTH {
                let outer = talqor_list_with_capacity(1);
                talqor_list_push(outer, TAG_LIST, head);
                talqor_arc_release(TAG_LIST, head);
                head = outer;
            }
            talqor_arc_release(TAG_LIST, head);
            assert_eq!(LIVE_CYCLE_CAPABLE_OBJECTS.with(Cell::get), 0);

            let snap = runtime_counters_snapshot();
            runtime_counters_set_enabled(false);
            assert_eq!(snap.gc_collects, 0, "{snap:?}");
            assert_eq!(snap.purple_enqueued, 0, "{snap:?}");
            assert_eq!(snap.allocation_count, snap.arc_deallocations, "{snap:?}");
        }

        // 3. 50,000-deep alternating mixed container chain:
        //    TAG_OBJECT -> TAG_LIST -> TAG_TUPLE -> TAG_DICT -> TAG_CLOSURE -> TAG_OBJECT ...
        {
            let _cfg = TestRuntimeConfigGuard::set(
                CYCLE_COLLECTOR_SSCC,
                ALLOCATOR_SLAB,
                COMPACT_LIST_ON,
            );
            runtime_counters_reset();
            runtime_counters_set_enabled(true);
            talqor_rt_configure_sscc(0, 0);
            talqor_rt_configure_sscc_ext(0, GC_ADJ_CSR);

            const ROUNDS: usize = 10_000; // 50,000 nested containers
            let holder_meta: [i64; 5] = [791, 1, META_MAY_CYCLE, 0, TAG_CLOSURE];
            let holder_meta_ptr = holder_meta.as_ptr() as i64;
            let key = string_ptr("k");

            let mut cur_tag = TAG_NONE;
            let mut cur_ptr: i64 = 0;
            for _ in 0..ROUNDS {
                let clo = talqor_closure_new(0, 1);
                if cur_ptr != 0 {
                    talqor_closure_set_env(clo, 0, cur_ptr);
                    talqor_closure_set_env_tag(clo, 0, cur_tag);
                    talqor_arc_release(cur_tag, cur_ptr);
                }
                let obj = talqor_obj_alloc_meta(holder_meta_ptr);
                talqor_intrinsic_obj_store_ptr(obj, 24, TAG_CLOSURE, clo, 0, 1);

                let dict = talqor_dict_new();
                talqor_dict_set(dict, key, TAG_OBJECT, obj);
                talqor_arc_release(TAG_OBJECT, obj);

                let tup = talqor_tuple_new(1);
                talqor_tuple_set(tup, 0, TAG_DICT, dict);
                talqor_arc_release(TAG_DICT, dict);

                let list = talqor_list_with_capacity(1);
                talqor_list_push(list, TAG_TUPLE, tup);
                talqor_arc_release(TAG_TUPLE, tup);

                cur_tag = TAG_LIST;
                cur_ptr = list;
            }
            talqor_arc_release(TAG_STRING, key);
            talqor_arc_release(cur_tag, cur_ptr);
            assert_eq!(LIVE_CYCLE_CAPABLE_OBJECTS.with(Cell::get), 0);

            let snap = runtime_counters_snapshot();
            runtime_counters_set_enabled(false);
            assert_eq!(snap.gc_collects, 0, "{snap:?}");
            assert_eq!(snap.allocation_count, snap.arc_deallocations, "{snap:?}");
        }

        // 4. 200,000-node chain under BR-Adaptive + Slab (verifying non-SSCC path parity).
        {
            let _cfg = TestRuntimeConfigGuard::set(
                CYCLE_COLLECTOR_BR_ADAPTIVE,
                ALLOCATOR_SLAB,
                COMPACT_LIST_ON,
            );
            runtime_counters_reset();
            runtime_counters_set_enabled(true);

            const BR_DEPTH: usize = 200_000;
            let node_meta: [i64; 5] = [792, 1, META_MAY_CYCLE, 0, TAG_OBJECT];
            let node_meta_ptr = node_meta.as_ptr() as i64;
            let mut head: i64 = 0;
            for _ in 0..BR_DEPTH {
                let n = talqor_obj_alloc_meta(node_meta_ptr);
                if head != 0 {
                    talqor_intrinsic_obj_store_ptr(n, 24, TAG_OBJECT, head, 0, 1);
                }
                head = n;
            }
            talqor_arc_release(TAG_OBJECT, head);
            assert_eq!(LIVE_CYCLE_CAPABLE_OBJECTS.with(Cell::get), 0);

            let snap = runtime_counters_snapshot();
            runtime_counters_set_enabled(false);
            assert_eq!(snap.gc_collects, 0, "{snap:?}");
            assert_eq!(snap.purple_enqueued, 0, "{snap:?}");
            assert_eq!(snap.allocation_count, BR_DEPTH as u64, "{snap:?}");
            assert_eq!(snap.allocation_count, snap.arc_deallocations, "{snap:?}");
        }

        // 5. Compressed-SCC duplicate edge + surviving child + deep acyclic Step 3d cascade bridge:
        //    - Compressed parent `P` holds duplicate refs to `C` (`rc=2`) and 1 ref to surviving
        //      cycle `D` (`rc=2`): dropping `P` witnesses `D` in `S_NEW`, frees `C` cleanly with
        //      zero stale witness in `S_NEW`, and reclaims `D` on Major GC.
        //    - Bridged cycle `K1 -> 15,000 acyclic bridge nodes -> K2`: single Major GC Step 3d
        //      releases the 15,000-deep bridge iteratively while feeding `K2` into dirty seeds!
        {
            let _cfg = TestRuntimeConfigGuard::set(
                CYCLE_COLLECTOR_SSCC,
                ALLOCATOR_SLAB,
                COMPACT_LIST_ON,
            );
            runtime_counters_reset();
            runtime_counters_set_enabled(true);
            talqor_rt_configure_sscc(1, 0);
            talqor_rt_configure_sscc_ext(0, GC_ADJ_CSR);

            let triple_meta: [i64; 7] = [
                793,
                3,
                META_MAY_CYCLE,
                0,
                TAG_OBJECT,
                TAG_OBJECT,
                TAG_OBJECT,
            ];
            let triple_meta_ptr = triple_meta.as_ptr() as i64;
            let p = talqor_obj_alloc_meta(triple_meta_ptr);
            let c = talqor_obj_alloc_meta(triple_meta_ptr);
            let d = talqor_obj_alloc_meta(triple_meta_ptr);
            talqor_intrinsic_obj_store_ptr(p, 24, TAG_OBJECT, c, ARC_STORE_FLAG_RETAIN_NEW, 1);
            talqor_intrinsic_obj_store_ptr(p, 32, TAG_OBJECT, c, ARC_STORE_FLAG_RETAIN_NEW, 1);
            talqor_intrinsic_obj_store_ptr(p, 40, TAG_OBJECT, d, ARC_STORE_FLAG_RETAIN_NEW, 1);
            talqor_intrinsic_obj_store_ptr(d, 24, TAG_OBJECT, d, ARC_STORE_FLAG_RETAIN_NEW, 1);
            talqor_arc_release(TAG_OBJECT, c); // c.rc == 2 (both from p)
            talqor_arc_release(TAG_OBJECT, d); // d.rc == 2 (from p and self)
            unsafe {
                set_node_in_compressed_scc(TAG_OBJECT, p, true);
            }
            talqor_arc_release(TAG_OBJECT, p);
            // `c` was freed iteratively (must NOT be in S_NEW); `d` survived (MUST be witnessed).
            SSCC_STATE.with(|s| {
                let st = s.borrow();
                assert!(!st.s_new.contains((TAG_OBJECT, c as usize)));
                assert!(st.s_new.contains((TAG_OBJECT, d as usize)));
            });
            assert_eq!(talqor_gc_collect(), 1); // reclaims `d`

            // Deep acyclic bridge (`K1 -> 15,000 bridges -> K2`) under dirty-seed CSR cascade.
            talqor_rt_configure_sscc(0, 0);
            let bridge_meta: [i64; 5] = [794, 1, 0, 0, TAG_OBJECT];
            let bridge_meta_ptr = bridge_meta.as_ptr() as i64;
            let k1 = talqor_obj_alloc_meta(triple_meta_ptr);
            let k2 = talqor_obj_alloc_meta(triple_meta_ptr);
            talqor_intrinsic_obj_store_ptr(k1, 24, TAG_OBJECT, k1, ARC_STORE_FLAG_RETAIN_NEW, 1);
            talqor_sscc_record_witness(TAG_OBJECT, k1);
            talqor_intrinsic_obj_store_ptr(k2, 24, TAG_OBJECT, k2, ARC_STORE_FLAG_RETAIN_NEW, 1);
            talqor_sscc_record_witness(TAG_OBJECT, k2);
            let mut bridge_head = k2;
            for _ in 0..15_000 {
                let b = talqor_obj_alloc_meta(bridge_meta_ptr);
                talqor_intrinsic_obj_store_ptr(b, 24, TAG_OBJECT, bridge_head, 0, 1);
                bridge_head = b;
            }
            talqor_intrinsic_obj_store_ptr(k1, 32, TAG_OBJECT, bridge_head, 0, 1);
            // Promote both cycles to S_OLD while `k1` is rooted.
            assert_eq!(talqor_gc_collect(), 0);
            // Drop `k1`: single Major GC reclaims K1, iteratively drops 15,000 bridges, dirty-seeds K2, reclaims K2!
            talqor_arc_release(TAG_OBJECT, k1);
            assert_eq!(talqor_gc_collect(), 2);
            assert_eq!(LIVE_CYCLE_CAPABLE_OBJECTS.with(Cell::get), 0);

            let snap = runtime_counters_snapshot();
            runtime_counters_set_enabled(false);
            assert_eq!(snap.purple_enqueued, 0, "{snap:?}");
            assert_eq!(snap.allocation_count, snap.arc_deallocations, "{snap:?}");
        }
    }

    #[test]
    fn phase40f_e2e_deep_chain_drop_no_stack_overflow() {
        let _lock = runtime_counter_test_lock();
        let src = r#"
class Node {
    next: Node? = none
    val: int = 0
}

fn build_and_drop_chain(n: int) -> int {
    let head: Node? = none
    let i = 0
    while i < n {
        head = Node(head, i)
        i = i + 1
    }
    if head != none {
        return head.val
    }
    return -1
}

let last = build_and_drop_chain(250000)
if last != 249999 {
    raise "unexpected tail val"
}
"#;
        let mut opts = crate::CompilationOptions::run_defaults();
        opts.runtime.cycle_collector = crate::CycleCollectorMode::Sscc;
        opts.runtime.allocator = crate::AllocatorMode::Slab;
        runtime_counters_reset();
        runtime_counters_set_enabled(true);
        let res = crate::run_source_with_options(src, opts);
        let snap = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        assert!(res.is_ok(), "deep chain e2e run failed: {:?}", res);
        assert_eq!(snap.gc_collects, 0, "pure acyclic chain must take 0 GC collects: {snap:?}");
        assert_eq!(snap.purple_enqueued, 0, "{snap:?}");
        assert!(snap.allocation_count >= 250_000, "{snap:?}");
        assert_eq!(snap.allocation_count, snap.arc_deallocations, "{snap:?}");
    }

    struct TestVerifyFullRescanGuard {
        prev: bool,
    }

    impl TestVerifyFullRescanGuard {
        fn enable() -> Self {
            let prev = runtime_sscc_verify_full_rescan();
            runtime_set_sscc_verify_full_rescan(true);
            runtime_reset_sscc_verify_full_rescan_runs();
            Self { prev }
        }
    }

    impl Drop for TestVerifyFullRescanGuard {
        fn drop(&mut self) {
            runtime_set_sscc_verify_full_rescan(self.prev);
        }
    }

    fn alloc_object_chain(meta_ptr: i64, len: usize) -> i64 {
        let mut head: i64 = 0;
        for _ in 0..len {
            let n = talqor_obj_alloc_meta(meta_ptr);
            if head != 0 {
                talqor_intrinsic_obj_store_ptr(n, 24, TAG_OBJECT, head, 0, 1);
            }
            head = n;
        }
        head
    }

    #[test]
    fn phase5a_a1_defer_gate_precedence_and_nesting() {
        let _lock = runtime_counter_test_lock();
        let node_meta: [i64; 5] = [801, 1, META_MAY_CYCLE, 0, TAG_OBJECT];
        let node_meta_ptr = node_meta.as_ptr() as i64;

        for compress_fvs in [0i64, 1i64] {
            let _cfg = TestRuntimeConfigGuard::set(
                CYCLE_COLLECTOR_SSCC,
                ALLOCATOR_SLAB,
                COMPACT_LIST_ON,
            );
            let _verify = TestVerifyFullRescanGuard::enable();
            runtime_counters_reset();
            runtime_counters_set_enabled(true);
            talqor_rt_configure_sscc(0, 0);
            talqor_rt_configure_sscc_ext(compress_fvs, GC_ADJ_CSR);

            // Live 2-cycle promoted to S_OLD, then unrooted (unreachable old garbage).
            let x = talqor_obj_alloc_meta(node_meta_ptr);
            let y = talqor_obj_alloc_meta(node_meta_ptr);
            talqor_intrinsic_obj_store_ptr(x, 24, TAG_OBJECT, y, ARC_STORE_FLAG_RETAIN_NEW, 1);
            talqor_sscc_record_witness(TAG_OBJECT, x);
            talqor_intrinsic_obj_store_ptr(y, 24, TAG_OBJECT, x, ARC_STORE_FLAG_RETAIN_NEW, 1);
            talqor_sscc_record_witness(TAG_OBJECT, y);
            assert_eq!(talqor_gc_collect(), 0);
            talqor_arc_release(TAG_OBJECT, x);
            talqor_arc_release(TAG_OBJECT, y);

            // Unreachable self-cycle in S_NEW.
            let u = talqor_obj_alloc_meta(node_meta_ptr);
            talqor_intrinsic_obj_store_ptr(u, 24, TAG_OBJECT, u, 0, 1);
            talqor_sscc_record_witness(TAG_OBJECT, u);

            let majors_before = SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed);
            let minors_before = SSCC_MINOR_COLLECTS.load(Ordering::Relaxed);
            let runs_before = runtime_sscc_verify_full_rescan_runs();

            {
                let _outer = GcDeferGuard::enter();
                assert_eq!(GC_DEFER_DEPTH.with(Cell::get), 1);
                assert!(!can_run_gc_now());

                request_auto_gc(PendingGcKind::Minor);
                assert_eq!(PENDING_GC_KIND.with(Cell::get), PendingGcKind::Minor);
                assert_eq!(SSCC_MINOR_COLLECTS.load(Ordering::Relaxed), minors_before);

                {
                    let _inner = GcDeferGuard::enter();
                    assert_eq!(GC_DEFER_DEPTH.with(Cell::get), 2);
                    // Explicit Major GC while deferred must return 0 and upgrade pending Minor -> Major.
                    assert_eq!(talqor_gc_collect(), 0);
                    assert_eq!(PENDING_GC_KIND.with(Cell::get), PendingGcKind::Major);
                    // Subsequent Minor request must NEVER downgrade Major.
                    request_auto_gc(PendingGcKind::Minor);
                    assert_eq!(PENDING_GC_KIND.with(Cell::get), PendingGcKind::Major);
                    assert_eq!(SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed), majors_before);
                    assert_eq!(SSCC_MINOR_COLLECTS.load(Ordering::Relaxed), minors_before);
                }

                // Inner exit must NOT flush while outer guard is still active.
                assert_eq!(GC_DEFER_DEPTH.with(Cell::get), 1);
                assert_eq!(PENDING_GC_KIND.with(Cell::get), PendingGcKind::Major);
                assert_eq!(SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed), majors_before);
            }

            // Outermost exit flushes Major GC once and verifies full rescan.
            assert_eq!(GC_DEFER_DEPTH.with(Cell::get), 0);
            assert_eq!(PENDING_GC_KIND.with(Cell::get), PendingGcKind::None);
            assert_eq!(SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed), majors_before + 1);
            assert_eq!(SSCC_MINOR_COLLECTS.load(Ordering::Relaxed), minors_before);
            assert_eq!(runtime_sscc_verify_full_rescan_runs(), runs_before + 1);
            assert_eq!(LIVE_CYCLE_CAPABLE_OBJECTS.with(Cell::get), 0);

            let snap = runtime_counters_snapshot();
            runtime_counters_set_enabled(false);
            assert_eq!(snap.gc_cycles_reclaimed, 3, "compress_fvs={compress_fvs}: {snap:?}");
            assert_eq!(snap.purple_enqueued, 0, "{snap:?}");
            assert_eq!(snap.allocation_count, snap.arc_deallocations, "{snap:?}");
        }
    }

    #[test]
    fn phase5a_a1_forced_threshold_mid_store_shrinking_l_and_composites() {
        let _lock = runtime_counter_test_lock();
        let node_meta: [i64; 5] = [802, 1, META_MAY_CYCLE, 0, TAG_OBJECT];
        let node_meta_ptr = node_meta.as_ptr() as i64;
        let struct_meta: [i64; 5] = [803, 1, META_IS_STRUCTURE | META_MAY_CYCLE, 0, TAG_OBJECT];
        let struct_meta_ptr = struct_meta.as_ptr() as i64;

        for compress_fvs in [0i64, 1i64] {
            let _cfg = TestRuntimeConfigGuard::set(
                CYCLE_COLLECTOR_SSCC,
                ALLOCATOR_SLAB,
                COMPACT_LIST_ON,
            );
            let _verify = TestVerifyFullRescanGuard::enable();
            runtime_counters_reset();
            runtime_counters_set_enabled(true);
            talqor_rt_configure_sscc(0, 0);
            talqor_rt_configure_sscc_ext(compress_fvs, GC_ADJ_CSR);

            // (a) Cycle-closing StoreMove (`u.s = move(u)`) hitting exact Minor threshold 4095 -> 4096.
            let mut dummies = Vec::with_capacity(SSCC_MIN_THRESHOLD - 1);
            for _ in 0..(SSCC_MIN_THRESHOLD - 1) {
                let d = talqor_obj_alloc_meta(node_meta_ptr);
                talqor_sscc_record_witness(TAG_OBJECT, d);
                dummies.push(d);
            }
            assert_eq!(SSCC_MINOR_COLLECTS.load(Ordering::Relaxed), 0);
            let u_minor = talqor_obj_alloc_meta(node_meta_ptr);
            talqor_intrinsic_obj_store_ptr(u_minor, 24, TAG_OBJECT, u_minor, 0, 1);
            assert_eq!(SSCC_MINOR_COLLECTS.load(Ordering::Relaxed), 0);
            talqor_sscc_record_witness(TAG_OBJECT, u_minor);
            assert_eq!(SSCC_MINOR_COLLECTS.load(Ordering::Relaxed), 1);
            assert_eq!(
                LIVE_CYCLE_CAPABLE_OBJECTS.with(Cell::get),
                SSCC_MIN_THRESHOLD - 1,
                "u_minor self-cycle must be reclaimed by Minor GC triggered after mu_5 (compress_fvs={compress_fvs})"
            );
            for d in dummies {
                talqor_arc_release(TAG_OBJECT, d);
            }
            assert_eq!(LIVE_CYCLE_CAPABLE_OBJECTS.with(Cell::get), 0);

            // (b) & (c) Overwriting old 4,500-node chain via StoreMove (`u.s = move(u)`) shrinks `L`
            //     mid-mu_4 so `needs_major` flips false -> true BEFORE mu_5 records `u`.
            let anchor = talqor_obj_alloc_meta(node_meta_ptr);
            talqor_intrinsic_obj_store_ptr(anchor, 24, TAG_OBJECT, anchor, ARC_STORE_FLAG_RETAIN_NEW, 1);
            talqor_sscc_record_witness(TAG_OBJECT, anchor);
            assert_eq!(talqor_gc_collect(), 0); // anchor promoted to S_OLD

            let mut pad = Vec::with_capacity(6500);
            for _ in 0..6500 {
                pad.push(talqor_obj_alloc_meta(node_meta_ptr));
            }
            let old_chain = alloc_object_chain(node_meta_ptr, 4500);
            let u = talqor_obj_alloc_meta(node_meta_ptr);
            // Move old_chain into u.slot[0] (does NOT witness u; u stays unbuffered).
            talqor_intrinsic_obj_store_ptr(u, 24, TAG_OBJECT, old_chain, 0, 1);
            assert_eq!(LIVE_CYCLE_CAPABLE_OBJECTS.with(Cell::get), 1 + 6500 + 4500 + 1);
            // T_major(1, 11002) = 5501 > 4500 >= T_major(1, 6502) = 4096.
            SSCC_STATE.with(|s| s.borrow_mut().cycle_allocs_since_major = 4500);
            assert!(!SSCC_STATE.with(|s| s.borrow().needs_major(11002)));
            assert!(SSCC_STATE.with(|s| s.borrow().needs_major(6502)));

            let majors_before = SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed);
            let runs_before = runtime_sscc_verify_full_rescan_runs();
            // StoreMove `u.s = move(u)`: mu_4 frees 4,500-node `old_chain`, shrinking L to 6,502!
            talqor_intrinsic_obj_store_ptr(u, 24, TAG_OBJECT, u, 0, 1);
            assert_eq!(
                SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed),
                majors_before,
                "Axiom A1 violation: Major GC fired before mu_5! (compress_fvs={compress_fvs})"
            );
            assert_eq!(PENDING_GC_KIND.with(Cell::get), PendingGcKind::Major);
            assert_eq!(GC_DEFER_DEPTH.with(Cell::get), 0);
            assert_eq!(ARC_RELEASE_DEPTH.with(Cell::get), 0);
            unsafe {
                assert_eq!((*(u as *const TalqorObjectHeader)).ref_count, 1);
            }
            // mu_5: witness `u`, then flush pending Major GC strictly after WF(sigma') holds!
            talqor_sscc_record_witness(TAG_OBJECT, u);
            assert_eq!(PENDING_GC_KIND.with(Cell::get), PendingGcKind::None);
            assert_eq!(SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed), majors_before + 1);
            assert_eq!(runtime_sscc_verify_full_rescan_runs(), runs_before + 1);
            assert_eq!(
                LIVE_CYCLE_CAPABLE_OBJECTS.with(Cell::get),
                6501,
                "u self-cycle must be reclaimed after mu_5 flush (compress_fvs={compress_fvs})"
            );

            // (b2) Same shrinking-L trap crossing `needs_minor` mid-mu_4 before mu_5.
            let old_chain2 = alloc_object_chain(node_meta_ptr, 4500);
            let u2 = talqor_obj_alloc_meta(node_meta_ptr);
            talqor_intrinsic_obj_store_ptr(u2, 24, TAG_OBJECT, old_chain2, 0, 1);
            for &p in &pad[..4500] {
                talqor_sscc_record_witness(TAG_OBJECT, p);
            }
            SSCC_STATE.with(|s| s.borrow_mut().cycle_allocs_since_major = 0);
            let minors_before = SSCC_MINOR_COLLECTS.load(Ordering::Relaxed);
            talqor_intrinsic_obj_store_ptr(u2, 24, TAG_OBJECT, u2, 0, 1);
            assert_eq!(
                SSCC_MINOR_COLLECTS.load(Ordering::Relaxed),
                minors_before,
                "Axiom A1 violation: Minor GC fired before mu_5! (compress_fvs={compress_fvs})"
            );
            assert_eq!(PENDING_GC_KIND.with(Cell::get), PendingGcKind::Minor);
            talqor_sscc_record_witness(TAG_OBJECT, u2);
            assert_eq!(PENDING_GC_KIND.with(Cell::get), PendingGcKind::None);
            assert_eq!(SSCC_MINOR_COLLECTS.load(Ordering::Relaxed), minors_before + 1);
            assert_eq!(LIVE_CYCLE_CAPABLE_OBJECTS.with(Cell::get), 6501);

            for p in pad {
                talqor_arc_release(TAG_OBJECT, p);
            }

            // (c2) Composite allocation/clone helpers crossing exact Major threshold mid-macro-step:
            //      `talqor_obj_clone`, `talqor_list_clone_to_dynamic`, `talqor_list_clone_to_typed`,
            //      `talqor_list_slice`, `talqor_struct_box_meta`, `talqor_iter_end`.
            let src_obj = talqor_obj_alloc_meta(node_meta_ptr);
            let child_obj = talqor_obj_alloc_meta(node_meta_ptr);
            talqor_intrinsic_obj_store_ptr(src_obj, 24, TAG_OBJECT, child_obj, ARC_STORE_FLAG_RETAIN_NEW, 1);
            let dyn_list = talqor_list_new();
            talqor_list_push(dyn_list, TAG_OBJECT, child_obj);
            let nested_inner = talqor_list_new();
            talqor_list_push(nested_inner, TAG_OBJECT, child_obj);
            let nested_outer = talqor_list_new();
            talqor_list_push(nested_outer, TAG_LIST, nested_inner);
            talqor_arc_release(TAG_LIST, nested_inner);

            let set_major_minus_one = || {
                let live = LIVE_CYCLE_CAPABLE_OBJECTS.with(Cell::get);
                let s_old = SSCC_STATE.with(|s| s.borrow().s_old.len());
                let thresh = sscc_major_threshold(s_old, live + 1);
                SSCC_STATE.with(|s| s.borrow_mut().cycle_allocs_since_major = thresh - 1);
            };

            let spawn_old_garbage = || {
                let g = talqor_obj_alloc_meta(node_meta_ptr);
                talqor_intrinsic_obj_store_ptr(g, 24, TAG_OBJECT, g, ARC_STORE_FLAG_RETAIN_NEW, 1);
                talqor_sscc_record_witness(TAG_OBJECT, g);
                assert_eq!(talqor_gc_collect(), 0);
                talqor_arc_release(TAG_OBJECT, g);
            };

            // 1. talqor_obj_clone at T_major - 1
            spawn_old_garbage();
            set_major_minus_one();
            let mb = SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed);
            let cloned_obj = talqor_obj_clone(src_obj);
            assert_eq!(SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed), mb + 1);
            assert_eq!(GC_DEFER_DEPTH.with(Cell::get), 0);
            talqor_arc_release(TAG_OBJECT, cloned_obj);

            // 2. talqor_list_clone_to_typed at T_major - 1
            spawn_old_garbage();
            set_major_minus_one();
            let mb = SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed);
            let cloned_typed = talqor_list_clone_to_typed(
                dyn_list,
                pack_typed_list_elem_spec(TAG_OBJECT, false, 802),
            );
            assert_eq!(SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed), mb + 1);
            talqor_arc_release(TAG_LIST, cloned_typed);

            // 3. talqor_list_clone_to_dynamic (nested list!) at T_major - 1
            spawn_old_garbage();
            set_major_minus_one();
            let mb = SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed);
            let cloned_dyn = talqor_list_clone_to_dynamic(nested_outer);
            assert_eq!(SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed), mb + 1);
            talqor_arc_release(TAG_LIST, cloned_dyn);

            // 4. talqor_list_slice at T_major - 1
            spawn_old_garbage();
            set_major_minus_one();
            let mb = SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed);
            let sliced = talqor_list_slice(dyn_list, 0, 1);
            assert_eq!(SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed), mb + 1);
            talqor_arc_release(TAG_LIST, sliced);

            // 5. talqor_struct_box_meta at T_major - 1
            spawn_old_garbage();
            set_major_minus_one();
            let mb = SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed);
            let stack_struct: [i64; 1] = [child_obj];
            let boxed = talqor_struct_box_meta(stack_struct.as_ptr() as i64, struct_meta_ptr);
            assert_eq!(SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed), mb + 1);
            talqor_arc_release(TAG_OBJECT, boxed);

            // 6. talqor_iter_end at T_major - 1
            spawn_old_garbage();
            set_major_minus_one();
            let mb = SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed);
            talqor_iter_begin();
            talqor_arc_retain(TAG_OBJECT, child_obj);
            talqor_iter_yield(TAG_OBJECT, child_obj);
            let it = talqor_iter_end();
            assert_eq!(SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed), mb + 1);
            talqor_arc_release(TAG_ITERATOR, it);

            talqor_arc_release(TAG_LIST, nested_outer);
            talqor_arc_release(TAG_LIST, dyn_list);
            talqor_arc_release(TAG_OBJECT, src_obj);
            talqor_arc_release(TAG_OBJECT, child_obj);
            talqor_arc_release(TAG_OBJECT, anchor);
            assert_eq!(talqor_gc_collect(), 1); // reclaims anchor
            assert_eq!(LIVE_CYCLE_CAPABLE_OBJECTS.with(Cell::get), 0);

            let snap = runtime_counters_snapshot();
            runtime_counters_set_enabled(false);
            assert_eq!(snap.purple_enqueued, 0, "{snap:?}");
            assert_eq!(
                snap.allocation_count, snap.arc_deallocations,
                "compress_fvs={compress_fvs}: {snap:?}"
            );
        }
    }

    #[test]
    fn phase5a_a1_weak_containers_inline_mut_and_task_at_threshold() {
        let _lock = runtime_counter_test_lock();
        let node_meta: [i64; 5] = [804, 1, META_MAY_CYCLE, 0, TAG_OBJECT];
        let node_meta_ptr = node_meta.as_ptr() as i64;
        let weak_holder_meta: [i64; 5] = [805, 1, 0, 0, SLOT_TAG_WEAK];
        let weak_holder_meta_ptr = weak_holder_meta.as_ptr() as i64;

        for compress_fvs in [0i64, 1i64] {
            let _cfg = TestRuntimeConfigGuard::set(
                CYCLE_COLLECTOR_SSCC,
                ALLOCATOR_SLAB,
                COMPACT_LIST_ON,
            );
            let _verify = TestVerifyFullRescanGuard::enable();
            runtime_counters_reset();
            runtime_counters_set_enabled(true);
            talqor_rt_configure_sscc(0, 0);
            talqor_rt_configure_sscc_ext(compress_fvs, GC_ADJ_CSR);

            // (d) WeakDowngrade / WeakUpgrade / talqor_obj_store_weak around automatic Major threshold.
            let x = talqor_obj_alloc_meta(node_meta_ptr);
            let y = talqor_obj_alloc_meta(node_meta_ptr);
            talqor_intrinsic_obj_store_ptr(x, 24, TAG_OBJECT, y, ARC_STORE_FLAG_RETAIN_NEW, 1);
            talqor_sscc_record_witness(TAG_OBJECT, x);
            talqor_intrinsic_obj_store_ptr(y, 24, TAG_OBJECT, x, ARC_STORE_FLAG_RETAIN_NEW, 1);
            talqor_sscc_record_witness(TAG_OBJECT, y);
            assert_eq!(talqor_gc_collect(), 0); // promoted to S_OLD

            let holder = talqor_obj_alloc_meta(weak_holder_meta_ptr);
            talqor_obj_store_weak(holder, 24, x, 1);
            let w_x = talqor_weak_downgrade(x);
            talqor_arc_release(TAG_OBJECT, x);
            talqor_arc_release(TAG_OBJECT, y);

            // Upgrade right before crossing Major threshold -> rescues {x, y} across automatic Major GC!
            let rescued = talqor_weak_load(w_x);
            assert_eq!(rescued, x);
            let live = LIVE_CYCLE_CAPABLE_OBJECTS.with(Cell::get);
            let s_old = SSCC_STATE.with(|s| s.borrow().s_old.len());
            SSCC_STATE.with(|s| {
                s.borrow_mut().cycle_allocs_since_major = sscc_major_threshold(s_old, live + 1) - 1;
            });
            let mb = SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed);
            let trigger1 = talqor_obj_alloc_meta(node_meta_ptr);
            assert_eq!(SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed), mb + 1);
            talqor_arc_release(TAG_OBJECT, trigger1);
            let check_alive = talqor_obj_load_weak(holder, 24, 1);
            assert_eq!(check_alive, x);
            talqor_arc_release(TAG_OBJECT, check_alive);

            // Drop rescued strong ref, cross Major threshold -> {x, y} reclaimed and weak CB invalidated!
            talqor_arc_release(TAG_OBJECT, rescued);
            let live2 = LIVE_CYCLE_CAPABLE_OBJECTS.with(Cell::get);
            let s_old2 = SSCC_STATE.with(|s| s.borrow().s_old.len());
            SSCC_STATE.with(|s| {
                s.borrow_mut().cycle_allocs_since_major = sscc_major_threshold(s_old2, live2 + 1) - 1;
            });
            let mb2 = SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed);
            let trigger2 = talqor_obj_alloc_meta(node_meta_ptr);
            assert_eq!(SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed), mb2 + 1);
            talqor_arc_release(TAG_OBJECT, trigger2);
            assert_eq!(talqor_weak_load(w_x), 0);
            assert_eq!(talqor_obj_load_weak(holder, 24, 1), 0);
            talqor_obj_store_weak(holder, 24, 0, 1);
            talqor_arc_release(TAG_WEAK, w_x);
            talqor_arc_release(TAG_OBJECT, holder);

            // (e) List, TypedList (StoreMove), and Dict cycle-closing writes at shrinking-L Major threshold.
            let anchor = talqor_obj_alloc_meta(node_meta_ptr);
            talqor_intrinsic_obj_store_ptr(anchor, 24, TAG_OBJECT, anchor, ARC_STORE_FLAG_RETAIN_NEW, 1);
            talqor_sscc_record_witness(TAG_OBJECT, anchor);
            assert_eq!(talqor_gc_collect(), 0); // anchor in S_OLD

            let mut pad = Vec::with_capacity(6500);
            for _ in 0..6500 {
                pad.push(talqor_obj_alloc_meta(node_meta_ptr));
            }

            // (e1) Dynamic List (`talqor_list_set`)
            {
                let old_chain = alloc_object_chain(node_meta_ptr, 4500);
                let lst = talqor_list_new();
                talqor_list_push(lst, TAG_OBJECT, old_chain);
                talqor_arc_release(TAG_OBJECT, old_chain);
                SSCC_STATE.with(|s| s.borrow_mut().cycle_allocs_since_major = 4500);
                let mb = SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed);
                talqor_list_set(lst, 0, TAG_LIST, lst);
                assert_eq!(SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed), mb);
                assert_eq!(PENDING_GC_KIND.with(Cell::get), PendingGcKind::Major);
                talqor_sscc_record_witness(TAG_LIST, lst);
                assert_eq!(PENDING_GC_KIND.with(Cell::get), PendingGcKind::None);
                assert_eq!(SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed), mb + 1);
                assert!(SSCC_STATE.with(|s| s.borrow().s_old.contains((TAG_LIST, lst as usize))));
                talqor_arc_release(TAG_LIST, lst);
                assert_eq!(talqor_gc_collect(), 1);
            }

            // (e2) TypedList (`talqor_intrinsic_typed_list_store_ptr` with StoreMove `tlist[0] = move(tlist)`)
            {
                SSCC_STATE.with(|s| s.borrow_mut().cycle_allocs_since_major = 0);
                let tlist = talqor_typed_list_with_capacity(TAG_LIST, 1);
                let mut lchain = talqor_typed_list_with_capacity(TAG_LIST, 1);
                for _ in 1..4500 {
                    let outer = talqor_typed_list_with_capacity(TAG_LIST, 1);
                    talqor_typed_list_push_ptr(outer, TAG_LIST, lchain, 0);
                    lchain = outer;
                }
                talqor_typed_list_push_ptr(tlist, TAG_LIST, lchain, 0);
                SSCC_STATE.with(|s| s.borrow_mut().cycle_allocs_since_major = 4500);
                let mb = SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed);
                // StoreMove `tlist[0] = move(tlist)`: drops 4,500-node `lchain`, makes `tlist` unrooted!
                talqor_intrinsic_typed_list_store_ptr(tlist, 0, TAG_LIST, tlist, 0, 1);
                assert_eq!(SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed), mb);
                assert_eq!(PENDING_GC_KIND.with(Cell::get), PendingGcKind::Major);
                talqor_sscc_record_witness(TAG_LIST, tlist);
                assert_eq!(PENDING_GC_KIND.with(Cell::get), PendingGcKind::None);
                assert_eq!(SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed), mb + 1);
                assert_eq!(LIVE_CYCLE_CAPABLE_OBJECTS.with(Cell::get), 6501);
            }

            // (e3) Dict (`talqor_dict_set`)
            {
                let key = string_ptr("self");
                let old_chain = alloc_object_chain(node_meta_ptr, 4500);
                let dict = talqor_dict_new();
                talqor_dict_set(dict, key, TAG_OBJECT, old_chain);
                talqor_arc_release(TAG_OBJECT, old_chain);
                SSCC_STATE.with(|s| s.borrow_mut().cycle_allocs_since_major = 4500);
                let mb = SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed);
                talqor_dict_set(dict, key, TAG_DICT, dict);
                assert_eq!(SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed), mb);
                assert_eq!(PENDING_GC_KIND.with(Cell::get), PendingGcKind::Major);
                talqor_sscc_record_witness(TAG_DICT, dict);
                assert_eq!(PENDING_GC_KIND.with(Cell::get), PendingGcKind::None);
                assert_eq!(SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed), mb + 1);
                assert!(SSCC_STATE.with(|s| s.borrow().s_old.contains((TAG_DICT, dict as usize))));
                talqor_arc_release(TAG_STRING, key);
                talqor_arc_release(TAG_DICT, dict);
                assert_eq!(talqor_gc_collect(), 1);
            }

            // (f) `talqor_task_propagate_error` A1 deferral on shrinking-L Major threshold.
            {
                let old_chain = alloc_object_chain(node_meta_ptr, 4500);
                let parent = talqor_task_new(0, 0, 0);
                let child = talqor_task_new(0, 0, 0);
                unsafe {
                    let pt = &mut *(parent as *mut TalqorTask);
                    pt.error_tag = TAG_OBJECT;
                    pt.error_val = old_chain;
                    let ct = &mut *(child as *mut TalqorTask);
                    ct.status = TASK_ERROR;
                    ct.error_tag = TAG_TASK;
                    ct.error_val = parent;
                    talqor_arc_retain(TAG_TASK, parent);
                }
                talqor_task_set_awaiting(parent, child); // transfers `child` ref to `parent.awaiting`
                SSCC_STATE.with(|s| s.borrow_mut().cycle_allocs_since_major = 4500);
                let mb = SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed);
                talqor_task_propagate_error(parent);
                assert_eq!(PENDING_GC_KIND.with(Cell::get), PendingGcKind::None);
                assert_eq!(SSCC_MAJOR_COLLECTS.load(Ordering::Relaxed), mb + 1);
                assert!(SSCC_STATE.with(|s| s.borrow().s_old.contains((TAG_TASK, parent as usize))));
                talqor_arc_release(TAG_TASK, parent);
                assert_eq!(talqor_gc_collect(), 1);
            }

            // (g) `talqor_sscc_enter_inline_mut` pins host root across nested GC in Base SSCC & DFS-FVS.
            {
                let host = talqor_obj_alloc_meta(node_meta_ptr);
                talqor_sscc_enter_inline_mut(host, 0, 1);
                // Nested Major GC while `host` is still acyclic must re-pin `host` in S_NEW!
                assert_eq!(talqor_gc_collect(), 0);
                assert!(SSCC_STATE.with(|s| s.borrow().contains_any((TAG_OBJECT, host as usize))));
                // Interior store closes self-cycle without a separate post-store witness call.
                talqor_intrinsic_obj_store_ptr(
                    host,
                    24,
                    TAG_OBJECT,
                    host,
                    ARC_STORE_FLAG_NON_HEAP_BASE,
                    1,
                );
                talqor_sscc_exit_inline_mut();
                assert_eq!(talqor_gc_collect(), 1);
            }

            for p in pad {
                talqor_arc_release(TAG_OBJECT, p);
            }
            talqor_arc_release(TAG_OBJECT, anchor);
            assert_eq!(talqor_gc_collect(), 1);
            assert_eq!(LIVE_CYCLE_CAPABLE_OBJECTS.with(Cell::get), 0);

            let snap = runtime_counters_snapshot();
            runtime_counters_set_enabled(false);
            assert_eq!(snap.purple_enqueued, 0, "{snap:?}");
            assert_eq!(
                snap.allocation_count, snap.arc_deallocations,
                "compress_fvs={compress_fvs}: {snap:?}"
            );
        }
    }

    #[test]
    fn phase5a_verify_full_rescan_is_strictly_non_mutating() {
        let _lock = runtime_counter_test_lock();
        let node_meta: [i64; 5] = [806, 1, META_MAY_CYCLE, 0, TAG_OBJECT];
        let node_meta_ptr = node_meta.as_ptr() as i64;

        for compress_fvs in [0i64, 1i64] {
            let _cfg = TestRuntimeConfigGuard::set(
                CYCLE_COLLECTOR_SSCC,
                ALLOCATOR_SLAB,
                COMPACT_LIST_ON,
            );
            runtime_counters_reset();
            runtime_counters_set_enabled(true);
            talqor_rt_configure_sscc(0, 0);
            talqor_rt_configure_sscc_ext(compress_fvs, GC_ADJ_CSR);

            // Live 3-cycle in S_OLD + live 2-cycle in S_NEW + acyclic object.
            let c0 = talqor_obj_alloc_meta(node_meta_ptr);
            let c1 = talqor_obj_alloc_meta(node_meta_ptr);
            let c2 = talqor_obj_alloc_meta(node_meta_ptr);
            talqor_intrinsic_obj_store_ptr(c0, 24, TAG_OBJECT, c1, ARC_STORE_FLAG_RETAIN_NEW, 1);
            talqor_sscc_record_witness(TAG_OBJECT, c0);
            talqor_intrinsic_obj_store_ptr(c1, 24, TAG_OBJECT, c2, ARC_STORE_FLAG_RETAIN_NEW, 1);
            talqor_sscc_record_witness(TAG_OBJECT, c1);
            talqor_intrinsic_obj_store_ptr(c2, 24, TAG_OBJECT, c0, ARC_STORE_FLAG_RETAIN_NEW, 1);
            talqor_sscc_record_witness(TAG_OBJECT, c2);
            assert_eq!(talqor_gc_collect(), 0); // promoted to S_OLD

            let n0 = talqor_obj_alloc_meta(node_meta_ptr);
            let n1 = talqor_obj_alloc_meta(node_meta_ptr);
            talqor_intrinsic_obj_store_ptr(n0, 24, TAG_OBJECT, n1, ARC_STORE_FLAG_RETAIN_NEW, 1);
            talqor_sscc_record_witness(TAG_OBJECT, n0);
            talqor_intrinsic_obj_store_ptr(n1, 24, TAG_OBJECT, n0, ARC_STORE_FLAG_RETAIN_NEW, 1);
            talqor_sscc_record_witness(TAG_OBJECT, n1);
            let acyc = talqor_obj_alloc_meta(node_meta_ptr);

            let all_nodes = [c0, c1, c2, n0, n1, acyc];
            let snap_headers = || -> Vec<(i64, u32, i64)> {
                all_nodes
                    .iter()
                    .map(|&p| unsafe {
                        let h = &*(p as *const TalqorObjectHeader);
                        (h.ref_count, h.gc_buf_slot, h.vtable_ptr)
                    })
                    .collect()
            };
            let snap_state = || {
                SSCC_STATE.with(|s| {
                    let st = s.borrow();
                    (
                        st.s_new.as_slice().to_vec(),
                        st.s_old.as_slice().to_vec(),
                        st.cycle_allocs_since_major,
                        st.s_old_peak,
                    )
                })
            };

            let hdrs_before = snap_headers();
            let state_before = snap_state();
            let runs_before = runtime_sscc_verify_full_rescan_runs();

            verify_sscc_major_full_rescan();

            assert_eq!(runtime_sscc_verify_full_rescan_runs(), runs_before + 1);
            assert_eq!(snap_headers(), hdrs_before);
            assert_eq!(snap_state(), state_before);

            for p in all_nodes {
                talqor_arc_release(TAG_OBJECT, p);
            }
            assert_eq!(talqor_gc_collect(), 5);
            assert_eq!(LIVE_CYCLE_CAPABLE_OBJECTS.with(Cell::get), 0);

            let snap = runtime_counters_snapshot();
            runtime_counters_set_enabled(false);
            assert_eq!(snap.purple_enqueued, 0, "{snap:?}");
            assert_eq!(snap.allocation_count, snap.arc_deallocations, "{snap:?}");
        }
    }

    #[test]
    fn phase5b_schedule_decoupled_fixed_alignment_minor_backoff_and_round_log() {
        let _lock = runtime_counter_test_lock();
        let node_meta: [i64; 5] = [820, 1, META_MAY_CYCLE, 0, TAG_OBJECT];
        let node_meta_ptr = node_meta.as_ptr() as i64;

        // 1. Fixed-allocation-index alignment: Base SSCC and DFS-FVS trigger Major GC at
        //    identical `alloc_idx` points despite DFS-FVS compressing 3-cycles 3 -> 1 in S_old!
        let mut alloc_indices_by_mode: [Vec<u64>; 2] = [Vec::new(), Vec::new()];
        let mut s_old_peak_by_mode: [u64; 2] = [0, 0];
        for (mi, compress_fvs) in [0i64, 1i64].into_iter().enumerate() {
            let _cfg = TestRuntimeConfigGuard::set(
                CYCLE_COLLECTOR_SSCC,
                ALLOCATOR_SLAB,
                COMPACT_LIST_ON,
            );
            let _verify = TestVerifyFullRescanGuard::enable();
            runtime_counters_reset();
            runtime_counters_set_enabled(true);
            talqor_rt_configure_sscc(0, 0);
            talqor_rt_configure_sscc_ext(compress_fvs, GC_ADJ_CSR);
            talqor_rt_configure_sscc_schedule(SSCC_MAJOR_BUDGET_FIXED, 1200, 0);

            let log_path = std::env::temp_dir().join(format!(
                "talqor_5b_fixed_align_{}_{}.jsonl",
                std::process::id(),
                compress_fvs
            ));
            gc_round_log_configure(log_path.to_str().unwrap());

            let mut rooted = Vec::new();
            // Build 200 live 3-cycles (600 objects) + 3,000 dead self-cycles -> triggers at 1200, 2400, 3600!
            for _ in 0..200 {
                let a = talqor_obj_alloc_meta(node_meta_ptr);
                let b = talqor_obj_alloc_meta(node_meta_ptr);
                let c = talqor_obj_alloc_meta(node_meta_ptr);
                talqor_intrinsic_obj_store_ptr(a, 24, TAG_OBJECT, b, ARC_STORE_FLAG_RETAIN_NEW, 1);
                talqor_sscc_record_witness(TAG_OBJECT, a);
                talqor_intrinsic_obj_store_ptr(b, 24, TAG_OBJECT, c, ARC_STORE_FLAG_RETAIN_NEW, 1);
                talqor_sscc_record_witness(TAG_OBJECT, b);
                talqor_intrinsic_obj_store_ptr(c, 24, TAG_OBJECT, a, ARC_STORE_FLAG_RETAIN_NEW, 1);
                talqor_sscc_record_witness(TAG_OBJECT, c);
                talqor_arc_release(TAG_OBJECT, b);
                talqor_arc_release(TAG_OBJECT, c);
                rooted.push(a);
            }
            for _ in 0..3000 {
                let g = talqor_obj_alloc_meta(node_meta_ptr);
                talqor_intrinsic_obj_store_ptr(g, 24, TAG_OBJECT, g, 0, 1);
                talqor_sscc_record_witness(TAG_OBJECT, g);
            }
            for r in rooted {
                talqor_arc_release(TAG_OBJECT, r);
            }
            let _ = talqor_gc_collect();
            gc_round_log_disable();

            let snap = runtime_counters_snapshot();
            runtime_counters_set_enabled(false);
            assert_eq!(snap.purple_enqueued, 0, "{snap:?}");
            assert_eq!(snap.allocation_count, snap.arc_deallocations, "{snap:?}");
            assert!(snap.gc_reclaimed_bytes > 0, "expected reclaimed bytes > 0: {snap:?}");
            s_old_peak_by_mode[mi] = snap.sscc_s_old_peak;

            let text = std::fs::read_to_string(&log_path).expect("read round log");
            let _ = std::fs::remove_file(&log_path);
            for line in text.lines() {
                if line.contains("\"kind\":\"major\"") {
                    let marker = "\"alloc_idx\":";
                    let start = line.find(marker).expect("alloc_idx") + marker.len();
                    let end = line[start..].find(',').expect("comma") + start;
                    let idx: u64 = line[start..end].parse().expect("parse alloc_idx");
                    alloc_indices_by_mode[mi].push(idx);
                }
            }
        }
        assert!(
            alloc_indices_by_mode[0].len() >= 3,
            "expected >=3 aligned major rounds, got {:?}",
            alloc_indices_by_mode[0]
        );
        assert_eq!(
            alloc_indices_by_mode[0], alloc_indices_by_mode[1],
            "fixed-alloc-index Major alignment must match exactly between Base and DFS-FVS"
        );
        assert!(
            s_old_peak_by_mode[1] < s_old_peak_by_mode[0],
            "DFS-FVS must compress S_old peak vs Base under identical fixed alignment: {:?}",
            s_old_peak_by_mode
        );

        // 2. `--sscc-minor-backoff`: doubles minor threshold on empty acyclic minor collects,
        //    reducing minor GC count vs default while keeping default Theorem 3B untouched.
        let mut minor_counts = [0u64; 2];
        let mut doublings = [0u64; 2];
        let mut peak_thr = [0u64; 2];
        for (bi, enable_backoff) in [0i64, 1i64].into_iter().enumerate() {
            let _cfg = TestRuntimeConfigGuard::set(
                CYCLE_COLLECTOR_SSCC,
                ALLOCATOR_SLAB,
                COMPACT_LIST_ON,
            );
            runtime_counters_reset();
            runtime_counters_set_enabled(true);
            talqor_rt_configure_sscc(0, 0);
            talqor_rt_configure_sscc_ext(0, GC_ADJ_CSR);
            talqor_rt_configure_sscc_schedule(SSCC_MAJOR_BUDGET_COUPLED, 0, enable_backoff);

            // Push 40,000 live acyclic witnesses in waves of 4,100 (all rescued/acyclic -> 0 reclaimed!).
            let mut roots = Vec::with_capacity(4100);
            for _wave in 0..8 {
                for _ in 0..4100 {
                    let obj = talqor_obj_alloc_meta(node_meta_ptr);
                    talqor_sscc_record_witness(TAG_OBJECT, obj);
                    roots.push(obj);
                }
                for obj in roots.drain(..) {
                    talqor_arc_release(TAG_OBJECT, obj);
                }
            }
            let snap = runtime_counters_snapshot();
            runtime_counters_set_enabled(false);
            assert_eq!(snap.purple_enqueued, 0);
            assert_eq!(snap.allocation_count, snap.arc_deallocations);
            minor_counts[bi] = snap.sscc_minor_collects;
            doublings[bi] = snap.sscc_minor_backoff_doublings;
            peak_thr[bi] = snap.sscc_minor_threshold_peak;
        }
        assert_eq!(doublings[0], 0, "default mode must never double minor threshold");
        assert!(doublings[1] >= 1, "minor-backoff must double on empty minor collects");
        assert!(peak_thr[1] > SSCC_MIN_THRESHOLD as u64);
        assert!(
            minor_counts[1] < minor_counts[0],
            "minor-backoff must execute fewer empty minor GCs: default={} backoff={}",
            minor_counts[0],
            minor_counts[1]
        );
    }

    #[cfg(feature = "python")]
    #[test]
    fn test_python_import_and_call_runtime() {
        let module_name = string_ptr("math");
        let method_name = string_ptr("sqrt");
        let args = talqor_list_new();
        talqor_list_push_f64(args, 81.0);

        let math = talqor_py_import(module_name);
        assert_ne!(math, 0);
        let result = talqor_py_call(math, method_name, args);
        assert_ne!(result, 0);
        let value = talqor_py_to_float(result);
        assert!((value - 9.0).abs() < 1e-10);

        talqor_arc_release(TAG_PYOBJECT, result);
        talqor_arc_release(TAG_PYOBJECT, math);
        talqor_arc_release(TAG_LIST, args);
        talqor_arc_release(TAG_STRING, method_name);
        talqor_arc_release(TAG_STRING, module_name);
    }

    #[test]
    fn phase6a7_pause_quantile_helper_exact_nearest_rank() {
        assert_eq!(compute_pause_quantiles_ns(&[]), (0, 0, 0));
        assert_eq!(compute_pause_quantiles_ns(&[42]), (42, 42, 42));
        let samples: Vec<u64> = (1..=100).rev().collect();
        assert_eq!(compute_pause_quantiles_ns(&samples), (50, 95, 99));
    }

    #[test]
    fn phase6a7_decref_nonzero_and_purple_accounting_br_vs_sscc() {
        let _lock = runtime_counter_test_lock();
        let _cfg = TestRuntimeConfigGuard::set(
            CYCLE_COLLECTOR_BR_FIXED,
            ALLOCATOR_SLAB,
            COMPACT_LIST_ON,
        );

        let cyc_meta: [i64; 5] = [9601, 1, META_MAY_CYCLE, 0, TAG_OBJECT];
        let acyc_meta: [i64; 5] = [9602, 1, META_NO_ARC_SLOTS, 0, TAG_INT];
        let cyc_meta_ptr = cyc_meta.as_ptr() as i64;
        let acyc_meta_ptr = acyc_meta.as_ptr() as i64;

        // 0. Zero accounting when counters are disabled.
        runtime_counters_set_enabled(false);
        runtime_counters_reset();
        let disabled_obj = talqor_obj_alloc_meta(cyc_meta_ptr);
        talqor_arc_retain(TAG_OBJECT, disabled_obj);
        talqor_arc_release(TAG_OBJECT, disabled_obj);
        talqor_arc_release(TAG_OBJECT, disabled_obj);
        assert_eq!(runtime_counters_snapshot(), RuntimeCounters::default());
        let (all_p, mid_p, exit_p) = runtime_gc_pause_samples_ns();
        assert!(all_p.is_empty() && mid_p.is_empty() && exit_p.is_empty());

        // 1. BR (`br-fixed`): verify D_nz split + P_enq (enqueued, already_buffered, unbuffered_on_free).
        talqor_rt_configure(CYCLE_COLLECTOR_BR_FIXED, ALLOCATOR_SLAB, COMPACT_LIST_ON);
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        // Cycle-capable object: 3 non-zero decrefs -> 1 purple_enqueued + 2 purple_already_buffered,
        // then final drop rc 1->0 -> 1 purple_unbuffered_on_free.
        let c_obj = talqor_obj_alloc_meta(cyc_meta_ptr);
        talqor_arc_retain(TAG_OBJECT, c_obj);
        talqor_arc_retain(TAG_OBJECT, c_obj);
        talqor_arc_retain(TAG_OBJECT, c_obj);
        talqor_arc_release(TAG_OBJECT, c_obj); // 4 -> 3 (enqueued)
        talqor_arc_release(TAG_OBJECT, c_obj); // 3 -> 2 (already buffered)
        talqor_arc_release(TAG_OBJECT, c_obj); // 2 -> 1 (already buffered)
        talqor_arc_release(TAG_OBJECT, c_obj); // 1 -> 0 (unbuffered on free)

        // Acyclic object: 2 non-zero decrefs -> 2 decref_nonzero_acyclic, 0 purple.
        let a_obj = talqor_obj_alloc_meta(acyc_meta_ptr);
        talqor_arc_retain(TAG_OBJECT, a_obj);
        talqor_arc_retain(TAG_OBJECT, a_obj);
        talqor_arc_release(TAG_OBJECT, a_obj); // 3 -> 2
        talqor_arc_release(TAG_OBJECT, a_obj); // 2 -> 1
        talqor_arc_release(TAG_OBJECT, a_obj); // 1 -> 0

        // Cycle-capable list (`talqor_list_new` has tags): 2 non-zero decrefs -> 1 enq + 1 already, then free -> unbuf.
        let c_list = talqor_list_new();
        talqor_arc_retain(TAG_LIST, c_list);
        talqor_arc_retain(TAG_LIST, c_list);
        talqor_arc_release(TAG_LIST, c_list); // 3 -> 2 (enqueued)
        talqor_arc_release(TAG_LIST, c_list); // 2 -> 1 (already buffered)
        talqor_arc_release(TAG_LIST, c_list); // 1 -> 0 (unbuffered on free)

        // Acyclic scalar list: 1 non-zero decref -> acyclic.
        let a_list = talqor_intrinsic_buffer_i64_new(4);
        talqor_arc_retain(TAG_LIST, a_list);
        talqor_arc_release(TAG_LIST, a_list); // 2 -> 1
        talqor_arc_release(TAG_LIST, a_list); // 1 -> 0

        // Heap string: 1 non-zero decref -> acyclic.
        let s_heap = string_ptr("phase6a7");
        talqor_arc_retain(TAG_STRING, s_heap);
        talqor_arc_release(TAG_STRING, s_heap); // 2 -> 1
        talqor_arc_release(TAG_STRING, s_heap); // 1 -> 0

        // Cycle-capable tuple: 2 non-zero decrefs -> 1 enq + 1 already, then free -> unbuf.
        let tup = talqor_tuple_new(1);
        talqor_arc_retain(TAG_TUPLE, tup);
        talqor_arc_retain(TAG_TUPLE, tup);
        talqor_arc_release(TAG_TUPLE, tup); // 3 -> 2
        talqor_arc_release(TAG_TUPLE, tup); // 2 -> 1
        talqor_arc_release(TAG_TUPLE, tup); // 1 -> 0

        let br_snap = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);

        assert_eq!(
            br_snap.arc_decref_nonzero,
            br_snap.decref_nonzero_cycle_capable + br_snap.decref_nonzero_acyclic,
            "{br_snap:?}"
        );
        assert_eq!(br_snap.decref_nonzero_cycle_capable, 7, "{br_snap:?}");
        assert_eq!(br_snap.decref_nonzero_acyclic, 4, "{br_snap:?}");
        assert_eq!(br_snap.purple_enqueued, 3, "{br_snap:?}");
        assert_eq!(br_snap.purple_already_buffered, 4, "{br_snap:?}");
        assert_eq!(
            br_snap.decref_nonzero_cycle_capable,
            br_snap.purple_enqueued + br_snap.purple_already_buffered,
            "{br_snap:?}"
        );
        assert_eq!(br_snap.purple_unbuffered_on_free, 3, "{br_snap:?}");

        // 2. SSCC: same non-zero decref counts, strictly 0 purple activity!
        talqor_rt_configure(CYCLE_COLLECTOR_SSCC, ALLOCATOR_SLAB, COMPACT_LIST_ON);
        talqor_rt_configure_sscc(0, 0);
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        let sc_obj = talqor_obj_alloc_meta(cyc_meta_ptr);
        talqor_arc_retain(TAG_OBJECT, sc_obj);
        talqor_arc_retain(TAG_OBJECT, sc_obj);
        talqor_arc_release(TAG_OBJECT, sc_obj);
        talqor_arc_release(TAG_OBJECT, sc_obj);
        talqor_arc_release(TAG_OBJECT, sc_obj);

        let sa_obj = talqor_obj_alloc_meta(acyc_meta_ptr);
        talqor_arc_retain(TAG_OBJECT, sa_obj);
        talqor_arc_release(TAG_OBJECT, sa_obj);
        talqor_arc_release(TAG_OBJECT, sa_obj);

        let sscc_snap = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);

        assert_eq!(sscc_snap.decref_nonzero_cycle_capable, 2, "{sscc_snap:?}");
        assert_eq!(sscc_snap.decref_nonzero_acyclic, 1, "{sscc_snap:?}");
        assert_eq!(sscc_snap.arc_decref_nonzero, 3, "{sscc_snap:?}");
        assert_eq!(sscc_snap.purple_enqueued, 0, "{sscc_snap:?}");
        assert_eq!(sscc_snap.purple_already_buffered, 0, "{sscc_snap:?}");
        assert_eq!(sscc_snap.purple_unbuffered_on_free, 0, "{sscc_snap:?}");
    }

    #[test]
    fn phase6a7_sscc_witness_barriers_maint_fvs_and_per_phase_scan_counts() {
        let _lock = runtime_counter_test_lock();
        let _cfg = TestRuntimeConfigGuard::set(
            CYCLE_COLLECTOR_SSCC,
            ALLOCATOR_SLAB,
            COMPACT_LIST_ON,
        );
        talqor_rt_configure_sscc(0, 0);
        talqor_rt_configure_sscc_ext(1, GC_ADJ_CSR); // enable DFS-FVS on Major GC
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        let cyc_meta: [i64; 5] = [9610, 2, META_MAY_CYCLE, 0, TAG_OBJECT];
        let cyc2_meta: [i64; 6] = [9611, 2, META_MAY_CYCLE, 0, TAG_OBJECT, TAG_OBJECT];
        let acyc_meta: [i64; 5] = [9612, 1, META_NO_ARC_SLOTS, 0, TAG_INT];
        let cyc_meta_ptr = cyc_meta.as_ptr() as i64;
        let cyc2_meta_ptr = cyc2_meta.as_ptr() as i64;
        let acyc_meta_ptr = acyc_meta.as_ptr() as i64;

        // A. Dynamic barrier accounting: 1 insertion + 2 already_set + 1 acyclic_skipped.
        let acyc = talqor_obj_alloc_meta(acyc_meta_ptr);
        talqor_sscc_record_witness(TAG_OBJECT, acyc); // acyclic skipped
        talqor_arc_release(TAG_OBJECT, acyc);

        // B. Witness unbuffered on ARC free (`rc -> 0`).
        let arc_freed = talqor_obj_alloc_meta(cyc_meta_ptr);
        talqor_sscc_record_witness(TAG_OBJECT, arc_freed); // inserted
        talqor_sscc_record_witness(TAG_OBJECT, arc_freed); // already set
        talqor_arc_release(TAG_OBJECT, arc_freed); // frees and unbuffers from S_new

        // C. Live trivial (acyclic) witnessed node -> discarded in Phase 2b (`acyclic_discards`).
        let triv = talqor_obj_alloc_meta(cyc_meta_ptr);
        talqor_sscc_record_witness(TAG_OBJECT, triv);

        // D. Live 3-cycle (`c0 -> c1 -> c2 -> c0`) with ALL 3 nodes witnessed -> DFS-FVS compresses 3 -> 1!
        let c0 = talqor_obj_alloc_meta(cyc2_meta_ptr);
        let c1 = talqor_obj_alloc_meta(cyc2_meta_ptr);
        let c2 = talqor_obj_alloc_meta(cyc2_meta_ptr);
        talqor_intrinsic_obj_store_ptr(c0, 24, TAG_OBJECT, c1, 1, 1);
        talqor_sscc_record_witness(TAG_OBJECT, c0);
        talqor_intrinsic_obj_store_ptr(c1, 24, TAG_OBJECT, c2, 1, 1);
        talqor_sscc_record_witness(TAG_OBJECT, c1);
        talqor_intrinsic_obj_store_ptr(c2, 24, TAG_OBJECT, c0, 1, 1);
        talqor_sscc_record_witness(TAG_OBJECT, c2);
        talqor_sscc_record_witness(TAG_OBJECT, c2); // already set

        // E. Dead 2-cycle (`d0 <-> d1`) pointing to external live node (`ext`) -> Phase 3 white + external release.
        let ext = talqor_obj_alloc_meta(acyc_meta_ptr);
        let d0 = talqor_obj_alloc_meta(cyc2_meta_ptr);
        let d1 = talqor_obj_alloc_meta(cyc2_meta_ptr);
        talqor_intrinsic_obj_store_ptr(d0, 24, TAG_OBJECT, d1, 1, 1);
        talqor_intrinsic_obj_store_ptr(d0, 32, TAG_OBJECT, ext, 1, 1);
        talqor_sscc_record_witness(TAG_OBJECT, d0);
        talqor_intrinsic_obj_store_ptr(d1, 24, TAG_OBJECT, d0, 1, 1);
        talqor_sscc_record_witness(TAG_OBJECT, d1);
        talqor_arc_release(TAG_OBJECT, d0);
        talqor_arc_release(TAG_OBJECT, d1);

        // Run explicit Major GC: reclaims {d0, d1}, discards `triv`, compresses {c0,c1,c2} 3 -> 1 via DFS-FVS!
        assert_eq!(talqor_gc_collect(), 2);

        // Release remaining live roots and run exit cleanup to reclaim {c0, c1, c2}.
        talqor_arc_release(TAG_OBJECT, triv);
        talqor_arc_release(TAG_OBJECT, ext);
        talqor_arc_release(TAG_OBJECT, c0);
        talqor_arc_release(TAG_OBJECT, c1);
        talqor_arc_release(TAG_OBJECT, c2);
        assert_eq!(talqor_gc_collect_exit_cleanup(), 3);

        talqor_rt_record_sscc_compile_stats(5, 2, 3, 4, 6);

        let snap = runtime_counters_snapshot();
        let json_str = runtime_counters_json();
        runtime_counters_set_enabled(false);
        talqor_rt_configure_sscc_ext(0, GC_ADJ_CSR);

        // Barrier decomposition identity: (1-e)S == I_W + already_set + acyclic_skipped.
        assert_eq!(snap.sscc_witnesses_inserted, 7, "{snap:?}");
        assert_eq!(snap.sscc_witness_already_set, 2, "{snap:?}");
        assert_eq!(snap.sscc_witness_acyclic_skipped, 1, "{snap:?}");
        assert_eq!(
            snap.sscc_dyn_barriers_executed,
            snap.sscc_witnesses_inserted
                + snap.sscc_witness_already_set
                + snap.sscc_witness_acyclic_skipped,
            "{snap:?}"
        );

        // Witness maintenance & DFS-FVS checks.
        assert_eq!(snap.sscc_witness_unbuffered_on_arc_free, 1, "{snap:?}");
        assert_eq!(snap.sscc_witness_acyclic_discards, 1, "{snap:?}");
        assert_eq!(snap.sscc_fvs_sccs_replaced, 1, "{snap:?}");
        assert_eq!(snap.sscc_fvs_witnesses_saved, 2, "{snap:?}");
        assert_eq!(snap.sscc_witness_promotions, 1, "{snap:?}");
        assert_eq!(snap.sscc_witness_compressed_discards, 2, "{snap:?}");
        assert!(snap.sscc_s_new_entry_sum >= 6, "{snap:?}");
        assert_eq!(snap.sscc_s_old_exit_sum, 1, "{snap:?}");

        // Per-phase scan conservation invariants.
        assert_eq!(
            snap.total_nodes_visited,
            snap.phase1_nodes_visited + snap.phase2_nodes_visited + snap.phase2b_nodes_visited,
            "{snap:?}"
        );
        assert_eq!(
            snap.total_edges_visited,
            snap.phase1_edges_visited + snap.phase2_edges_visited + snap.phase2b_edges_visited,
            "{snap:?}"
        );
        assert!(snap.phase1_nodes_visited > 0 && snap.phase2_nodes_visited > 0);
        assert!(snap.phase2b_nodes_visited > 0);
        assert_eq!(snap.phase3_white_nodes, 5, "{snap:?}");
        assert_eq!(snap.gc_cycles_reclaimed, snap.phase3_white_nodes, "{snap:?}");
        assert_eq!(snap.phase3_external_releases, 1, "{snap:?}");

        let parsed: serde_json::Value =
            serde_json::from_str(&json_str).expect("valid JSON output");
        assert_eq!(parsed["sscc_barriers_eliminated_total"], 15);
        assert_eq!(parsed["sscc_barriers_total"], 20);
        assert_eq!(parsed["sscc_witness_inserted"], 7);
        assert_eq!(parsed["sscc_witnesses_inserted"], 7);
        assert_eq!(parsed["sscc_fvs_sccs_replaced"], 1);
        assert_eq!(parsed["sscc_fvs_witnesses_saved"], 2);
        assert_eq!(parsed["sscc_witness_maint_ops"], 5);
    }

    #[test]
    fn phase6a7_midrun_vs_exit_cleanup_split_and_pause_quantiles_br_and_sscc() {
        let _lock = runtime_counter_test_lock();
        let _cfg = TestRuntimeConfigGuard::set(
            CYCLE_COLLECTOR_BR_FIXED,
            ALLOCATOR_SLAB,
            COMPACT_LIST_ON,
        );

        let cyc_meta: [i64; 5] = [9620, 1, META_MAY_CYCLE, 0, TAG_OBJECT];
        let cyc_meta_ptr = cyc_meta.as_ptr() as i64;

        // 1. Bacon-Rajan (`br-fixed`): trigger >=1 automatic mid-run collection, then final exit cleanup.
        talqor_rt_configure(CYCLE_COLLECTOR_BR_FIXED, ALLOCATOR_SLAB, COMPACT_LIST_ON);
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        // Create 4,100 live nodes with transient rc 2->1 to trigger an automatic mid-run BR collect at 4096.
        let mut live_nodes = Vec::with_capacity(4_100);
        for _ in 0..4_100 {
            let n = talqor_obj_alloc_meta(cyc_meta_ptr);
            talqor_arc_retain(TAG_OBJECT, n);
            talqor_arc_release(TAG_OBJECT, n);
            live_nodes.push(n);
        }
        // Create 1 dead self-cycle for final exit-cleanup collection.
        let dead = talqor_obj_alloc_meta(cyc_meta_ptr);
        talqor_intrinsic_obj_store_ptr(dead, 24, TAG_OBJECT, dead, 1, 1);
        talqor_arc_release(TAG_OBJECT, dead);
        assert_eq!(talqor_gc_collect_exit_cleanup(), 1);

        for n in live_nodes {
            talqor_arc_release(TAG_OBJECT, n);
        }
        let br_snap = runtime_counters_snapshot();
        let br_json_str = runtime_counters_json();
        runtime_counters_set_enabled(false);

        assert!(br_snap.gc_midrun_collects >= 1, "{br_snap:?}");
        assert_eq!(br_snap.gc_exit_cleanup_collects, 1, "{br_snap:?}");
        assert_eq!(
            br_snap.gc_collects,
            br_snap.gc_midrun_collects + br_snap.gc_exit_cleanup_collects
        );
        assert_eq!(
            br_snap.gc_time_ns,
            br_snap.gc_midrun_time_ns + br_snap.gc_exit_cleanup_time_ns
        );
        assert_eq!(
            br_snap.total_nodes_visited,
            br_snap.gc_midrun_nodes_visited + br_snap.gc_exit_cleanup_nodes_visited
        );
        assert_eq!(
            br_snap.total_edges_visited,
            br_snap.gc_midrun_edges_visited + br_snap.gc_exit_cleanup_edges_visited
        );
        assert_eq!(
            br_snap.gc_cycles_reclaimed,
            br_snap.gc_midrun_cycles_reclaimed + br_snap.gc_exit_cleanup_cycles_reclaimed
        );
        assert_eq!(
            br_snap.gc_reclaimed_bytes,
            br_snap.gc_midrun_reclaimed_bytes + br_snap.gc_exit_cleanup_reclaimed_bytes
        );
        assert_eq!(br_snap.gc_midrun_cycles_reclaimed, 0);
        assert_eq!(br_snap.gc_exit_cleanup_cycles_reclaimed, 1);
        assert_eq!(
            br_snap.gc_max_pause_ns,
            br_snap.gc_midrun_max_pause_ns.max(br_snap.gc_exit_cleanup_max_pause_ns)
        );
        assert!(br_snap.gc_pause_p50_ns <= br_snap.gc_pause_p95_ns);
        assert!(br_snap.gc_pause_p95_ns <= br_snap.gc_pause_p99_ns);
        assert!(br_snap.gc_pause_p99_ns <= br_snap.gc_max_pause_ns);
        assert_eq!(br_snap.phase2b_nodes_visited, 0);
        assert_eq!(br_snap.phase2b_edges_visited, 0);
        assert_eq!(
            br_snap.total_nodes_visited,
            br_snap.phase1_nodes_visited + br_snap.phase2_nodes_visited
        );
        let br_json: serde_json::Value = serde_json::from_str(&br_json_str).expect("valid BR JSON");
        assert_eq!(
            br_json["gc_pause_ns_samples"].as_array().unwrap().len() as u64,
            br_snap.gc_collects
        );
        assert_eq!(
            br_json["gc_midrun_pause_ns_samples"].as_array().unwrap().len() as u64,
            br_snap.gc_midrun_collects
        );
        assert_eq!(
            br_json["gc_exit_cleanup_pause_ns_samples"].as_array().unwrap().len() as u64,
            br_snap.gc_exit_cleanup_collects
        );

        // 2. SSCC: trigger automatic mid-run Minor GC (|S_new| >= 4096), then explicit exit cleanup Major GC.
        talqor_rt_configure(CYCLE_COLLECTOR_SSCC, ALLOCATOR_SLAB, COMPACT_LIST_ON);
        talqor_rt_configure_sscc(0, 0);
        talqor_rt_configure_sscc_ext(0, GC_ADJ_CSR);
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        // Witness 4,100 short-lived nodes (4,096 triggers auto mid-run Minor GC!).
        let mut sscc_nodes = Vec::with_capacity(4_100);
        for _ in 0..4_100 {
            let n = talqor_obj_alloc_meta(cyc_meta_ptr);
            talqor_sscc_record_witness(TAG_OBJECT, n);
            sscc_nodes.push(n);
        }
        // Plus 1 dead self-cycle collected by final `talqor_gc_collect()`.
        let dead_sscc = talqor_obj_alloc_meta(cyc_meta_ptr);
        talqor_intrinsic_obj_store_ptr(dead_sscc, 24, TAG_OBJECT, dead_sscc, 1, 1);
        talqor_sscc_record_witness(TAG_OBJECT, dead_sscc);
        talqor_arc_release(TAG_OBJECT, dead_sscc);
        assert_eq!(talqor_gc_collect(), 1);

        for n in sscc_nodes {
            talqor_arc_release(TAG_OBJECT, n);
        }
        let s_snap = runtime_counters_snapshot();
        let s_json_str = runtime_counters_json();
        runtime_counters_set_enabled(false);

        assert!(s_snap.gc_midrun_collects >= 1, "{s_snap:?}");
        assert!(s_snap.gc_midrun_minor_collects >= 1, "{s_snap:?}");
        assert_eq!(s_snap.gc_exit_cleanup_collects, 1, "{s_snap:?}");
        assert_eq!(s_snap.gc_exit_cleanup_major_collects, 1, "{s_snap:?}");
        assert_eq!(s_snap.gc_exit_cleanup_minor_collects, 0, "{s_snap:?}");
        assert_eq!(
            s_snap.gc_collects,
            s_snap.gc_midrun_collects + s_snap.gc_exit_cleanup_collects
        );
        assert_eq!(
            s_snap.sscc_minor_collects,
            s_snap.gc_midrun_minor_collects + s_snap.gc_exit_cleanup_minor_collects
        );
        assert_eq!(
            s_snap.sscc_major_collects,
            s_snap.gc_midrun_major_collects + s_snap.gc_exit_cleanup_major_collects
        );
        assert_eq!(
            s_snap.gc_time_ns,
            s_snap.gc_midrun_time_ns + s_snap.gc_exit_cleanup_time_ns
        );
        assert_eq!(
            s_snap.total_nodes_visited,
            s_snap.gc_midrun_nodes_visited + s_snap.gc_exit_cleanup_nodes_visited
        );
        assert_eq!(
            s_snap.total_edges_visited,
            s_snap.gc_midrun_edges_visited + s_snap.gc_exit_cleanup_edges_visited
        );
        assert_eq!(
            s_snap.gc_cycles_reclaimed,
            s_snap.gc_midrun_cycles_reclaimed + s_snap.gc_exit_cleanup_cycles_reclaimed
        );
        assert_eq!(
            s_snap.gc_reclaimed_bytes,
            s_snap.gc_midrun_reclaimed_bytes + s_snap.gc_exit_cleanup_reclaimed_bytes
        );
        assert_eq!(s_snap.gc_midrun_cycles_reclaimed, 0);
        assert_eq!(s_snap.gc_exit_cleanup_cycles_reclaimed, 1);
        assert_eq!(s_snap.purple_enqueued, 0);
        assert_eq!(s_snap.purple_already_buffered, 0);

        let s_json: serde_json::Value = serde_json::from_str(&s_json_str).expect("valid SSCC JSON");
        assert_eq!(
            s_json["gc_pause_ns_samples"].as_array().unwrap().len() as u64,
            s_snap.gc_collects
        );
        assert_eq!(
            s_json["gc_midrun_pause_ns_samples"].as_array().unwrap().len() as u64,
            s_snap.gc_midrun_collects
        );
        assert_eq!(
            s_json["gc_exit_cleanup_pause_ns_samples"].as_array().unwrap().len() as u64,
            s_snap.gc_exit_cleanup_collects
        );
    }

    #[test]
    fn phase6a7_legacy_adj_per_phase_and_white_unbuffer_accounting() {
        let _lock = runtime_counter_test_lock();
        let _cfg = TestRuntimeConfigGuard::set(
            CYCLE_COLLECTOR_SSCC,
            ALLOCATOR_SLAB,
            COMPACT_LIST_ON,
        );
        talqor_rt_configure_sscc(0, 0);
        talqor_rt_configure_sscc_ext(0, GC_ADJ_LEGACY);
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        let cyc_meta: [i64; 6] = [9630, 2, META_MAY_CYCLE, 0, TAG_OBJECT, TAG_OBJECT];
        let cyc_meta_ptr = cyc_meta.as_ptr() as i64;

        // 1. Live self-cycle `a -> a` promoted to `S_old` via Major GC (legacy adj).
        let a = talqor_obj_alloc_meta(cyc_meta_ptr);
        talqor_intrinsic_obj_store_ptr(a, 24, TAG_OBJECT, a, 1, 1);
        talqor_sscc_record_witness(TAG_OBJECT, a);
        assert_eq!(talqor_gc_collect(), 0); // promotes `a` into S_old

        // 2. Attach dead self-cycle `b -> b` (slot 0) with edge `b -> a` (slot 1) in `S_new`,
        //    drop both external roots, and run Minor GC:
        //    `b` is drained from `S_new`, reaches `a` (still in `S_old`), both turn white,
        //    so Phase 3 unbuffers `a` from `S_old` -> `sscc_witness_unbuffered_on_white_free == 1`.
        let b = talqor_obj_alloc_meta(cyc_meta_ptr);
        talqor_intrinsic_obj_store_ptr(b, 24, TAG_OBJECT, b, 1, 1);
        talqor_intrinsic_obj_store_ptr(b, 32, TAG_OBJECT, a, 1, 1);
        talqor_sscc_record_witness(TAG_OBJECT, b);
        talqor_arc_release(TAG_OBJECT, b);
        talqor_arc_release(TAG_OBJECT, a);
        assert_eq!(run_sscc_collect(false), 2);

        let s_snap = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        assert_eq!(s_snap.sscc_witness_unbuffered_on_white_free, 1, "{s_snap:?}");
        assert_eq!(s_snap.phase3_white_nodes, 2, "{s_snap:?}");
        assert_eq!(
            s_snap.total_nodes_visited,
            s_snap.phase1_nodes_visited
                + s_snap.phase2_nodes_visited
                + s_snap.phase2b_nodes_visited,
            "{s_snap:?}"
        );
        assert_eq!(
            s_snap.total_edges_visited,
            s_snap.phase1_edges_visited
                + s_snap.phase2_edges_visited
                + s_snap.phase2b_edges_visited,
            "{s_snap:?}"
        );

        // 3. BR legacy adj per-phase invariants.
        talqor_rt_configure(CYCLE_COLLECTOR_BR_ADAPTIVE, ALLOCATOR_SLAB, COMPACT_LIST_ON);
        talqor_rt_configure_sscc_ext(0, GC_ADJ_LEGACY);
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        let live_cyc = talqor_obj_alloc_meta(cyc_meta_ptr);
        talqor_intrinsic_obj_store_ptr(live_cyc, 24, TAG_OBJECT, live_cyc, 1, 1);
        talqor_arc_retain(TAG_OBJECT, live_cyc);
        talqor_arc_release(TAG_OBJECT, live_cyc); // buffers purple
        assert_eq!(talqor_gc_collect(), 0); // Phase 1 + Phase 2 live rescue

        talqor_arc_release(TAG_OBJECT, live_cyc); // drops external root -> rc 2->1 -> buffers purple
        assert_eq!(talqor_gc_collect_exit_cleanup(), 1); // Phase 1 + Phase 3 white free

        let b_snap = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        talqor_rt_configure_sscc_ext(0, GC_ADJ_CSR);

        assert_eq!(b_snap.phase2b_nodes_visited, 0);
        assert_eq!(b_snap.phase2b_edges_visited, 0);
        assert_eq!(b_snap.phase3_white_nodes, 1);
        assert_eq!(
            b_snap.total_nodes_visited,
            b_snap.phase1_nodes_visited + b_snap.phase2_nodes_visited,
            "{b_snap:?}"
        );
        assert_eq!(
            b_snap.total_edges_visited,
            b_snap.phase1_edges_visited + b_snap.phase2_edges_visited,
            "{b_snap:?}"
        );
    }

    #[test]
    fn phase6c_unified_gc_budget_and_csr_full_drain_ablation() {
        let _lock = runtime_counter_test_lock();
        let _cfg = TestRuntimeConfigGuard::set(
            CYCLE_COLLECTOR_BR_ADAPTIVE,
            ALLOCATOR_SLAB,
            COMPACT_LIST_ON,
        );
        let cyc_meta: [i64; 6] = [9601, 2, META_MAY_CYCLE, 0, TAG_OBJECT, TAG_OBJECT];
        let cyc_meta_ptr = cyc_meta.as_ptr() as i64;

        // 1. Unified budget triggers mid-run collection symmetrically across BR and SSCC.
        for &cc_mode in &[CYCLE_COLLECTOR_BR_ADAPTIVE, CYCLE_COLLECTOR_SSCC] {
            talqor_rt_configure(cc_mode, ALLOCATOR_SLAB, COMPACT_LIST_ON);
            talqor_rt_configure_sscc(0, 0);
            talqor_rt_configure_sscc_ext(0, GC_ADJ_CSR);
            talqor_rt_configure_sscc_schedule(SSCC_MAJOR_BUDGET_COUPLED, 0, 0);
            talqor_rt_configure_gc_budget(20, 0, SSCC_CASCADE_DIRTY_SEED);
            runtime_counters_reset();
            runtime_counters_set_enabled(true);

            // Allocate 30 dead 2-node cycles (60 cycle-capable objects) -> 3 unified budget triggers.
            for _ in 0..30 {
                let a = talqor_obj_alloc_meta(cyc_meta_ptr);
                let b = talqor_obj_alloc_meta(cyc_meta_ptr);
                talqor_intrinsic_obj_store_ptr(a, 24, TAG_OBJECT, b, 1, 1);
                talqor_intrinsic_obj_store_ptr(b, 24, TAG_OBJECT, a, 1, 1);
                if cc_mode == CYCLE_COLLECTOR_SSCC {
                    talqor_sscc_record_witness(TAG_OBJECT, a);
                    talqor_sscc_record_witness(TAG_OBJECT, b);
                }
                talqor_arc_release(TAG_OBJECT, a);
                talqor_arc_release(TAG_OBJECT, b);
            }
            let mid_snap = runtime_counters_snapshot();
            assert!(
                mid_snap.gc_midrun_collects >= 2,
                "mode={cc_mode} expected >=2 unified midrun collects, got {mid_snap:?}"
            );
            assert!(
                mid_snap.gc_midrun_cycles_reclaimed >= 38,
                "mode={cc_mode} expected midrun reclamation under unified budget, got {mid_snap:?}"
            );
            let _ = talqor_gc_collect_exit_cleanup();
            let final_snap = runtime_counters_snapshot();
            runtime_counters_set_enabled(false);
            assert_eq!(
                final_snap.gc_cycles_reclaimed, 60,
                "mode={cc_mode} must reclaim all 60 cyclic nodes"
            );
        }

        // 2. CSR full-drain vs narrow/wide dirty-seed cascade produces exact same reclamation on 3-stage cascade.
        for &cascade in &[
            SSCC_CASCADE_DIRTY_SEED,
            SSCC_CASCADE_FULL_DRAIN,
            SSCC_CASCADE_WIDE_DIRTY_SEED,
            SSCC_CASCADE_NARROW_CASC,
        ] {
            talqor_rt_configure(CYCLE_COLLECTOR_SSCC, ALLOCATOR_SLAB, COMPACT_LIST_ON);
            talqor_rt_configure_sscc(0, 0);
            talqor_rt_configure_sscc_ext(0, GC_ADJ_CSR);
            talqor_rt_configure_sscc_schedule(SSCC_MAJOR_BUDGET_COUPLED, 0, 0);
            talqor_rt_configure_gc_budget(0, 0, cascade);
            runtime_counters_reset();

            // Two-stage cascade: dead self-cycle c1 -> c2 (self-cycle), plus live anchored c_live.
            let c_live = talqor_obj_alloc_meta(cyc_meta_ptr);
            talqor_intrinsic_obj_store_ptr(c_live, 24, TAG_OBJECT, c_live, 1, 1);
            talqor_sscc_record_witness(TAG_OBJECT, c_live);

            let c2 = talqor_obj_alloc_meta(cyc_meta_ptr);
            talqor_intrinsic_obj_store_ptr(c2, 24, TAG_OBJECT, c2, 1, 1);
            talqor_sscc_record_witness(TAG_OBJECT, c2);

            let c1 = talqor_obj_alloc_meta(cyc_meta_ptr);
            talqor_intrinsic_obj_store_ptr(c1, 24, TAG_OBJECT, c1, 1, 1);
            talqor_intrinsic_obj_store_ptr(c1, 32, TAG_OBJECT, c2, 1, 1);
            talqor_sscc_record_witness(TAG_OBJECT, c1);

            talqor_arc_release(TAG_OBJECT, c1);
            talqor_arc_release(TAG_OBJECT, c2);
            assert_eq!(
                talqor_gc_collect(),
                2,
                "cascade={cascade} must reclaim both c1 and c2 in one major GC"
            );
            talqor_arc_release(TAG_OBJECT, c_live);
            assert_eq!(talqor_gc_collect_exit_cleanup(), 1);
        }

        // Reset defaults cleanly for subsequent tests.
        talqor_rt_configure_gc_budget(0, 0, SSCC_CASCADE_DIRTY_SEED);
        talqor_rt_configure(CYCLE_COLLECTOR_BR_FIXED, ALLOCATOR_SLAB, COMPACT_LIST_ON);
    }

    #[test]
    fn test_sscc_cascade_wide_vs_narrow_modes_and_out_degree_filter() {
        let _lock = runtime_counter_test_lock();
        let _cfg = TestRuntimeConfigGuard::set(
            CYCLE_COLLECTOR_SSCC,
            ALLOCATOR_SLAB,
            COMPACT_LIST_ON,
        );
        // Two-slot cycle-capable node (`META_MAY_CYCLE = 1`) and 1-slot non-MayCycle bridge.
        let cyc_meta: [i64; 6] = [9701, 2, META_MAY_CYCLE, 0, TAG_OBJECT, TAG_OBJECT];
        let cyc_meta_ptr = cyc_meta.as_ptr() as i64;
        let bridge_meta: [i64; 5] = [9702, 1, 0, 0, TAG_OBJECT];
        let bridge_meta_ptr = bridge_meta.as_ptr() as i64;

        // 1. Direct Q_ext white-to-surviving-V_cyc separation (SPEC.md Theorem 4B
        //    `narrow_eliminates_live_target_rescan`):
        //    dead_cyc (self-loop, f2 -> live_cyc, no root) + live_cyc (self-loop, rooted).
        let mut nodes_visited_by_mode = [0u64; 4];
        for &mode in &[
            SSCC_CASCADE_DIRTY_SEED,
            SSCC_CASCADE_FULL_DRAIN,
            SSCC_CASCADE_WIDE_DIRTY_SEED,
            SSCC_CASCADE_NARROW_CASC,
        ] {
            talqor_rt_configure(CYCLE_COLLECTOR_SSCC, ALLOCATOR_SLAB, COMPACT_LIST_ON);
            talqor_rt_configure_sscc(0, 0);
            talqor_rt_configure_sscc_ext(0, GC_ADJ_CSR);
            talqor_rt_configure_sscc_schedule(SSCC_MAJOR_BUDGET_COUPLED, 0, 0);
            talqor_rt_configure_gc_budget(0, 0, mode);
            runtime_counters_reset();
            runtime_counters_set_enabled(true);

            let live_cyc = talqor_obj_alloc_meta(cyc_meta_ptr);
            talqor_intrinsic_obj_store_ptr(live_cyc, 24, TAG_OBJECT, live_cyc, 1, 1);
            talqor_sscc_record_witness(TAG_OBJECT, live_cyc);

            let dead_cyc = talqor_obj_alloc_meta(cyc_meta_ptr);
            talqor_intrinsic_obj_store_ptr(dead_cyc, 24, TAG_OBJECT, dead_cyc, 1, 1);
            talqor_intrinsic_obj_store_ptr(dead_cyc, 32, TAG_OBJECT, live_cyc, 1, 1);
            talqor_sscc_record_witness(TAG_OBJECT, dead_cyc);

            talqor_arc_release(TAG_OBJECT, dead_cyc);
            assert_eq!(talqor_gc_collect(), 1, "mode={mode} reclaims dead_cyc only");
            let snap = runtime_counters_snapshot();
            nodes_visited_by_mode[mode as usize] = snap.total_nodes_visited;
            assert_eq!(snap.purple_enqueued, 0, "mode={mode} purple_enqueued must be 0");

            talqor_arc_release(TAG_OBJECT, live_cyc);
            assert_eq!(talqor_gc_collect_exit_cleanup(), 1, "mode={mode} reclaims live_cyc");
            runtime_counters_set_enabled(false);
        }
        // Narrow P_r^{casc+} (0) and P_r^{casc} (3) skip Round 1 rescan of `live_cyc`;
        // Wide P_r (2) and Full-Drain (1) rescan `live_cyc` in Round 1.
        assert!(
            nodes_visited_by_mode[SSCC_CASCADE_DIRTY_SEED as usize]
                < nodes_visited_by_mode[SSCC_CASCADE_WIDE_DIRTY_SEED as usize],
            "narrow P_casc+ must visit strictly fewer nodes than wide P_r: {nodes_visited_by_mode:?}"
        );
        assert_eq!(
            nodes_visited_by_mode[SSCC_CASCADE_DIRTY_SEED as usize],
            nodes_visited_by_mode[SSCC_CASCADE_NARROW_CASC as usize]
        );
        assert_eq!(
            nodes_visited_by_mode[SSCC_CASCADE_WIDE_DIRTY_SEED as usize],
            nodes_visited_by_mode[SSCC_CASCADE_FULL_DRAIN as usize]
        );

        // 2. P_r^{casc+} vs P_r^{casc} out-degree filter separation:
        //    dead_cyc -> bridge (non-MayCycle, rc=1) -> leaf_maycycle (rooted, 0 cycle out-edges).
        let mut leaf_visited = [0u64; 4];
        for &mode in &[SSCC_CASCADE_DIRTY_SEED, SSCC_CASCADE_NARROW_CASC] {
            talqor_rt_configure(CYCLE_COLLECTOR_SSCC, ALLOCATOR_SLAB, COMPACT_LIST_ON);
            talqor_rt_configure_sscc(0, 0);
            talqor_rt_configure_sscc_ext(0, GC_ADJ_CSR);
            talqor_rt_configure_sscc_schedule(SSCC_MAJOR_BUDGET_COUPLED, 0, 0);
            talqor_rt_configure_gc_budget(0, 0, mode);
            runtime_counters_reset();
            runtime_counters_set_enabled(true);

            let leaf = talqor_obj_alloc_meta(cyc_meta_ptr);
            let br = talqor_obj_alloc_meta(bridge_meta_ptr);
            talqor_intrinsic_obj_store_ptr(br, 24, TAG_OBJECT, leaf, 1, 1);

            let dead_cyc = talqor_obj_alloc_meta(cyc_meta_ptr);
            talqor_intrinsic_obj_store_ptr(dead_cyc, 24, TAG_OBJECT, dead_cyc, 1, 1);
            talqor_intrinsic_obj_store_ptr(dead_cyc, 32, TAG_OBJECT, br, 1, 1);
            talqor_sscc_record_witness(TAG_OBJECT, dead_cyc);

            talqor_arc_release(TAG_OBJECT, br);
            talqor_arc_release(TAG_OBJECT, dead_cyc);
            assert_eq!(talqor_gc_collect(), 1, "mode={mode} reclaims dead_cyc only");
            leaf_visited[mode as usize] = runtime_counters_snapshot().total_nodes_visited;

            talqor_arc_release(TAG_OBJECT, leaf);
            assert_eq!(talqor_gc_collect_exit_cleanup(), 0);
            runtime_counters_set_enabled(false);
        }
        assert!(
            leaf_visited[SSCC_CASCADE_DIRTY_SEED as usize]
                < leaf_visited[SSCC_CASCADE_NARROW_CASC as usize],
            "P_casc+ must skip zero-out-degree leaf_maycycle unlike P_casc: {leaf_visited:?}"
        );

        // 3. Completeness across all 4 modes on multi-stage bridged cascade K1 -> br -> K2.
        for &mode in &[
            SSCC_CASCADE_DIRTY_SEED,
            SSCC_CASCADE_FULL_DRAIN,
            SSCC_CASCADE_WIDE_DIRTY_SEED,
            SSCC_CASCADE_NARROW_CASC,
        ] {
            talqor_rt_configure(CYCLE_COLLECTOR_SSCC, ALLOCATOR_SLAB, COMPACT_LIST_ON);
            talqor_rt_configure_sscc(0, 0);
            talqor_rt_configure_sscc_ext(0, GC_ADJ_CSR);
            talqor_rt_configure_sscc_schedule(SSCC_MAJOR_BUDGET_COUPLED, 0, 0);
            talqor_rt_configure_gc_budget(0, 0, mode);
            runtime_counters_reset();

            let k2 = talqor_obj_alloc_meta(cyc_meta_ptr);
            talqor_intrinsic_obj_store_ptr(k2, 24, TAG_OBJECT, k2, 1, 1);
            talqor_sscc_record_witness(TAG_OBJECT, k2);

            let br = talqor_obj_alloc_meta(bridge_meta_ptr);
            talqor_intrinsic_obj_store_ptr(br, 24, TAG_OBJECT, k2, 1, 1);

            let k1 = talqor_obj_alloc_meta(cyc_meta_ptr);
            talqor_intrinsic_obj_store_ptr(k1, 24, TAG_OBJECT, k1, 1, 1);
            talqor_intrinsic_obj_store_ptr(k1, 32, TAG_OBJECT, br, 1, 1);
            talqor_sscc_record_witness(TAG_OBJECT, k1);

            talqor_arc_release(TAG_OBJECT, k2);
            talqor_arc_release(TAG_OBJECT, br);
            talqor_arc_release(TAG_OBJECT, k1);
            assert_eq!(talqor_gc_collect(), 2, "mode={mode} must reclaim K1 and K2 in one GC");
        }

        talqor_rt_configure_gc_budget(0, 0, SSCC_CASCADE_DIRTY_SEED);
        talqor_rt_configure(CYCLE_COLLECTOR_BR_FIXED, ALLOCATOR_SLAB, COMPACT_LIST_ON);
    }

    #[cfg(feature = "python")]
    #[test]
    fn test_python_bridge_end_to_end() {
        let src = r#"
let math = py_import("math");
let root = py_call(math, "sqrt", [81.0]);
let value = py_to_float(root);
print("python sqrt:", value);
"#;

        assert!(crate::run_source(src).is_ok());
    }
}
