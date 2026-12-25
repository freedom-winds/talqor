//! Store-Side Cycle Collection (SSCC) core runtime structures & algorithms (ADR 0014 §3.3, §4.4).
//!
//! Self-contained module (wired into `runtime.rs` in Milestone 3C) providing:
//! 1. `O(1)`-removable generational witness sets (`WitnessSet` / `GenerationalWitnessState`)
//!    for `S_NEW` and `S_OLD` with amortized minor/major trigger thresholds;
//! 2. Iterative explicit-stack Tarjan SCC survivor classification (`classify_live_sccs`)
//!    enforcing Guardrail C (base mode never drops live-cycle witnesses; opt-in
//!    `--sscc-compress-scc` selects a single representative preferring existing `S_OLD`);
//! 3. Diagnostic missing-`weak` witness site registry & non-blocking formatter (`--sscc-diag-cycles`).

use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::hash::{BuildHasherDefault, Hasher};

// ---------------------------------------------------------------------------
// Fast Fibonacci hasher for `(tag, ptr)` keys (zero external dependencies)
// ---------------------------------------------------------------------------

#[derive(Default)]
pub struct SsccKeyHasher(u64);

impl Hasher for SsccKeyHasher {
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

pub type SsccKeyMap<V> = HashMap<(i64, usize), V, BuildHasherDefault<SsccKeyHasher>>;
pub type SsccKeySet = HashSet<(i64, usize), BuildHasherDefault<SsccKeyHasher>>;

// ---------------------------------------------------------------------------
// Header bit & generational threshold constants (ADR 0014 §3.3)
// ---------------------------------------------------------------------------

pub const SSCC_MIN_THRESHOLD: usize = 4096;

/// Low-bit flags aliased on `TalqorObjectHeader::vtable_ptr` under `--cycle-collector=sscc`.
pub const HDR_VTABLE_FLAG_IN_WITNESS: i64 = 1;
pub const HDR_VTABLE_FLAG_IN_COMPRESSED_SCC: i64 = 4;

/// Additional `TalqorList::flags` bits reserved for Milestone 3C SSCC.
pub const LIST_FLAG_IN_COMPRESSED_SCC: u64 = 1 << 8;
pub const LIST_FLAG_IN_OLD_WITNESS: u64 = 1 << 9;

/// Per-container `gc_flags: u8` bitmask (`TalqorTuple`, `Dict`, `Closure`, `Iterator`, `Task`).
pub const GC_FLAG_BUFFERED: u8 = 1 << 0;
pub const GC_FLAG_IN_OLD: u8 = 1 << 1;
pub const GC_FLAG_IN_COMPRESSED_SCC: u8 = 1 << 2;

/// Intrusive `u32 gc_buf_slot` encoding shared symmetrically by `PurpleBuffer`, `S_NEW`, and `S_OLD`.
/// - `0`: unbuffered;
/// - bits `0..30` (`& GC_BUF_SLOT_INDEX_MASK`): 1-based index (`idx + 1`) into `GcNodeBuffer::nodes`;
/// - bit `31` (`GC_BUF_SLOT_OLD_BIT`): `1` iff resident in `S_OLD`, `0` iff in `S_NEW` or `PURPLE_ROOTS`.
pub const GC_BUF_SLOT_OLD_BIT: u32 = 1 << 31;
pub const GC_BUF_SLOT_INDEX_MASK: u32 = !GC_BUF_SLOT_OLD_BIT;

/// Phase 5B/6C scheduling budget modes (default = `COUPLED`, preserving Theorem 3B).
pub const SSCC_MAJOR_BUDGET_COUPLED: i64 = 0;
pub const SSCC_MAJOR_BUDGET_DECOUPLED: i64 = 1;
pub const SSCC_MAJOR_BUDGET_FIXED: i64 = 2;
/// Phase 6C Direction 2: anti-inversion decoupled major threshold (`T_major_AI`) + `W`-nonempty backstop.
pub const SSCC_MAJOR_BUDGET_ANTI_INVERSION: i64 = 3;

/// Phase Fix-5A Experiment 4 deliberately unsafe hazard modes (default = `NONE`).
pub const SSCC_UNSAFE_HAZARD_NONE: i64 = 0;
/// Hazard A: skip SSCC store-barrier witness registration when runtime `rc(receiver) == 1`.
pub const SSCC_UNSAFE_HAZARD_RC1: i64 = 1;
/// Hazard B: omit Guardrail B (`MayNotAlias(u, v)` / `u != v`) in `FreshDisjoint` & `UniqueOwnedDisjoint`.
pub const SSCC_UNSAFE_HAZARD_NO_SELF_CHECK: i64 = 2;

/// Static per-site hazard audit bitmask for `--sscc-hazard-shadow` (`TALQOR_HAZARD_SHADOW_JSON`).
pub const HAZARD_SITE_ELIDED: u64 = 1 << 0;
pub const HAZARD_SITE_BORROWED_RECV: u64 = 1 << 1;
pub const HAZARD_SITE_UNOWNED_RECV: u64 = 1 << 2;
pub const HAZARD_SITE_WOULD_ELIDE_BORROWED: u64 = 1 << 3;
pub const HAZARD_SITE_WOULD_ELIDE_NOSELF: u64 = 1 << 4;
/// Probe-call runtime flag: `val_ptr` holds a slot index into `rx_ptr` (for split `*_set_tag`).
pub const HAZARD_PROBE_VAL_IS_SLOT_IDX: u64 = 1 << 32;
/// Exponential minor-backoff upper cap (exact symmetric mirror of `GC_ADAPTIVE_MAX_THRESHOLD`).
pub const SSCC_MINOR_BACKOFF_MAX: usize = 1 << 20;
/// Exponential major-backoff upper cap for anti-inversion mode (preserves Theorem 3B-AI liveness).
pub const SSCC_MAJOR_BACKOFF_MAX: usize = 1 << 20;

#[inline(always)]
pub const fn sscc_minor_threshold(live_cycle_capable: usize) -> usize {
    let half = live_cycle_capable / 2;
    if half > SSCC_MIN_THRESHOLD {
        half
    } else {
        SSCC_MIN_THRESHOLD
    }
}

#[inline(always)]
pub const fn sscc_minor_threshold_with_backoff(
    live_cycle_capable: usize,
    adaptive_minor_threshold: usize,
    minor_backoff: bool,
) -> usize {
    let base = sscc_minor_threshold(live_cycle_capable);
    if !minor_backoff {
        return base;
    }
    let m = if adaptive_minor_threshold > base {
        adaptive_minor_threshold
    } else {
        base
    };
    if m > SSCC_MINOR_BACKOFF_MAX {
        SSCC_MINOR_BACKOFF_MAX
    } else {
        m
    }
}

#[inline(always)]
pub const fn sscc_major_threshold_decoupled(live_cycle_capable: usize) -> usize {
    let half_live = live_cycle_capable / 2;
    if half_live > SSCC_MIN_THRESHOLD {
        half_live
    } else {
        SSCC_MIN_THRESHOLD
    }
}

/// Phase 6C Direction 2 anti-inversion Major GC threshold (Theorem 3B-AI):
/// `T_major_AI(L_base, L, b_maj) = max(4096, min(b_maj, 1<<20), L_base, floor(2*L/3))`.
/// Strictly independent of compressed witness cardinality `|S_old|`.
#[inline(always)]
pub const fn sscc_major_threshold_anti_inversion(
    epoch_live_base: usize,
    live_cycle_capable: usize,
    adaptive_major_threshold: usize,
) -> usize {
    let mut m = SSCC_MIN_THRESHOLD;
    let clamped_backoff = if adaptive_major_threshold > SSCC_MAJOR_BACKOFF_MAX {
        SSCC_MAJOR_BACKOFF_MAX
    } else {
        adaptive_major_threshold
    };
    if clamped_backoff > m {
        m = clamped_backoff;
    }
    if epoch_live_base > m {
        m = epoch_live_base;
    }
    let two_thirds_live = ((live_cycle_capable as u128).saturating_mul(2) / 3) as usize;
    if two_thirds_live > m {
        m = two_thirds_live;
    }
    m
}

/// Theorem 3B-AI `W`-nonempty liveness backstop when `S_old = ∅` and `S_new ≠ ∅`:
/// guarantees automatic collection within `max(B_max, L_w_base)` cycle-capable allocations
/// even when adaptive minor backoff keeps `|S_new| < T_minor`.
#[inline(always)]
pub const fn sscc_w_liveness_backstop(w_only_live_base: usize) -> usize {
    if w_only_live_base > SSCC_MINOR_BACKOFF_MAX {
        w_only_live_base
    } else {
        SSCC_MINOR_BACKOFF_MAX
    }
}

#[inline(always)]
pub const fn sscc_major_threshold(s_old_len: usize, live_cycle_capable: usize) -> usize {
    let twice_old = s_old_len.saturating_mul(2);
    let half_live = live_cycle_capable / 2;
    let m = if twice_old > half_live {
        twice_old
    } else {
        half_live
    };
    if m > SSCC_MIN_THRESHOLD {
        m
    } else {
        SSCC_MIN_THRESHOLD
    }
}

// ---------------------------------------------------------------------------
// Symmetric O(1)-removable GC node buffers (`PURPLE_ROOTS`, `S_NEW`, `S_OLD`)
// ---------------------------------------------------------------------------

/// Backing slot-index strategy for [`GcNodeBuffer`]:
/// - Default runtime (`IntrusiveHeaderSlots` ZST in `runtime.rs`): stores `(idx + 1) | old_bit`
///   directly inside each heap node's `gc_buf_slot: u32` (0 extra header bytes, 0 hash ops).
/// - Legacy ablation (`--features legacy-gc-buffer`) & fake-pointer unit tests (`MapSlotStore`):
///   side `SsccKeyMap<usize>` index table.
pub trait GcSlotStore: Default {
    /// Look up the 0-based index of `key` in this buffer (`None` if absent or in the other generation).
    ///
    /// # Safety
    /// For intrusive implementations, `key` must refer to a valid live heap allocation of type `key.0`.
    unsafe fn get_index(&self, key: (i64, usize), is_old: bool) -> Option<usize>;

    /// Record 0-based `idx` for `key` in this buffer.
    ///
    /// # Safety
    /// Same pointer-validity precondition as [`Self::get_index`].
    unsafe fn set_index(&mut self, key: (i64, usize), is_old: bool, idx: usize);

    /// Remove `key` from this buffer's index and return its former 0-based index if present.
    ///
    /// # Safety
    /// Same pointer-validity precondition as [`Self::get_index`].
    unsafe fn clear_index(&mut self, key: (i64, usize), is_old: bool) -> Option<usize>;

    /// Clear all index entries corresponding to `drained` (called by `drain_all` and `clear`).
    ///
    /// # Safety
    /// Every element in `drained` must refer to a valid live heap allocation (or `MapSlotStore` ignores ptrs).
    unsafe fn clear_all(&mut self, drained: &[(i64, usize)], is_old: bool);
}

#[derive(Default)]
pub struct MapSlotStore {
    indices: SsccKeyMap<usize>,
}

impl GcSlotStore for MapSlotStore {
    #[inline(always)]
    unsafe fn get_index(&self, key: (i64, usize), _is_old: bool) -> Option<usize> {
        self.indices.get(&key).copied()
    }

    #[inline(always)]
    unsafe fn set_index(&mut self, key: (i64, usize), _is_old: bool, idx: usize) {
        self.indices.insert(key, idx);
    }

    #[inline(always)]
    unsafe fn clear_index(&mut self, key: (i64, usize), _is_old: bool) -> Option<usize> {
        self.indices.remove(&key)
    }

    #[inline(always)]
    unsafe fn clear_all(&mut self, _drained: &[(i64, usize)], _is_old: bool) {
        self.indices.clear();
    }
}

/// Symmetric flat `Vec` + pluggable `O(1)` slot store shared identically by
/// `PURPLE_ROOTS` (`br-fixed` / `br-adaptive`), `S_NEW`, and `S_OLD` (`sscc`).
#[derive(Default)]
pub struct GcNodeBuffer<S: GcSlotStore = MapSlotStore, const IS_OLD: bool = false> {
    nodes: Vec<(i64, usize)>,
    slots: S,
}

impl<S: GcSlotStore, const IS_OLD: bool> GcNodeBuffer<S, IS_OLD> {
    #[inline]
    pub fn new() -> Self {
        Self::default()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    #[inline]
    pub fn contains(&self, key: (i64, usize)) -> bool {
        unsafe { self.slots.get_index(key, IS_OLD).is_some() }
    }

    /// Insert `key` if absent. Returns `(new_len, newly_inserted)`.
    #[inline]
    pub fn insert(&mut self, key: (i64, usize)) -> (usize, bool) {
        if unsafe { self.slots.get_index(key, IS_OLD).is_none() } {
            let idx = self.nodes.len();
            self.nodes.push(key);
            unsafe { self.slots.set_index(key, IS_OLD, idx) };
            (self.nodes.len(), true)
        } else {
            (self.nodes.len(), false)
        }
    }

    /// Remove `key` in `O(1)` via swap-remove. Returns `(new_len, removed)`.
    #[inline]
    pub fn remove(&mut self, key: (i64, usize)) -> (usize, bool) {
        if let Some(idx) = unsafe { self.slots.clear_index(key, IS_OLD) } {
            let last_idx = self.nodes.len() - 1;
            if idx != last_idx {
                let moved = self.nodes[last_idx];
                self.nodes.swap_remove(idx);
                unsafe { self.slots.set_index(moved, IS_OLD, idx) };
            } else {
                self.nodes.pop();
            }
            (self.nodes.len(), true)
        } else {
            (self.nodes.len(), false)
        }
    }

    #[inline]
    pub fn drain_all(&mut self) -> Vec<(i64, usize)> {
        let drained = std::mem::take(&mut self.nodes);
        unsafe { self.slots.clear_all(&drained, IS_OLD) };
        drained
    }

    #[inline]
    pub fn clear(&mut self) {
        unsafe { self.slots.clear_all(&self.nodes, IS_OLD) };
        self.nodes.clear();
    }

    #[inline]
    pub fn as_slice(&self) -> &[(i64, usize)] {
        &self.nodes
    }
}

pub type WitnessSet<S = MapSlotStore, const IS_OLD: bool = false> = GcNodeBuffer<S, IS_OLD>;

#[derive(Default)]
pub struct GenerationalWitnessState<S: GcSlotStore = MapSlotStore> {
    pub s_new: GcNodeBuffer<S, false>,
    pub s_old: GcNodeBuffer<S, true>,
    pub cycle_allocs_since_major: usize,
    /// Monotonic count of cycle-capable allocations since startup/reset (used by fixed-index alignment).
    pub total_cycle_allocs: u64,
    pub s_new_peak: usize,
    pub s_old_peak: usize,
    /// Opt-in `--sscc-minor-backoff` adaptive threshold (`0` means initial `SSCC_MIN_THRESHOLD`).
    pub adaptive_minor_threshold: usize,
    /// Phase 6C anti-inversion Major epoch live-cycle-capable snapshot `L_base`.
    pub major_epoch_live_base: usize,
    /// Phase 6C anti-inversion adaptive Major backoff floor `b_maj` (clamped to `SSCC_MAJOR_BACKOFF_MAX`).
    pub adaptive_major_threshold: usize,
    /// Phase 6C Theorem 3B-AI `W`-nonempty backstop allocation counter while `S_old = ∅, S_new ≠ ∅`.
    pub w_only_allocs_since_gc: usize,
    /// Phase 6C Theorem 3B-AI live snapshot frozen when `W` transitions empty -> non-empty with `S_old = ∅`.
    pub w_only_live_base: usize,
    /// Active nesting depth of embedded-`InlineStruct` mutating method calls (`#120` item 4).
    /// While `> 0`, `--sscc-compress-scc` compression is suppressed during GC so pre-witnessed
    /// children cannot be `compressed_discard`ed and uncompressed roots cannot be newly compressed.
    pub compress_suppress_depth: u32,
}

impl<S: GcSlotStore> GenerationalWitnessState<S> {
    #[inline]
    pub fn new() -> Self {
        Self::default()
    }

    #[inline]
    pub fn total_len(&self) -> usize {
        self.s_new.len() + self.s_old.len()
    }

    #[inline]
    pub fn contains_any(&self, key: (i64, usize)) -> bool {
        self.s_new.contains(key) || self.s_old.contains(key)
    }

    /// Insert into `S_NEW` preserving strict disjointness `S_NEW ∩ S_OLD = ∅`.
    /// Returns `true` iff `key` was newly inserted.
    #[inline]
    pub fn insert_new(&mut self, key: (i64, usize)) -> bool {
        if self.s_old.contains(key) {
            return false;
        }
        let (new_len, inserted) = self.s_new.insert(key);
        if new_len > self.s_new_peak {
            self.s_new_peak = new_len;
        }
        inserted
    }

    /// Promote `key` into `S_OLD` (removing from `S_NEW` if present).
    /// Returns `true` iff `key` was newly added to `S_OLD`.
    #[inline]
    pub fn promote_to_old(&mut self, key: (i64, usize)) -> bool {
        let _ = self.s_new.remove(key);
        let (old_len, inserted) = self.s_old.insert(key);
        if old_len > self.s_old_peak {
            self.s_old_peak = old_len;
        }
        inserted
    }

    /// Remove `key` from whichever generation holds it (`S_NEW` or `S_OLD`) in `O(1)`.
    /// Resets `cycle_allocs_since_major` if `S_OLD` becomes empty via ARC drops.
    #[inline]
    pub fn remove_any(&mut self, key: (i64, usize)) -> bool {
        let (_, removed_new) = self.s_new.remove(key);
        if removed_new {
            if self.total_len() == 0 {
                self.w_only_allocs_since_gc = 0;
                self.w_only_live_base = 0;
            }
            return true;
        }
        let (old_len, removed_old) = self.s_old.remove(key);
        if removed_old && old_len == 0 {
            self.cycle_allocs_since_major = 0;
            self.major_epoch_live_base = 0;
        }
        if removed_old && self.total_len() == 0 {
            self.w_only_allocs_since_gc = 0;
            self.w_only_live_base = 0;
        }
        removed_old
    }

    /// Drain `S_NEW` only for a minor collection (`S_OLD` stays intact with `IN_WITNESS = 1`).
    #[inline]
    pub fn drain_minor(&mut self) -> Vec<(i64, usize)> {
        self.w_only_allocs_since_gc = 0;
        self.w_only_live_base = 0;
        self.s_new.drain_all()
    }

    /// Drain both `S_NEW` and `S_OLD` for a major collection and reset `cycle_allocs_since_major`.
    pub fn drain_major(&mut self) -> Vec<(i64, usize)> {
        self.cycle_allocs_since_major = 0;
        self.major_epoch_live_base = 0;
        self.w_only_allocs_since_gc = 0;
        self.w_only_live_base = 0;
        let mut combined = self.s_new.drain_all();
        let old = self.s_old.drain_all();
        if combined.is_empty() {
            return old;
        }
        if !old.is_empty() {
            combined.reserve(old.len());
            combined.extend(old);
        }
        combined
    }

    /// Zero-overhead amortized major trigger checked on cycle-capable allocation (default coupled mode).
    #[inline]
    pub fn note_cycle_alloc_needs_major(&mut self, live_cycle_capable: usize) -> bool {
        self.note_cycle_alloc_needs_major_with_policy(
            live_cycle_capable,
            SSCC_MAJOR_BUDGET_COUPLED,
            0,
        )
    }

    /// Policy-parameterized cycle-capable allocation trigger supporting:
    /// - `SSCC_MAJOR_BUDGET_COUPLED` (default): `max(4096, 2*|S_old|, L/2)` when `S_old != ∅`;
    /// - `SSCC_MAJOR_BUDGET_DECOUPLED`: `max(4096, L/2)` independent of `|S_old|` when `S_old != ∅`;
    /// - `SSCC_MAJOR_BUDGET_FIXED`: exact monotonic `total_cycle_allocs % fixed_interval == 0` when `W != ∅`.
    #[inline]
    pub fn note_cycle_alloc_needs_major_with_policy(
        &mut self,
        live_cycle_capable: usize,
        major_budget_mode: i64,
        fixed_interval: u64,
    ) -> bool {
        self.total_cycle_allocs = self.total_cycle_allocs.saturating_add(1);
        match major_budget_mode {
            SSCC_MAJOR_BUDGET_FIXED => {
                if !self.s_old.is_empty() {
                    self.cycle_allocs_since_major = self.cycle_allocs_since_major.saturating_add(1);
                }
                fixed_interval > 0
                    && (self.total_cycle_allocs % fixed_interval) == 0
                    && self.total_len() > 0
            }
            SSCC_MAJOR_BUDGET_DECOUPLED => {
                if self.s_old.is_empty() {
                    return false;
                }
                self.cycle_allocs_since_major = self.cycle_allocs_since_major.saturating_add(1);
                self.cycle_allocs_since_major >= sscc_major_threshold_decoupled(live_cycle_capable)
            }
            SSCC_MAJOR_BUDGET_ANTI_INVERSION => {
                if !self.s_old.is_empty() {
                    self.w_only_allocs_since_gc = 0;
                    self.w_only_live_base = 0;
                    if self.major_epoch_live_base == 0 {
                        self.major_epoch_live_base = live_cycle_capable;
                    }
                    self.cycle_allocs_since_major =
                        self.cycle_allocs_since_major.saturating_add(1);
                    self.cycle_allocs_since_major
                        >= sscc_major_threshold_anti_inversion(
                            self.major_epoch_live_base,
                            live_cycle_capable,
                            self.adaptive_major_threshold,
                        )
                } else if !self.s_new.is_empty() {
                    if self.w_only_live_base == 0 {
                        self.w_only_live_base = live_cycle_capable;
                    }
                    self.w_only_allocs_since_gc = self.w_only_allocs_since_gc.saturating_add(1);
                    self.w_only_allocs_since_gc >= sscc_w_liveness_backstop(self.w_only_live_base)
                } else {
                    self.w_only_allocs_since_gc = 0;
                    self.w_only_live_base = 0;
                    false
                }
            }
            _ => {
                if self.s_old.is_empty() {
                    return false;
                }
                self.cycle_allocs_since_major = self.cycle_allocs_since_major.saturating_add(1);
                self.cycle_allocs_since_major
                    >= sscc_major_threshold(self.s_old.len(), live_cycle_capable)
            }
        }
    }

    #[inline]
    pub fn needs_minor(&self, live_cycle_capable: usize) -> bool {
        self.s_new.len() >= sscc_minor_threshold(live_cycle_capable)
    }

    #[inline]
    pub fn needs_minor_with_backoff(
        &self,
        live_cycle_capable: usize,
        minor_backoff: bool,
    ) -> bool {
        self.s_new.len()
            >= sscc_minor_threshold_with_backoff(
                live_cycle_capable,
                self.adaptive_minor_threshold,
                minor_backoff,
            )
    }

    #[inline]
    pub fn effective_minor_threshold(
        &self,
        live_cycle_capable: usize,
        minor_backoff: bool,
    ) -> usize {
        sscc_minor_threshold_with_backoff(
            live_cycle_capable,
            self.adaptive_minor_threshold,
            minor_backoff,
        )
    }

    /// Update adaptive minor threshold after a Minor GC when `--sscc-minor-backoff` is enabled
    /// (symmetric mirror of `br-adaptive` in `runtime.rs`). Returns `(next_threshold, doubled)`.
    #[inline]
    pub fn update_minor_backoff_after_collect(
        &mut self,
        live_cycle_capable: usize,
        reclaimed: usize,
        total_visited: usize,
    ) -> (usize, bool) {
        let live_scaled = sscc_minor_threshold(live_cycle_capable);
        let cur = self.adaptive_minor_threshold.max(SSCC_MIN_THRESHOLD);
        let (next, doubled) = if reclaimed == 0 {
            let n = cur
                .saturating_mul(2)
                .max(live_scaled)
                .min(SSCC_MINOR_BACKOFF_MAX);
            (n, n > cur)
        } else if reclaimed.saturating_mul(4) >= total_visited {
            let n = (cur / 2)
                .max(live_scaled)
                .max(SSCC_MIN_THRESHOLD)
                .min(SSCC_MINOR_BACKOFF_MAX);
            (n, false)
        } else {
            let n = cur.max(live_scaled).min(SSCC_MINOR_BACKOFF_MAX);
            (n, false)
        };
        self.adaptive_minor_threshold = next;
        (next, doubled)
    }

    #[inline]
    pub fn needs_major(&self, live_cycle_capable: usize) -> bool {
        !self.s_old.is_empty()
            && self.cycle_allocs_since_major
                >= sscc_major_threshold(self.s_old.len(), live_cycle_capable)
    }

    #[inline]
    pub fn needs_major_with_policy(
        &self,
        live_cycle_capable: usize,
        major_budget_mode: i64,
    ) -> bool {
        match major_budget_mode {
            SSCC_MAJOR_BUDGET_FIXED => false,
            SSCC_MAJOR_BUDGET_DECOUPLED => {
                !self.s_old.is_empty()
                    && self.cycle_allocs_since_major
                        >= sscc_major_threshold_decoupled(live_cycle_capable)
            }
            SSCC_MAJOR_BUDGET_ANTI_INVERSION => {
                if !self.s_old.is_empty() {
                    let base = if self.major_epoch_live_base == 0 {
                        live_cycle_capable
                    } else {
                        self.major_epoch_live_base
                    };
                    self.cycle_allocs_since_major
                        >= sscc_major_threshold_anti_inversion(
                            base,
                            live_cycle_capable,
                            self.adaptive_major_threshold,
                        )
                } else if !self.s_new.is_empty() {
                    let base = if self.w_only_live_base == 0 {
                        live_cycle_capable
                    } else {
                        self.w_only_live_base
                    };
                    self.w_only_allocs_since_gc >= sscc_w_liveness_backstop(base)
                } else {
                    false
                }
            }
            _ => self.needs_major(live_cycle_capable),
        }
    }

    /// Latch epoch live snapshot after a Minor GC completes (used by anti-inversion mode).
    #[inline]
    pub fn on_minor_collect_completed(&mut self, live_after: usize, s_old_was_empty: bool) {
        if s_old_was_empty && !self.s_old.is_empty() {
            self.major_epoch_live_base = live_after;
        } else if self.s_old.is_empty() {
            self.major_epoch_live_base = 0;
        }
        self.w_only_allocs_since_gc = 0;
        self.w_only_live_base = if self.s_old.is_empty() && !self.s_new.is_empty() {
            live_after
        } else {
            0
        };
    }

    /// Update anti-inversion Major epoch live snapshot and bounded adaptive Major backoff floor.
    /// Returns `(next_major_backoff, doubled)`.
    #[inline]
    pub fn update_major_backoff_after_collect(
        &mut self,
        live_after: usize,
        reclaimed: usize,
        total_visited: usize,
    ) -> (usize, bool) {
        self.major_epoch_live_base = if self.s_old.is_empty() {
            0
        } else {
            live_after
        };
        self.w_only_allocs_since_gc = 0;
        self.w_only_live_base = if self.s_old.is_empty() && !self.s_new.is_empty() {
            live_after
        } else {
            0
        };
        let cur = self.adaptive_major_threshold.max(SSCC_MIN_THRESHOLD);
        let (next, doubled) = if reclaimed == 0 {
            let n = cur.saturating_mul(2).min(SSCC_MAJOR_BACKOFF_MAX);
            (n, n > cur)
        } else if reclaimed.saturating_mul(4) >= total_visited {
            let n = (cur / 2)
                .max(live_after / 2)
                .max(SSCC_MIN_THRESHOLD)
                .min(SSCC_MAJOR_BACKOFF_MAX);
            (n, false)
        } else {
            let n = cur.min(SSCC_MAJOR_BACKOFF_MAX);
            (n, false)
        };
        self.adaptive_major_threshold = next;
        (next, doubled)
    }

    #[inline]
    pub fn enter_inline_mut(&mut self) {
        self.compress_suppress_depth = self.compress_suppress_depth.saturating_add(1);
    }

    #[inline]
    pub fn exit_inline_mut(&mut self) {
        self.compress_suppress_depth = self.compress_suppress_depth.saturating_sub(1);
    }

    #[inline]
    pub fn effective_compress_scc(&self, compress_scc: bool) -> bool {
        compress_scc && self.compress_suppress_depth == 0
    }

    #[inline]
    pub fn clear(&mut self) {
        self.s_new.clear();
        self.s_old.clear();
        self.cycle_allocs_since_major = 0;
        self.total_cycle_allocs = 0;
        self.s_new_peak = 0;
        self.s_old_peak = 0;
        self.adaptive_minor_threshold = 0;
        self.major_epoch_live_base = 0;
        self.adaptive_major_threshold = 0;
        self.w_only_allocs_since_gc = 0;
        self.w_only_live_base = 0;
        self.compress_suppress_depth = 0;
    }
}

// ---------------------------------------------------------------------------
// Iterative Explicit-Stack Tarjan SCC Survivor Classifier (Guardrail C)
// ---------------------------------------------------------------------------

#[derive(Debug, Default, PartialEq, Eq)]
pub struct LiveSccClassification {
    /// Drained witnesses lying in trivial (acyclic) SCCs of `G[live_set]`: discard permanently.
    pub acyclic_discard: Vec<(i64, usize)>,
    /// Opt-in `--sscc-compress-scc` only: drained witnesses in a non-trivial live SCC displaced
    /// by the single surviving representative. Together with `acyclic_discard` and
    /// `promote_to_old` (excluding the experimental fallback re-election of an undrained node in
    /// a witnessless split SCC), this partitions `drained_witnesses ∩ live_set` into 3 disjoint buckets.
    pub compressed_discard: Vec<(i64, usize)>,
    /// Live-cycle witnesses to promote into `S_OLD` (never duplicates an existing `S_OLD` entry).
    pub promote_to_old: Vec<(i64, usize)>,
    /// Opt-in `--sscc-compress-scc` only: redundant existing `S_OLD` witnesses displaced when
    /// another `S_OLD` member in the same SCC is kept as sole representative.
    pub remove_from_old: Vec<(i64, usize)>,
    /// Opt-in `--sscc-compress-scc` only: every node in each witnessed non-trivial live SCC
    /// that must have `IN_COMPRESSED_SCC = 1` set.
    pub mark_compressed: Vec<(i64, usize)>,
    /// Opt-in `--sscc-compress-scc` on major collection only: nodes in trivial live SCCs
    /// whose `IN_COMPRESSED_SCC` bit may be cleared back to `0`.
    pub clear_compressed: Vec<(i64, usize)>,
}

/// Per-invocation scan-work and temporary heap-container telemetry for `classify_live_sccs`.
/// Only collected when `stats` is `Some(...)` (i.e. `--runtime-counters-json` enabled).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct GcScanStats {
    pub nodes_visited: u64,
    pub edges_visited: u64,
    pub temp_allocations: u64,
    pub temp_bytes: u64,
    pub fvs_sccs_replaced: u64,
    pub fvs_witnesses_saved: u64,
}

#[cfg(any(feature = "runtime-counters", test))]
#[inline(always)]
fn record_vec_cap<T>(v: &Vec<T>, stats: &mut GcScanStats) {
    let cap = v.capacity();
    if cap > 0 {
        stats.temp_allocations = stats.temp_allocations.saturating_add(1);
        stats.temp_bytes = stats
            .temp_bytes
            .saturating_add((cap.saturating_mul(std::mem::size_of::<T>())) as u64);
    }
}

#[cfg(any(feature = "runtime-counters", test))]
#[inline(always)]
fn record_map_cap<K, V, S>(m: &HashMap<K, V, S>, stats: &mut GcScanStats) {
    let cap = m.capacity();
    if cap > 0 {
        let slot_bytes = std::mem::size_of::<K>() + std::mem::size_of::<V>() + 1;
        stats.temp_allocations = stats.temp_allocations.saturating_add(1);
        stats.temp_bytes = stats
            .temp_bytes
            .saturating_add((cap.saturating_mul(slot_bytes)) as u64);
    }
}

/// Run iterative (non-recursive, heap-stack) Tarjan SCC on the induced subgraph `G[live_set]`
/// and classify surviving witnesses per ADR 0014 §3.3 Guardrail C.
///
/// Caller contract:
/// - Clear `IN_WITNESS` upfront on all drained witnesses before classification, re-set
///   `IN_WITNESS = 1` on `promote_to_old`, and clear `IN_WITNESS = 0` on `remove_from_old`.
/// - Prune `WitnessDiagRegistry::remove_witness` for `acyclic_discard`, `compressed_discard`,
///   `remove_from_old`, and ARC-freed nodes so slab address reuse never misattributes sites.
/// - Because `live_set` produced by Phase 2 (Rescue Black) is closed under outgoing strong
///   cycle-capable edges, a node `w ∈ live_set` lies in a trivial SCC of `G[live_set]`
///   (`|K| == 1` and no self-loop) iff `w` lies on **no** strong cycle anywhere in `G_heap`.
/// - When `compress_scc == false` (Base SSCC): every drained witness in a non-trivial SCC
///   is promoted to `S_OLD` (never dropped, preventing figure-8 split leaks).
/// - When `compress_scc == true` (opt-in `--sscc-compress-scc`): each witnessed non-trivial
///   SCC retains strictly one representative in `S_OLD` (preferring an existing `S_OLD`
///   witness during minor scans to avoid churn) and marks every node in the SCC compressed.
/// - When `is_major == true`, `is_already_in_old` is ignored because `S_OLD` has been drained.
pub fn classify_live_sccs<FEdge, FOld>(
    drained_witnesses: &[(i64, usize)],
    live_set: &SsccKeySet,
    is_already_in_old: FOld,
    for_each_edge: FEdge,
    compress_scc: bool,
    is_major: bool,
) -> LiveSccClassification
where
    FEdge: FnMut((i64, usize), &mut dyn FnMut((i64, usize))),
    FOld: Fn((i64, usize)) -> bool,
{
    classify_live_sccs_with_stats(
        drained_witnesses,
        live_set,
        is_already_in_old,
        for_each_edge,
        compress_scc,
        is_major,
        None,
    )
}

/// Instrumented variant of `classify_live_sccs` used when `--runtime-counters-json` is enabled.
/// Passing `stats = None` executes zero telemetry updates.
pub fn classify_live_sccs_with_stats<FEdge, FOld>(
    drained_witnesses: &[(i64, usize)],
    live_set: &SsccKeySet,
    is_already_in_old: FOld,
    mut for_each_edge: FEdge,
    compress_scc: bool,
    is_major: bool,
    mut stats: Option<&mut GcScanStats>,
) -> LiveSccClassification
where
    FEdge: FnMut((i64, usize), &mut dyn FnMut((i64, usize))),
    FOld: Fn((i64, usize)) -> bool,
{
    let mut result = LiveSccClassification::default();
    let n = live_set.len();
    if n == 0 {
        return result;
    }

    // Build compact dense 0..n index over `live_set`.
    let mut id_to_node: Vec<(i64, usize)> = Vec::with_capacity(n);
    let mut node_to_id: SsccKeyMap<usize> =
        SsccKeyMap::with_capacity_and_hasher(n, BuildHasherDefault::default());
    for &node in live_set {
        let id = id_to_node.len();
        id_to_node.push(node);
        node_to_id.insert(node, id);
    }

    let mut is_drained = vec![false; n];
    for &w in drained_witnesses {
        if let Some(&id) = node_to_id.get(&w) {
            is_drained[id] = true;
        }
    }

    #[cfg(not(any(feature = "runtime-counters", test)))]
    let _ = &mut stats;
    // Build compact induced adjacency list over `live_set`.
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut has_self_loop = vec![false; n];
    #[cfg(any(feature = "runtime-counters", test))]
    let mut build_edges: u64 = 0;
    for u in 0..n {
        let node = id_to_node[u];
        let neighbors = &mut adj[u];
        let self_loop = &mut has_self_loop[u];
        #[cfg(any(feature = "runtime-counters", test))]
        let track_edges = stats.is_some();
        for_each_edge(node, &mut |target| {
            #[cfg(any(feature = "runtime-counters", test))]
            if track_edges {
                build_edges = build_edges.saturating_add(1);
            }
            if let Some(&v) = node_to_id.get(&target) {
                if v == u {
                    *self_loop = true;
                }
                neighbors.push(v);
            }
        });
    }
    #[cfg(any(feature = "runtime-counters", test))]
    if let Some(st) = stats.as_deref_mut() {
        st.nodes_visited = st.nodes_visited.saturating_add(n as u64);
        st.edges_visited = st.edges_visited.saturating_add(build_edges);
    }

    // Iterative Tarjan SCC (explicit heap call stack; safe for N >= 10^6 chains).
    const UNVISITED: u32 = u32::MAX;
    debug_assert!(n < UNVISITED as usize);
    let mut index = vec![UNVISITED; n];
    let mut lowlink = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack: Vec<usize> = Vec::with_capacity(n.min(1024));
    let mut call_stack: Vec<(usize, usize)> = Vec::with_capacity(n.min(1024));
    let mut next_index: u32 = 0;

    let mut scc_members: Vec<usize> = Vec::new();
    let mut existing_old: Vec<(i64, usize)> = Vec::new();
    let mut drained_in_scc: Vec<(i64, usize)> = Vec::new();

    #[cfg(any(feature = "runtime-counters", test))]
    let mut dfs_nodes: u64 = 0;
    #[cfg(any(feature = "runtime-counters", test))]
    let mut dfs_edges: u64 = 0;
    #[cfg(any(feature = "runtime-counters", test))]
    let track_dfs = stats.is_some();

    for start in 0..n {
        if index[start] != UNVISITED {
            continue;
        }
        #[cfg(any(feature = "runtime-counters", test))]
        if track_dfs {
            dfs_nodes = dfs_nodes.saturating_add(1);
        }
        index[start] = next_index;
        lowlink[start] = next_index;
        next_index += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;
        call_stack.push((start, 0));

        while let Some(&(u, edge_idx)) = call_stack.last() {
            if edge_idx < adj[u].len() {
                #[cfg(any(feature = "runtime-counters", test))]
                if track_dfs {
                    dfs_edges = dfs_edges.saturating_add(1);
                }
                let v = adj[u][edge_idx];
                call_stack.last_mut().expect("call stack non-empty").1 = edge_idx + 1;
                if index[v] == UNVISITED {
                    #[cfg(any(feature = "runtime-counters", test))]
                    if track_dfs {
                        dfs_nodes = dfs_nodes.saturating_add(1);
                    }
                    index[v] = next_index;
                    lowlink[v] = next_index;
                    next_index += 1;
                    tarjan_stack.push(v);
                    on_stack[v] = true;
                    call_stack.push((v, 0));
                } else if on_stack[v] && index[v] < lowlink[u] {
                    lowlink[u] = index[v];
                }
            } else {
                call_stack.pop();
                if let Some(&(parent, _)) = call_stack.last() {
                    if lowlink[u] < lowlink[parent] {
                        lowlink[parent] = lowlink[u];
                    }
                }
                if lowlink[u] == index[u] {
                    scc_members.clear();
                    loop {
                        let w = tarjan_stack.pop().expect("tarjan stack non-empty");
                        on_stack[w] = false;
                        scc_members.push(w);
                        if w == u {
                            break;
                        }
                    }

                    let is_cyclic = scc_members.len() > 1 || has_self_loop[u];
                    if !is_cyclic {
                        let node_u = id_to_node[u];
                        if is_drained[u] {
                            result.acyclic_discard.push(node_u);
                        }
                        if compress_scc && is_major {
                            result.clear_compressed.push(node_u);
                        }
                    } else if !compress_scc {
                        // Base SSCC (Guardrail C): NEVER drop live-cycle witnesses.
                        for &m in &scc_members {
                            if is_drained[m] {
                                let node_m = id_to_node[m];
                                if !(!is_major && is_already_in_old(node_m)) {
                                    result.promote_to_old.push(node_m);
                                }
                            }
                        }
                    } else {
                        // Opt-in `--sscc-compress-scc`: keep strictly 1 representative in `S_OLD`,
                        // preferring an existing `S_OLD` witness during minor scans to avoid churn.
                        existing_old.clear();
                        drained_in_scc.clear();
                        for &m in &scc_members {
                            let node_m = id_to_node[m];
                            if !is_major && is_already_in_old(node_m) {
                                existing_old.push(node_m);
                            } else if is_drained[m] {
                                drained_in_scc.push(node_m);
                            }
                        }
                        if !existing_old.is_empty() {
                            for &extra in &existing_old[1..] {
                                result.remove_from_old.push(extra);
                            }
                            result.compressed_discard.extend(drained_in_scc.iter().copied());
                            for &m in &scc_members {
                                result.mark_compressed.push(id_to_node[m]);
                            }
                        } else if let Some(&rep) = drained_in_scc.first() {
                            result.promote_to_old.push(rep);
                            result
                                .compressed_discard
                                .extend(drained_in_scc[1..].iter().copied());
                            for &m in &scc_members {
                                result.mark_compressed.push(id_to_node[m]);
                            }
                        } else if let Some(&rep) = scc_members.first() {
                            // Experimental fallback: re-elect a witness if a compressed SCC
                            // split off from its drained representative (e.g. 4-node asymmetric
                            // split or 2-node self-loop `A->B, B->A, B->B`). Not a full proof.
                            result.promote_to_old.push(id_to_node[rep]);
                            for &m in &scc_members {
                                result.mark_compressed.push(id_to_node[m]);
                            }
                        }
                    }
                }
            }
        }
    }

    #[cfg(any(feature = "runtime-counters", test))]
    if let Some(st) = stats.as_deref_mut() {
        st.nodes_visited = st.nodes_visited.saturating_add(dfs_nodes);
        st.edges_visited = st.edges_visited.saturating_add(dfs_edges);
        record_vec_cap(&id_to_node, st);
        record_map_cap(&node_to_id, st);
        record_vec_cap(&is_drained, st);
        record_vec_cap(&adj, st);
        for neighbors in &adj {
            record_vec_cap(neighbors, st);
        }
        record_vec_cap(&has_self_loop, st);
        record_vec_cap(&index, st);
        record_vec_cap(&lowlink, st);
        record_vec_cap(&on_stack, st);
        record_vec_cap(&tarjan_stack, st);
        record_vec_cap(&call_stack, st);
        record_vec_cap(&scc_members, st);
        record_vec_cap(&existing_old, st);
        record_vec_cap(&drained_in_scc, st);
        record_vec_cap(&result.acyclic_discard, st);
        record_vec_cap(&result.compressed_discard, st);
        record_vec_cap(&result.promote_to_old, st);
        record_vec_cap(&result.remove_from_old, st);
        record_vec_cap(&result.mark_compressed, st);
        record_vec_cap(&result.clear_compressed, st);
    }

    result
}

// ---------------------------------------------------------------------------
// Single-pass BFS-order Contiguous CSR Subgraph & Zero-Alloc-Per-Node Tarjan + DFS-FVS
// ---------------------------------------------------------------------------

pub const CSR_FLAG_LIVE: u8 = 1 << 0;
pub const CSR_FLAG_DRAINED: u8 = 1 << 1;
pub const CSR_FLAG_IN_OLD: u8 = 1 << 2;
pub const CSR_FLAG_SELF_LOOP: u8 = 1 << 3;

/// Compact contiguous Compressed Sparse Row (CSR) representation of the Phase 1
/// visited cycle-capable subgraph, built in a single BFS pass and shared symmetrically
/// across Phase 2 Rescue (`br-*` & `sscc`), Phase 2b Tarjan/DFS-FVS (`sscc`), and
/// Phase 3 White unlinking (zero `Vec<Vec<usize>>` inner allocations, zero `live_set`/`white_set` maps).
pub struct GcSubgraphCsr {
    pub nodes: Vec<(i64, usize)>,
    pub trial_rc: Vec<i64>,
    pub node_to_id: SsccKeyMap<u32>,
    /// Length `nodes.len() + 1`; edges of dense node `u` live in `edges[offsets[u]..offsets[u + 1]]`.
    pub offsets: Vec<u32>,
    pub edges: Vec<u32>,
    /// Bitmask of `CSR_FLAG_*` per dense node.
    pub flags: Vec<u8>,
}

impl GcSubgraphCsr {
    #[inline]
    pub fn with_capacity(node_cap: usize) -> Self {
        Self {
            nodes: Vec::with_capacity(node_cap),
            trial_rc: Vec::with_capacity(node_cap),
            node_to_id: SsccKeyMap::with_capacity_and_hasher(
                node_cap,
                BuildHasherDefault::default(),
            ),
            offsets: Vec::with_capacity(node_cap.saturating_add(1)),
            edges: Vec::with_capacity(node_cap.saturating_mul(2)),
            flags: Vec::with_capacity(node_cap),
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    #[inline]
    pub fn is_white_key(&self, key: (i64, usize)) -> bool {
        self.node_to_id
            .get(&key)
            .is_some_and(|&id| (self.flags[id as usize] & CSR_FLAG_LIVE) == 0)
    }

    #[inline(always)]
    pub fn record_temp_stats(&self, stats: &mut GcScanStats) {
        #[cfg(any(feature = "runtime-counters", test))]
        {
            record_vec_cap(&self.nodes, stats);
            record_vec_cap(&self.trial_rc, stats);
            record_map_cap(&self.node_to_id, stats);
            record_vec_cap(&self.offsets, stats);
            record_vec_cap(&self.edges, stats);
            record_vec_cap(&self.flags, stats);
        }
        #[cfg(not(any(feature = "runtime-counters", test)))]
        {
            let _ = stats;
        }
    }
}

/// Run iterative explicit-stack Tarjan SCC directly over the `CSR_FLAG_LIVE` subset of a
/// pre-built [`GcSubgraphCsr`] (zero per-node `Vec<Vec<usize>>` allocations, zero extra
/// `for_each_strong_cycle_edge` traversal, zero `node_to_id` rebuild).
///
/// Modes:
/// - Base SSCC (`!compress_scc && !compress_fvs`): Guardrail C — retains every live-cycle witness.
/// - Experimental `--sscc-compress-fvs` (`compress_fvs && is_major && !compress_scc`):
///   3-color DFS back-edge FVS construction tracking active gray ancestors on `call_stack`
///   (`in_active_stack`, strictly distinct from Tarjan's `on_stack`). For each non-trivial live
///   SCC `K`, lets `F_K = { v ∈ K | ∃ back edge (u, v) with in_active_stack[v] == 1 }` (including
///   self-loops `u -> u`) and replaces `W_K` with `F_K` iff `0 < |F_K| < |W_K|`, strictly
///   preserving `G[V \ W']` is a DAG with zero overwrite guards (`IN_COMPRESSED_SCC` untouched).
/// - Experimental `--sscc-compress-scc` (`compress_scc`): retains 1 representative per SCC with
///   the 4-line fallback for split witnessless SCCs.
pub fn classify_live_sccs_csr(
    csr: &GcSubgraphCsr,
    compress_scc: bool,
    compress_fvs: bool,
    is_major: bool,
    mut stats: Option<&mut GcScanStats>,
) -> LiveSccClassification {
    let mut result = LiveSccClassification::default();
    let n = csr.nodes.len();
    if n == 0 {
        return result;
    }

    const UNVISITED: u32 = u32::MAX;
    debug_assert!(n < UNVISITED as usize);
    let use_fvs = compress_fvs && is_major && !compress_scc;

    let mut index = vec![UNVISITED; n];
    let mut lowlink = vec![0u32; n];
    let mut on_stack = vec![0u8; n];
    let mut in_active_stack: Vec<u8> = if use_fvs { vec![0u8; n] } else { Vec::new() };
    let mut is_fvs_target: Vec<u8> = if use_fvs { vec![0u8; n] } else { Vec::new() };
    let mut tarjan_stack: Vec<u32> = Vec::with_capacity(n.min(1024));
    let mut call_stack: Vec<(u32, u32)> = Vec::with_capacity(n.min(1024));
    let mut next_index: u32 = 0;

    let mut scc_members: Vec<u32> = Vec::new();
    let mut existing_old: Vec<(i64, usize)> = Vec::new();
    let mut drained_in_scc: Vec<(i64, usize)> = Vec::new();

    #[cfg(not(any(feature = "runtime-counters", test)))]
    let _ = &mut stats;
    #[cfg(any(feature = "runtime-counters", test))]
    let mut dfs_nodes: u64 = 0;
    #[cfg(any(feature = "runtime-counters", test))]
    let mut dfs_edges: u64 = 0;
    #[cfg(any(feature = "runtime-counters", test))]
    let mut fvs_sccs_replaced: u64 = 0;
    #[cfg(any(feature = "runtime-counters", test))]
    let mut fvs_witnesses_saved: u64 = 0;
    #[cfg(any(feature = "runtime-counters", test))]
    let track_dfs = stats.is_some();

    for start in 0..n {
        if (csr.flags[start] & CSR_FLAG_LIVE) == 0 || index[start] != UNVISITED {
            continue;
        }
        #[cfg(any(feature = "runtime-counters", test))]
        if track_dfs {
            dfs_nodes = dfs_nodes.saturating_add(1);
        }
        index[start] = next_index;
        lowlink[start] = next_index;
        next_index += 1;
        tarjan_stack.push(start as u32);
        on_stack[start] = 1;
        if use_fvs {
            in_active_stack[start] = 1;
        }
        call_stack.push((start as u32, csr.offsets[start]));

        while let Some(&(u32_u, e_idx)) = call_stack.last() {
            let u = u32_u as usize;
            let e_end = csr.offsets[u + 1];
            if e_idx < e_end {
                #[cfg(any(feature = "runtime-counters", test))]
                if track_dfs {
                    dfs_edges = dfs_edges.saturating_add(1);
                }
                let v = csr.edges[e_idx as usize] as usize;
                call_stack.last_mut().expect("call stack non-empty").1 = e_idx + 1;
                debug_assert!(
                    (csr.flags[v] & CSR_FLAG_LIVE) != 0,
                    "live_set must be closed under outgoing strong edges"
                );
                if index[v] == UNVISITED {
                    #[cfg(any(feature = "runtime-counters", test))]
                    if track_dfs {
                        dfs_nodes = dfs_nodes.saturating_add(1);
                    }
                    index[v] = next_index;
                    lowlink[v] = next_index;
                    next_index += 1;
                    tarjan_stack.push(v as u32);
                    on_stack[v] = 1;
                    if use_fvs {
                        in_active_stack[v] = 1;
                    }
                    call_stack.push((v as u32, csr.offsets[v]));
                } else {
                    if use_fvs && in_active_stack[v] != 0 {
                        is_fvs_target[v] = 1;
                    }
                    if on_stack[v] != 0 && index[v] < lowlink[u] {
                        lowlink[u] = index[v];
                    }
                }
            } else {
                call_stack.pop();
                if use_fvs {
                    in_active_stack[u] = 0;
                }
                if let Some(&(parent, _)) = call_stack.last() {
                    let p = parent as usize;
                    if lowlink[u] < lowlink[p] {
                        lowlink[p] = lowlink[u];
                    }
                }
                if lowlink[u] == index[u] {
                    scc_members.clear();
                    loop {
                        let w = tarjan_stack.pop().expect("tarjan stack non-empty");
                        on_stack[w as usize] = 0;
                        scc_members.push(w);
                        if w as usize == u {
                            break;
                        }
                    }

                    let is_cyclic =
                        scc_members.len() > 1 || (csr.flags[u] & CSR_FLAG_SELF_LOOP) != 0;
                    if !is_cyclic {
                        let node_u = csr.nodes[u];
                        if (csr.flags[u] & CSR_FLAG_DRAINED) != 0 {
                            result.acyclic_discard.push(node_u);
                        }
                        if compress_scc && is_major {
                            result.clear_compressed.push(node_u);
                        }
                    } else if use_fvs {
                        // Major-GC 3-color DFS-FVS (`--sscc-compress-fvs`):
                        // Replace W_K = (drained ∩ K) ∪ (S_OLD ∩ K) with F_K iff 0 < |F_K| < |W_K|.
                        let mut w_count: usize = 0;
                        let mut f_count: usize = 0;
                        for &m in &scc_members {
                            let mi = m as usize;
                            if (csr.flags[mi] & (CSR_FLAG_DRAINED | CSR_FLAG_IN_OLD)) != 0 {
                                w_count += 1;
                            }
                            if is_fvs_target[mi] != 0 {
                                f_count += 1;
                            }
                        }
                        assert!(
                            f_count > 0,
                            "DFS-FVS invariant violated: cyclic SCC had 0 active-stack back edges"
                        );
                        if w_count > 0 && f_count < w_count {
                            #[cfg(any(feature = "runtime-counters", test))]
                            if track_dfs {
                                fvs_sccs_replaced = fvs_sccs_replaced.saturating_add(1);
                                fvs_witnesses_saved = fvs_witnesses_saved
                                    .saturating_add((w_count - f_count) as u64);
                            }
                            for &m in &scc_members {
                                let mi = m as usize;
                                let node_m = csr.nodes[mi];
                                let was_old = (csr.flags[mi] & CSR_FLAG_IN_OLD) != 0;
                                let was_drained = (csr.flags[mi] & CSR_FLAG_DRAINED) != 0;
                                if is_fvs_target[mi] != 0 {
                                    if !was_old {
                                        result.promote_to_old.push(node_m);
                                    }
                                } else if was_old {
                                    result.remove_from_old.push(node_m);
                                } else if was_drained {
                                    result.compressed_discard.push(node_m);
                                }
                            }
                        } else {
                            // Keep W_K unchanged (same as Base SSCC).
                            for &m in &scc_members {
                                let mi = m as usize;
                                if (csr.flags[mi] & CSR_FLAG_DRAINED) != 0
                                    && (csr.flags[mi] & CSR_FLAG_IN_OLD) == 0
                                {
                                    result.promote_to_old.push(csr.nodes[mi]);
                                }
                            }
                        }
                    } else if !compress_scc {
                        // Base SSCC (Guardrail C): NEVER drop live-cycle witnesses.
                        for &m in &scc_members {
                            let mi = m as usize;
                            if (csr.flags[mi] & CSR_FLAG_DRAINED) != 0
                                && (csr.flags[mi] & CSR_FLAG_IN_OLD) == 0
                            {
                                result.promote_to_old.push(csr.nodes[mi]);
                            }
                        }
                    } else {
                        // Opt-in `--sscc-compress-scc`: keep strictly 1 representative in `S_OLD`.
                        existing_old.clear();
                        drained_in_scc.clear();
                        for &m in &scc_members {
                            let mi = m as usize;
                            let node_m = csr.nodes[mi];
                            if (csr.flags[mi] & CSR_FLAG_IN_OLD) != 0 {
                                existing_old.push(node_m);
                            } else if (csr.flags[mi] & CSR_FLAG_DRAINED) != 0 {
                                drained_in_scc.push(node_m);
                            }
                        }
                        if !existing_old.is_empty() {
                            for &extra in &existing_old[1..] {
                                result.remove_from_old.push(extra);
                            }
                            result
                                .compressed_discard
                                .extend(drained_in_scc.iter().copied());
                            for &m in &scc_members {
                                result.mark_compressed.push(csr.nodes[m as usize]);
                            }
                        } else if let Some(&rep) = drained_in_scc.first() {
                            result.promote_to_old.push(rep);
                            result
                                .compressed_discard
                                .extend(drained_in_scc[1..].iter().copied());
                            for &m in &scc_members {
                                result.mark_compressed.push(csr.nodes[m as usize]);
                            }
                        } else if let Some(&rep) = scc_members.first() {
                            result.promote_to_old.push(csr.nodes[rep as usize]);
                            for &m in &scc_members {
                                result.mark_compressed.push(csr.nodes[m as usize]);
                            }
                        }
                    }
                }
            }
        }
    }

    #[cfg(any(feature = "runtime-counters", test))]
    if let Some(st) = stats.as_deref_mut() {
        st.nodes_visited = st.nodes_visited.saturating_add(dfs_nodes);
        st.edges_visited = st.edges_visited.saturating_add(dfs_edges);
        st.fvs_sccs_replaced = st.fvs_sccs_replaced.saturating_add(fvs_sccs_replaced);
        st.fvs_witnesses_saved = st.fvs_witnesses_saved.saturating_add(fvs_witnesses_saved);
        record_vec_cap(&index, st);
        record_vec_cap(&lowlink, st);
        record_vec_cap(&on_stack, st);
        record_vec_cap(&in_active_stack, st);
        record_vec_cap(&is_fvs_target, st);
        record_vec_cap(&tarjan_stack, st);
        record_vec_cap(&call_stack, st);
        record_vec_cap(&scc_members, st);
        record_vec_cap(&existing_old, st);
        record_vec_cap(&drained_in_scc, st);
        record_vec_cap(&result.acyclic_discard, st);
        record_vec_cap(&result.compressed_discard, st);
        record_vec_cap(&result.promote_to_old, st);
        record_vec_cap(&result.remove_from_old, st);
        record_vec_cap(&result.mark_compressed, st);
        record_vec_cap(&result.clear_compressed, st);
    }

    result
}

// ---------------------------------------------------------------------------
// Independent Non-Mutating Major-GC Full-Rescan Verifier (`TALQOR_SSCC_VERIFY_FULL_RESCAN`)
// ---------------------------------------------------------------------------

/// Result of an independent, non-mutating full rescan seeded from `S_new ∪ S_old`
/// at the end of a Major GC (Phase 5A Dirty-Seed Major GC Refinement assertion).
#[derive(Debug, Default, PartialEq, Eq)]
pub struct FullRescanVerifyResult {
    pub nodes_visited: usize,
    pub live_count: usize,
    /// Surviving white (unreachable cyclic) nodes discovered by the independent full rescan.
    /// Must be empty (`reclaimed_extra == 0`) after every completed Major GC.
    pub white_nodes: Vec<(i64, usize)>,
    /// Any witness present in `S_new ∪ S_old` whose `rc <= 0` (must be empty).
    pub dangling_witnesses: Vec<(i64, usize)>,
    /// Any visited node whose `trial_rc < 0` (ARC accounting underflow; must be empty).
    pub underflow_nodes: Vec<((i64, usize), i64)>,
}

/// Independent non-mutating Phase 1 (Mark Gray / trial-RC) + Phase 2 (Scan & Rescue Black)
/// verification pass seeded from ALL surviving witnesses `S_new ∪ S_old`.
///
/// Deliberately avoids `GcSubgraphCsr` and `DIRTY_CASCADE_SEEDS`, using a fresh hash map and
/// `VecDeque` BFS so it cross-checks the dirty-seed CSR Major GC without mutating any witness
/// set, object header bit, or heap slot.
pub fn verify_full_rescan_independent<FRc, FCyc, FEdge>(
    all_witnesses: &[(i64, usize)],
    mut rc_of: FRc,
    mut is_cycle_capable: FCyc,
    mut for_each_edge: FEdge,
) -> FullRescanVerifyResult
where
    FRc: FnMut((i64, usize)) -> i64,
    FCyc: FnMut((i64, usize)) -> bool,
    FEdge: FnMut((i64, usize), &mut dyn FnMut((i64, usize))),
{
    let mut out = FullRescanVerifyResult::default();
    if all_witnesses.is_empty() {
        return out;
    }

    let mut visited: SsccKeyMap<i64> = SsccKeyMap::with_capacity_and_hasher(
        all_witnesses.len().saturating_mul(2),
        BuildHasherDefault::default(),
    );
    let mut bfs_queue: VecDeque<(i64, usize)> =
        VecDeque::with_capacity(all_witnesses.len().saturating_mul(2));

    for &w in all_witnesses {
        if visited.contains_key(&w) {
            continue;
        }
        let rc = rc_of(w);
        if rc <= 0 {
            out.dangling_witnesses.push(w);
            continue;
        }
        if is_cycle_capable(w) {
            visited.insert(w, rc);
            bfs_queue.push_back(w);
        }
    }

    while let Some(u) = bfs_queue.pop_front() {
        for_each_edge(u, &mut |target| {
            let entry = visited.entry(target).or_insert_with(|| {
                bfs_queue.push_back(target);
                rc_of(target)
            });
            *entry -= 1;
        });
    }

    out.nodes_visited = visited.len();
    if visited.is_empty() {
        return out;
    }

    let mut live_set: SsccKeySet = SsccKeySet::default();
    let mut rescue_queue: VecDeque<(i64, usize)> = VecDeque::new();
    for (&node, &trial_rc) in &visited {
        if trial_rc < 0 {
            out.underflow_nodes.push((node, trial_rc));
        } else if trial_rc > 0 && live_set.insert(node) {
            rescue_queue.push_back(node);
        }
    }

    while let Some(u) = rescue_queue.pop_front() {
        for_each_edge(u, &mut |target| {
            if visited.contains_key(&target) && live_set.insert(target) {
                rescue_queue.push_back(target);
            }
        });
    }

    out.live_count = live_set.len();
    for &node in visited.keys() {
        if !live_set.contains(&node) {
            out.white_nodes.push(node);
        }
    }
    out.white_nodes.sort_unstable();
    out.dangling_witnesses.sort_unstable();
    out.underflow_nodes.sort_unstable_by_key(|&(k, _)| k);
    out
}

// ---------------------------------------------------------------------------
// Diagnostic missing-`weak` witness registry (`--sscc-diag-cycles`)
// ---------------------------------------------------------------------------

/// Read-only module-emitted descriptor for an unproved strong heap store site.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct TalqorWitnessSiteDesc {
    pub owner_type_ptr: *const u8,
    pub owner_type_len: usize,
    pub field_or_op_ptr: *const u8,
    pub field_or_op_len: usize,
    pub file_ptr: *const u8,
    pub file_len: usize,
    pub line: u32,
    pub col: u32,
    /// `1` iff the store targets a `class` field of type `C` or `C?` (eligible for `weak field: C?`).
    pub suggest_weak: u8,
    pub _pad: [u8; 7],
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WitnessSiteInfo {
    pub owner_type: String,
    pub field_or_op: String,
    pub file: String,
    pub line: u32,
    pub col: u32,
    pub suggest_weak: bool,
}

#[inline]
unsafe fn slice_to_string(ptr: *const u8, len: usize) -> String {
    if ptr.is_null() || len == 0 {
        return String::new();
    }
    let bytes = unsafe { std::slice::from_raw_parts(ptr, len) };
    String::from_utf8_lossy(bytes).into_owned()
}

#[derive(Default)]
pub struct WitnessDiagRegistry {
    sites: Vec<WitnessSiteInfo>,
    witness_to_site: SsccKeyMap<u32>,
}

impl WitnessDiagRegistry {
    #[inline]
    pub fn new() -> Self {
        Self::default()
    }

    /// Copy module-emitted `TalqorWitnessSiteDesc` entries into owned storage (safe across JIT teardown).
    /// Always clears prior module sites and witness mappings (including when `count == 0`).
    pub unsafe fn register_c_sites(&mut self, ptr: *const TalqorWitnessSiteDesc, count: usize) {
        self.sites.clear();
        self.witness_to_site.clear();
        if ptr.is_null() || count == 0 {
            return;
        }
        let descs = unsafe { std::slice::from_raw_parts(ptr, count) };
        self.sites.reserve(count);
        for d in descs {
            self.sites.push(WitnessSiteInfo {
                owner_type: unsafe { slice_to_string(d.owner_type_ptr, d.owner_type_len) },
                field_or_op: unsafe { slice_to_string(d.field_or_op_ptr, d.field_or_op_len) },
                file: unsafe { slice_to_string(d.file_ptr, d.file_len) },
                line: d.line,
                col: d.col,
                suggest_weak: d.suggest_weak != 0,
            });
        }
    }

    pub fn register_site_info(&mut self, info: WitnessSiteInfo) -> u32 {
        let id = self.sites.len() as u32;
        self.sites.push(info);
        id
    }

    #[inline]
    pub fn record_witness_site(&mut self, key: (i64, usize), site_id: u32) {
        self.witness_to_site.insert(key, site_id);
    }

    #[inline]
    pub fn remove_witness(&mut self, key: (i64, usize)) {
        self.witness_to_site.remove(&key);
    }

    /// Collect and format deterministic non-blocking `(Class.field, span)` diagnostics for
    /// white cyclic objects reclaimed during `Collect White`. Never rewrites source/IR.
    pub fn drain_white_cycle_diagnostics(&mut self, white_nodes: &[(i64, usize)]) -> Vec<String> {
        if white_nodes.is_empty() || self.witness_to_site.is_empty() {
            return Vec::new();
        }
        let mut by_site: BTreeMap<u32, usize> = BTreeMap::new();
        for &node in white_nodes {
            if let Some(site_id) = self.witness_to_site.remove(&node) {
                *by_site.entry(site_id).or_insert(0) += 1;
            }
        }
        let total_white = white_nodes.len();
        let mut lines = Vec::with_capacity(by_site.len());
        for (site_id, witness_count) in by_site {
            if let Some(site) = self.sites.get(site_id as usize) {
                if site.suggest_weak {
                    lines.push(format!(
                        "[sscc-diag] reclaimed {} cyclic object(s) in batch (witnesses={}); closing store at {}.{} ({}:{}:{}) — consider `weak {}: <Class>?`",
                        total_white,
                        witness_count,
                        site.owner_type,
                        site.field_or_op,
                        site.file,
                        site.line,
                        site.col,
                        site.field_or_op,
                    ));
                } else {
                    lines.push(format!(
                        "[sscc-diag] reclaimed {} cyclic object(s) in batch (witnesses={}); closing store at {}.{} ({}:{}:{})",
                        total_white,
                        witness_count,
                        site.owner_type,
                        site.field_or_op,
                        site.file,
                        site.line,
                        site.col,
                    ));
                }
            } else {
                lines.push(format!(
                    "[sscc-diag] reclaimed {} cyclic object(s) in batch (witnesses={}); closing store site_id={}",
                    total_white, witness_count, site_id,
                ));
            }
        }
        lines
    }

    #[inline]
    pub fn clear(&mut self) {
        self.witness_to_site.clear();
    }
}

// ---------------------------------------------------------------------------
// Phase Fix-5A: Pause Distribution Summary Stats (Experiment 3)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct PauseDistributionStats {
    pub count: u64,
    pub total_ns: u64,
    pub min_ns: u64,
    pub median_ns: u64,
    pub p95_ns: u64,
    pub p99_ns: u64,
    pub max_ns: u64,
}

pub fn compute_pause_distribution_stats(samples: &[u64]) -> PauseDistributionStats {
    if samples.is_empty() {
        return PauseDistributionStats::default();
    }
    let mut sorted = samples.to_vec();
    sorted.sort_unstable();
    let n = sorted.len();
    let total_ns: u64 = sorted
        .iter()
        .copied()
        .fold(0u64, |acc, v| acc.saturating_add(v));
    let pick = |pct: usize| -> u64 {
        let idx = ((pct.saturating_mul(n)).saturating_add(99) / 100)
            .saturating_sub(1)
            .min(n - 1);
        sorted[idx]
    };
    PauseDistributionStats {
        count: n as u64,
        total_ns,
        min_ns: sorted[0],
        median_ns: pick(50),
        p95_ns: pick(95),
        p99_ns: pick(99),
        max_ns: sorted[n - 1],
    }
}

// ---------------------------------------------------------------------------
// Phase Fix-5A: Frozen Snapshot Decomposition & Multi-Round Offline Simulator (Experiment 1 & 4)
// ---------------------------------------------------------------------------

/// Frozen snapshot of the live cycle-capable subgraph `G[C]` plus optional acyclic
/// external bridge nodes reachable from `C` (so multi-round cascade releases through
/// acyclic non-`C` wrappers match live execution node-for-node without mutating the heap).
#[derive(Debug, Clone)]
pub struct FrozenCycleGraph {
    /// Dense vertices `0..n` representing `C` (all live cycle-capable heap entities).
    pub nodes: Vec<(i64, usize)>,
    pub node_to_id: SsccKeyMap<u32>,
    /// Current strong refcount `rc(u)` for each `u ∈ C`.
    pub rc: Vec<i64>,
    /// CSR adjacency over `G[C]`: outgoing edges of `u` live in `edges[offsets[u]..offsets[u + 1]]`.
    pub offsets: Vec<u32>,
    pub edges: Vec<u32>,
    /// External non-`C` ARC nodes reachable from `C` (an acyclic DAG of bridges).
    pub ext_nodes: Vec<(i64, usize)>,
    pub ext_rc: Vec<i64>,
    /// Outgoing edges from `u ∈ C` into `ext_nodes`: `ext_edges_from_c[ext_offsets_from_c[u]..]`
    pub ext_offsets_from_c: Vec<u32>,
    pub ext_edges_from_c: Vec<u32>,
    /// Outgoing edges from `e ∈ ext_nodes` into either `C` (`is_c = true`) or `ext_nodes` (`is_c = false`).
    pub ext_out_offsets: Vec<u32>,
    pub ext_out_targets: Vec<(bool, u32)>,
}

impl FrozenCycleGraph {
    #[inline]
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }
}

#[derive(Debug, Clone, Default)]
pub struct CycleCoreAnalysis {
    /// `z_mask[u] == 1` iff `u` lies on at least one directed cycle in `G[C]`.
    pub z_mask: Vec<u8>,
    /// `q_mask[u] == 1` iff `u ∈ Q = Reach_{G[C]}(Z)`.
    pub q_mask: Vec<u8>,
    /// `u_unreach_mask[u] == 1` iff `u ∈ U_unreach` in Round 0 of `G[C]`.
    pub u_unreach_mask: Vec<u8>,
    /// `m_min_mask[u] == 1` iff `u ∈ M_min` (forward closure in `G[C]` of unreachable source SCCs).
    pub m_min_mask: Vec<u8>,
    pub z_count: usize,
    pub q_count: usize,
    pub u_unreach_count: usize,
    pub m_min_count: usize,
    /// Offline 3-color DFS-FVS vertex IDs computed directly on `G[C]`.
    pub dfs_fvs_offline_ids: Vec<u32>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OfflinePolicyKind {
    Base,
    DfsFvs,
    AllocRegWc,
}

#[derive(Debug, Clone, Default)]
pub struct OfflinePolicySimResult {
    pub w_total: usize,
    pub w_in_q: usize,
    pub w_out_q: usize,
    pub is_valid_dfvs: bool,
    pub m_total: usize,
    pub m_in_q: usize,
    pub m_out_q: usize,
    pub edges_total: u64,
    pub edges_in_q: u64,
    pub edges_out_q: u64,
    pub phase1_bfs_trial_ns: u64,
    pub phase2_rescue_ns: u64,
    pub phase3_reclaim_cascade_ns: u64,
    pub phase4_survivor_ns: u64,
    pub total_rounds: u32,
    pub productive_rounds: u32,
    pub reclaimed_ids: Vec<u32>,
    pub surviving_witness_keys: Vec<(i64, usize)>,
}

/// Compute exact `Z` (cyclic core), `Q = Reach_{G[C]}(Z)`, `U_unreach`, `M_min`
/// (forward closure in `G[C]` of unreachable source SCCs), and offline 3-color DFS-FVS on `G[C]`.
pub fn analyze_frozen_cycle_graph(g: &FrozenCycleGraph) -> CycleCoreAnalysis {
    let n = g.len();
    let mut out = CycleCoreAnalysis {
        z_mask: vec![0u8; n],
        q_mask: vec![0u8; n],
        u_unreach_mask: vec![0u8; n],
        m_min_mask: vec![0u8; n],
        z_count: 0,
        q_count: 0,
        u_unreach_count: 0,
        m_min_count: 0,
        dfs_fvs_offline_ids: Vec::new(),
    };
    if n == 0 {
        return out;
    }

    // 1. Iterative Tarjan SCC + active-stack 3-color DFS-FVS over `G[C]`.
    const UNVISITED: u32 = u32::MAX;
    let mut index = vec![UNVISITED; n];
    let mut lowlink = vec![0u32; n];
    let mut on_stack = vec![0u8; n];
    let mut in_active = vec![0u8; n];
    let mut is_fvs_target = vec![0u8; n];
    let mut has_self_loop = vec![0u8; n];
    let mut tarjan_stack: Vec<u32> = Vec::with_capacity(n.min(1024));
    let mut call_stack: Vec<(u32, u32)> = Vec::with_capacity(n.min(1024));
    let mut next_index: u32 = 0;

    let mut scc_of = vec![0u32; n];
    let mut sccs: Vec<Vec<u32>> = Vec::new();
    let mut scc_is_cyclic: Vec<bool> = Vec::new();

    for u in 0..n {
        let s = g.offsets[u] as usize;
        let e = g.offsets[u + 1] as usize;
        for &v in &g.edges[s..e] {
            if v as usize == u {
                has_self_loop[u] = 1;
                break;
            }
        }
    }

    for start in 0..n {
        if index[start] != UNVISITED {
            continue;
        }
        index[start] = next_index;
        lowlink[start] = next_index;
        next_index += 1;
        tarjan_stack.push(start as u32);
        on_stack[start] = 1;
        in_active[start] = 1;
        call_stack.push((start as u32, g.offsets[start]));

        while let Some(&(u32_u, e_idx)) = call_stack.last() {
            let u = u32_u as usize;
            let e_end = g.offsets[u + 1];
            if e_idx < e_end {
                let v = g.edges[e_idx as usize] as usize;
                call_stack.last_mut().expect("non-empty").1 = e_idx + 1;
                if index[v] == UNVISITED {
                    index[v] = next_index;
                    lowlink[v] = next_index;
                    next_index += 1;
                    tarjan_stack.push(v as u32);
                    on_stack[v] = 1;
                    in_active[v] = 1;
                    call_stack.push((v as u32, g.offsets[v]));
                } else {
                    if in_active[v] != 0 {
                        is_fvs_target[v] = 1;
                    }
                    if on_stack[v] != 0 && index[v] < lowlink[u] {
                        lowlink[u] = index[v];
                    }
                }
            } else {
                call_stack.pop();
                in_active[u] = 0;
                if let Some(&(p32, _)) = call_stack.last() {
                    let p = p32 as usize;
                    if lowlink[u] < lowlink[p] {
                        lowlink[p] = lowlink[u];
                    }
                }
                if lowlink[u] == index[u] {
                    let scc_id = sccs.len() as u32;
                    let mut members = Vec::new();
                    loop {
                        let w = tarjan_stack.pop().expect("non-empty");
                        on_stack[w as usize] = 0;
                        scc_of[w as usize] = scc_id;
                        members.push(w);
                        if w as usize == u {
                            break;
                        }
                    }
                    let cyclic = members.len() > 1 || has_self_loop[u] != 0;
                    if cyclic {
                        for &m in &members {
                            let mi = m as usize;
                            out.z_mask[mi] = 1;
                            out.z_count += 1;
                            if is_fvs_target[mi] != 0 {
                                out.dfs_fvs_offline_ids.push(m);
                            }
                        }
                    }
                    sccs.push(members);
                    scc_is_cyclic.push(cyclic);
                }
            }
        }
    }
    out.dfs_fvs_offline_ids.sort_unstable();

    // 2. `Q = Reach_{G[C]}(Z)`.
    let mut queue: Vec<u32> = Vec::with_capacity(out.z_count);
    for u in 0..n {
        if out.z_mask[u] != 0 {
            out.q_mask[u] = 1;
            queue.push(u as u32);
        }
    }
    let mut head = 0usize;
    while head < queue.len() {
        let u = queue[head] as usize;
        head += 1;
        let s = g.offsets[u] as usize;
        let e = g.offsets[u + 1] as usize;
        for &v in &g.edges[s..e] {
            let vi = v as usize;
            if out.q_mask[vi] == 0 {
                out.q_mask[vi] = 1;
                queue.push(v);
            }
        }
    }
    out.q_count = queue.len();

    // 3. Round-0 `U_unreach` over `G[C]`: trial_rc[u] = rc[u] - indeg_{G[C]}(u), rescue from > 0.
    let mut trial_rc = g.rc.clone();
    for u in 0..n {
        let s = g.offsets[u] as usize;
        let e = g.offsets[u + 1] as usize;
        for &v in &g.edges[s..e] {
            trial_rc[v as usize] -= 1;
        }
    }
    let mut rescued = vec![0u8; n];
    let mut rq: Vec<u32> = Vec::new();
    for u in 0..n {
        if trial_rc[u] > 0 {
            rescued[u] = 1;
            rq.push(u as u32);
        }
    }
    let mut rhead = 0usize;
    while rhead < rq.len() {
        let u = rq[rhead] as usize;
        rhead += 1;
        let s = g.offsets[u] as usize;
        let e = g.offsets[u + 1] as usize;
        for &v in &g.edges[s..e] {
            let vi = v as usize;
            if rescued[vi] == 0 {
                rescued[vi] = 1;
                rq.push(v);
            }
        }
    }
    for u in 0..n {
        if rescued[u] == 0 {
            out.u_unreach_mask[u] = 1;
            out.u_unreach_count += 1;
        }
    }

    // 4. `M_min`: forward closure in `G[C]` of unreachable source SCCs.
    let num_sccs = sccs.len();
    let mut scc_has_in_edge = vec![false; num_sccs];
    for u in 0..n {
        let su = scc_of[u] as usize;
        let s = g.offsets[u] as usize;
        let e = g.offsets[u + 1] as usize;
        for &v in &g.edges[s..e] {
            let sv = scc_of[v as usize] as usize;
            if sv != su {
                scc_has_in_edge[sv] = true;
            }
        }
    }
    let mut mq: Vec<u32> = Vec::new();
    for (sid, members) in sccs.iter().enumerate() {
        let all_unreach = members.iter().all(|&m| out.u_unreach_mask[m as usize] != 0);
        if all_unreach && !scc_has_in_edge[sid] {
            for &m in members {
                if out.m_min_mask[m as usize] == 0 {
                    out.m_min_mask[m as usize] = 1;
                    mq.push(m);
                }
            }
        }
    }
    let mut mhead = 0usize;
    while mhead < mq.len() {
        let u = mq[mhead] as usize;
        mhead += 1;
        let s = g.offsets[u] as usize;
        let e = g.offsets[u + 1] as usize;
        for &v in &g.edges[s..e] {
            let vi = v as usize;
            if out.m_min_mask[vi] == 0 {
                out.m_min_mask[vi] = 1;
                mq.push(v);
            }
        }
    }
    out.m_min_count = mq.len();

    out
}

/// Returns `true` iff `G[C \ seeds]` is a DAG (i.e. `seeds` hits every directed cycle in `G[C]`).
pub fn is_valid_dfvs_on_frozen(g: &FrozenCycleGraph, seeds: &[u32]) -> bool {
    let n = g.len();
    if n == 0 {
        return true;
    }
    let mut blocked = vec![0u8; n];
    for &s in seeds {
        if (s as usize) < n {
            blocked[s as usize] = 1;
        }
    }
    let mut indeg = vec![0u32; n];
    let mut active_count = 0usize;
    for u in 0..n {
        if blocked[u] != 0 {
            continue;
        }
        active_count += 1;
        let s = g.offsets[u] as usize;
        let e = g.offsets[u + 1] as usize;
        for &v in &g.edges[s..e] {
            let vi = v as usize;
            if blocked[vi] == 0 {
                if vi == u {
                    return false;
                }
                indeg[vi] += 1;
            }
        }
    }
    let mut q: Vec<u32> = Vec::new();
    for u in 0..n {
        if blocked[u] == 0 && indeg[u] == 0 {
            q.push(u as u32);
        }
    }
    let mut head = 0usize;
    while head < q.len() {
        let u = q[head] as usize;
        head += 1;
        let s = g.offsets[u] as usize;
        let e = g.offsets[u + 1] as usize;
        for &v in &g.edges[s..e] {
            let vi = v as usize;
            if blocked[vi] == 0 {
                indeg[vi] -= 1;
                if indeg[vi] == 0 {
                    q.push(v);
                }
            }
        }
    }
    head == active_count
}

/// Return every non-trivial SCC of `G[C \ shadow_witnesses]` (directed cycles completely
/// missed by `shadow_witnesses`, i.e., `Cycle ∩ shadow_witnesses == ∅`).
pub fn find_unwitnessed_cycles_on_frozen(
    g: &FrozenCycleGraph,
    shadow_witnesses: &SsccKeySet,
) -> Vec<Vec<(i64, usize)>> {
    let n = g.len();
    if n == 0 {
        return Vec::new();
    }
    let mut blocked = vec![0u8; n];
    for (u, &key) in g.nodes.iter().enumerate() {
        if shadow_witnesses.contains(&key) {
            blocked[u] = 1;
        }
    }
    const UNVISITED: u32 = u32::MAX;
    let mut index = vec![UNVISITED; n];
    let mut lowlink = vec![0u32; n];
    let mut on_stack = vec![0u8; n];
    let mut tarjan_stack: Vec<u32> = Vec::new();
    let mut call_stack: Vec<(u32, u32)> = Vec::new();
    let mut next_index: u32 = 0;
    let mut missed_sccs: Vec<Vec<(i64, usize)>> = Vec::new();

    for start in 0..n {
        if blocked[start] != 0 || index[start] != UNVISITED {
            continue;
        }
        index[start] = next_index;
        lowlink[start] = next_index;
        next_index += 1;
        tarjan_stack.push(start as u32);
        on_stack[start] = 1;
        call_stack.push((start as u32, g.offsets[start]));

        while let Some(&(u32_u, e_idx)) = call_stack.last() {
            let u = u32_u as usize;
            let e_end = g.offsets[u + 1];
            if e_idx < e_end {
                let v = g.edges[e_idx as usize] as usize;
                call_stack.last_mut().expect("non-empty").1 = e_idx + 1;
                if blocked[v] != 0 {
                    continue;
                }
                if index[v] == UNVISITED {
                    index[v] = next_index;
                    lowlink[v] = next_index;
                    next_index += 1;
                    tarjan_stack.push(v as u32);
                    on_stack[v] = 1;
                    call_stack.push((v as u32, g.offsets[v]));
                } else if on_stack[v] != 0 && index[v] < lowlink[u] {
                    lowlink[u] = index[v];
                }
            } else {
                call_stack.pop();
                if let Some(&(p32, _)) = call_stack.last() {
                    let p = p32 as usize;
                    if lowlink[u] < lowlink[p] {
                        lowlink[p] = lowlink[u];
                    }
                }
                if lowlink[u] == index[u] {
                    let mut members: Vec<u32> = Vec::new();
                    loop {
                        let w = tarjan_stack.pop().expect("non-empty");
                        on_stack[w as usize] = 0;
                        members.push(w);
                        if w as usize == u {
                            break;
                        }
                    }
                    let self_loop = {
                        let s = g.offsets[u] as usize;
                        let e = g.offsets[u + 1] as usize;
                        g.edges[s..e].iter().any(|&v| v as usize == u)
                    };
                    if members.len() > 1 || self_loop {
                        let mut keys: Vec<(i64, usize)> =
                            members.into_iter().map(|m| g.nodes[m as usize]).collect();
                        keys.sort_unstable();
                        missed_sccs.push(keys);
                    }
                }
            }
        }
    }
    missed_sccs.sort_unstable();
    missed_sccs
}

/// Run a completely non-destructive offline multi-round Algorithm-1 Major GC simulation
/// (with narrow cascade dirty seeds `P_r^{casc+}`) on a frozen snapshot `g` for one policy.
pub fn simulate_offline_major_gc(
    g: &FrozenCycleGraph,
    core: &CycleCoreAnalysis,
    initial_seeds: &[u32],
    policy: OfflinePolicyKind,
) -> OfflinePolicySimResult {
    use std::time::Instant;

    let n = g.len();
    let mut res = OfflinePolicySimResult::default();

    // Deduplicate and filter valid seed IDs in `0..n`.
    let mut seed_seen = vec![0u8; n];
    let mut dedup_seeds: Vec<u32> = Vec::with_capacity(initial_seeds.len());
    for &id in initial_seeds {
        let i = id as usize;
        if i < n && seed_seen[i] == 0 {
            seed_seen[i] = 1;
            dedup_seeds.push(id);
            if core.q_mask[i] != 0 {
                res.w_in_q += 1;
            } else {
                res.w_out_q += 1;
            }
        }
    }
    res.w_total = dedup_seeds.len();
    res.is_valid_dfvs = is_valid_dfvs_on_frozen(g, &dedup_seeds);

    if n == 0 || dedup_seeds.is_empty() {
        return res;
    }

    let mut sim_alive = vec![1u8; n];
    let mut sim_rc = g.rc.clone();
    let mut sim_ext_rc = g.ext_rc.clone();
    let mut sim_in_old = vec![0u8; n];

    let mut current_drained = dedup_seeds;
    let mut current_extra: Vec<u32> = Vec::new();
    let mut reclaimed: Vec<u32> = Vec::new();
    let mut round_idx: u32 = 0;

    // Reusable per-round dense mapping `global_id -> local_id` (`u32::MAX` if absent).
    let mut global_to_local = vec![u32::MAX; n];

    loop {
        if current_drained.is_empty() && current_extra.is_empty() {
            break;
        }

        // Phase 1: BFS + trial RC on live `G[C]` building local CSR.
        let t1 = Instant::now();
        let mut local_nodes: Vec<u32> = Vec::new();
        let mut local_trial_rc: Vec<i64> = Vec::new();
        let mut local_flags: Vec<u8> = Vec::new();
        let mut local_offsets: Vec<u32> = Vec::new();
        let mut local_edges: Vec<u32> = Vec::new();

        for &u in &current_drained {
            let ui = u as usize;
            if sim_alive[ui] == 0 || sim_rc[ui] <= 0 {
                continue;
            }
            if global_to_local[ui] != u32::MAX {
                local_flags[global_to_local[ui] as usize] |= CSR_FLAG_DRAINED;
                continue;
            }
            let lid = local_nodes.len() as u32;
            global_to_local[ui] = lid;
            local_nodes.push(u);
            local_trial_rc.push(sim_rc[ui]);
            let f = CSR_FLAG_DRAINED | if round_idx > 0 && sim_in_old[ui] != 0 { CSR_FLAG_IN_OLD } else { 0 };
            local_flags.push(f);
        }
        for &u in &current_extra {
            let ui = u as usize;
            if sim_alive[ui] == 0 || sim_rc[ui] <= 0 || global_to_local[ui] != u32::MAX {
                continue;
            }
            let lid = local_nodes.len() as u32;
            global_to_local[ui] = lid;
            local_nodes.push(u);
            local_trial_rc.push(sim_rc[ui]);
            let f = if round_idx > 0 && sim_in_old[ui] != 0 { CSR_FLAG_IN_OLD } else { 0 };
            local_flags.push(f);
        }

        let mut cursor = 0usize;
        while cursor < local_nodes.len() {
            local_offsets.push(local_edges.len() as u32);
            let gu = local_nodes[cursor] as usize;
            let es = g.offsets[gu] as usize;
            let ee = g.offsets[gu + 1] as usize;
            for &gv in &g.edges[es..ee] {
                let gvi = gv as usize;
                if sim_alive[gvi] == 0 {
                    continue;
                }
                let lv = if global_to_local[gvi] != u32::MAX {
                    global_to_local[gvi]
                } else {
                    let lid = local_nodes.len() as u32;
                    global_to_local[gvi] = lid;
                    local_nodes.push(gv);
                    local_trial_rc.push(sim_rc[gvi]);
                    let f = if round_idx > 0 && sim_in_old[gvi] != 0 {
                        CSR_FLAG_IN_OLD
                    } else {
                        0
                    };
                    local_flags.push(f);
                    lid
                };
                local_trial_rc[lv as usize] -= 1;
                if lv as usize == cursor {
                    local_flags[cursor] |= CSR_FLAG_SELF_LOOP;
                }
                local_edges.push(lv);
            }
            cursor += 1;
        }
        local_offsets.push(local_edges.len() as u32);
        let p1_ns = t1.elapsed().as_nanos().min(u64::MAX as u128) as u64;
        res.phase1_bfs_trial_ns = res.phase1_bfs_trial_ns.saturating_add(p1_ns);

        if local_nodes.is_empty() {
            break;
        }
        res.total_rounds = res.total_rounds.saturating_add(1);

        // Round-0 exact scan decomposition metrics (`M(W)` & `E(M(W))` split by `Q`).
        if round_idx == 0 {
            res.m_total = local_nodes.len();
            for (li, &gu) in local_nodes.iter().enumerate() {
                let deg = (local_offsets[li + 1] - local_offsets[li]) as u64;
                res.edges_total = res.edges_total.saturating_add(deg);
                if core.q_mask[gu as usize] != 0 {
                    res.m_in_q += 1;
                    res.edges_in_q = res.edges_in_q.saturating_add(deg);
                } else {
                    res.m_out_q += 1;
                    res.edges_out_q = res.edges_out_q.saturating_add(deg);
                }
            }
        }

        // Phase 2: Rescue Black.
        let t2 = Instant::now();
        let ln = local_nodes.len();
        let mut rq: Vec<u32> = Vec::new();
        let mut live_count = 0usize;
        for li in 0..ln {
            if local_trial_rc[li] > 0 {
                local_flags[li] |= CSR_FLAG_LIVE;
                rq.push(li as u32);
                live_count += 1;
            }
        }
        let mut rhead = 0usize;
        while rhead < rq.len() {
            let lu = rq[rhead] as usize;
            rhead += 1;
            let es = local_offsets[lu] as usize;
            let ee = local_offsets[lu + 1] as usize;
            for &lv in &local_edges[es..ee] {
                let lvi = lv as usize;
                if (local_flags[lvi] & CSR_FLAG_LIVE) == 0 {
                    local_flags[lvi] |= CSR_FLAG_LIVE;
                    rq.push(lv);
                    live_count += 1;
                }
            }
        }
        res.phase2_rescue_ns = res
            .phase2_rescue_ns
            .saturating_add(t2.elapsed().as_nanos().min(u64::MAX as u128) as u64);

        // Phase 4 (2b): Survivor witness update according to policy.
        let t4 = Instant::now();
        if live_count > 0 {
            match policy {
                OfflinePolicyKind::AllocRegWc => {
                    for li in 0..ln {
                        if (local_flags[li] & CSR_FLAG_LIVE) != 0
                            && (local_flags[li] & CSR_FLAG_DRAINED) != 0
                        {
                            sim_in_old[local_nodes[li] as usize] = 1;
                        }
                    }
                }
                OfflinePolicyKind::Base | OfflinePolicyKind::DfsFvs => {
                    // Build lightweight `GcSubgraphCsr` reusing local arrays for `classify_live_sccs_csr`.
                    let mut csr = GcSubgraphCsr {
                        nodes: local_nodes.iter().map(|&gu| (0i64, gu as usize)).collect(),
                        trial_rc: local_trial_rc,
                        node_to_id: SsccKeyMap::default(),
                        offsets: local_offsets,
                        edges: local_edges,
                        flags: local_flags.clone(),
                    };
                    let cls = classify_live_sccs_csr(
                        &csr,
                        false,
                        matches!(policy, OfflinePolicyKind::DfsFvs),
                        true,
                        None,
                    );
                    let _ = &mut csr;
                    for &(_, gu) in &cls.promote_to_old {
                        sim_in_old[gu] = 1;
                    }
                    for &(_, gu) in &cls.remove_from_old {
                        sim_in_old[gu] = 0;
                    }
                }
            }
        }
        res.phase4_survivor_ns = res
            .phase4_survivor_ns
            .saturating_add(t4.elapsed().as_nanos().min(u64::MAX as u128) as u64);

        // Phase 3: Reclaim white + Step 3d narrow cascade (`P_r^{casc+}`).
        let t3 = Instant::now();
        let mut white_global: Vec<u32> = Vec::new();
        for li in 0..ln {
            if (local_flags[li] & CSR_FLAG_LIVE) == 0 {
                white_global.push(local_nodes[li]);
            }
        }
        // Reset global_to_local before next round.
        for &gu in &local_nodes {
            global_to_local[gu as usize] = u32::MAX;
        }

        if white_global.is_empty() {
            res.phase3_reclaim_cascade_ns = res
                .phase3_reclaim_cascade_ns
                .saturating_add(t3.elapsed().as_nanos().min(u64::MAX as u128) as u64);
            break;
        }
        res.productive_rounds = res.productive_rounds.saturating_add(1);

        // Mark white nodes dead first so intra-white edges are ignored during Step 3b/3d.
        let mut is_white = vec![0u8; n];
        for &wu in &white_global {
            let wui = wu as usize;
            is_white[wui] = 1;
            sim_alive[wui] = 0;
            sim_in_old[wui] = 0;
            reclaimed.push(wu);
        }

        // Collect external ARC releases from white nodes (into surviving C and into ext_nodes).
        let mut ext_releases: Vec<(bool, u32)> = Vec::new();
        for &wu in &white_global {
            let wui = wu as usize;
            let cs = g.offsets[wui] as usize;
            let ce = g.offsets[wui + 1] as usize;
            for &v in &g.edges[cs..ce] {
                if is_white[v as usize] == 0 && sim_alive[v as usize] != 0 {
                    ext_releases.push((true, v));
                }
            }
            let xs = g.ext_offsets_from_c[wui] as usize;
            let xe = g.ext_offsets_from_c[wui + 1] as usize;
            for &ev in &g.ext_edges_from_c[xs..xe] {
                ext_releases.push((false, ev));
            }
        }

        // Simulate narrow cascade (`P_r^{casc+}`):
        // Direct surviving decrements from white nodes do NOT dirty-seed (Theorem 4B);
        // ONLY surviving decrements emitted from cascade-freed parents (`rc -> 0`) dirty-seed!
        let mut dirty_set: HashSet<u32> = HashSet::new();
        let mut worklist: Vec<(bool, u32)> = Vec::new();
        for (target_is_c, tid) in ext_releases {
            if target_is_c {
                let ti = tid as usize;
                if sim_alive[ti] != 0 && sim_rc[ti] > 0 {
                    sim_rc[ti] -= 1;
                    if sim_rc[ti] == 0 {
                        worklist.push((true, tid));
                    }
                }
            } else {
                let ti = tid as usize;
                if sim_ext_rc[ti] > 0 {
                    sim_ext_rc[ti] -= 1;
                    if sim_ext_rc[ti] == 0 {
                        worklist.push((false, tid));
                    }
                }
            }
        }

        while let Some((node_is_c, nid)) = worklist.pop() {
            if node_is_c {
                let ni = nid as usize;
                if sim_alive[ni] == 0 {
                    continue;
                }
                sim_alive[ni] = 0;
                sim_in_old[ni] = 0;
                dirty_set.remove(&nid);
                reclaimed.push(nid);
                let cs = g.offsets[ni] as usize;
                let ce = g.offsets[ni + 1] as usize;
                for &v in &g.edges[cs..ce] {
                    let vi = v as usize;
                    if sim_alive[vi] != 0 && sim_rc[vi] > 0 {
                        sim_rc[vi] -= 1;
                        if sim_rc[vi] == 0 {
                            worklist.push((true, v));
                        } else {
                            dirty_set.insert(v);
                        }
                    }
                }
                let xs = g.ext_offsets_from_c[ni] as usize;
                let xe = g.ext_offsets_from_c[ni + 1] as usize;
                for &ev in &g.ext_edges_from_c[xs..xe] {
                    let evi = ev as usize;
                    if sim_ext_rc[evi] > 0 {
                        sim_ext_rc[evi] -= 1;
                        if sim_ext_rc[evi] == 0 {
                            worklist.push((false, ev));
                        }
                    }
                }
            } else {
                let ni = nid as usize;
                let os = g.ext_out_offsets[ni] as usize;
                let oe = g.ext_out_offsets[ni + 1] as usize;
                for &(t_is_c, v) in &g.ext_out_targets[os..oe] {
                    if t_is_c {
                        let vi = v as usize;
                        if sim_alive[vi] != 0 && sim_rc[vi] > 0 {
                            sim_rc[vi] -= 1;
                            if sim_rc[vi] == 0 {
                                worklist.push((true, v));
                            } else {
                                dirty_set.insert(v);
                            }
                        }
                    } else {
                        let vi = v as usize;
                        if sim_ext_rc[vi] > 0 {
                            sim_ext_rc[vi] -= 1;
                            if sim_ext_rc[vi] == 0 {
                                worklist.push((false, v));
                            }
                        }
                    }
                }
            }
        }

        // Out-degree filter `P_r^{casc+}`: keep surviving dirty seeds with >= 1 outgoing edge in live `G[C]`.
        let mut next_extra: Vec<u32> = dirty_set
            .into_iter()
            .filter(|&u| {
                let ui = u as usize;
                if sim_alive[ui] == 0 || sim_rc[ui] <= 0 {
                    return false;
                }
                let cs = g.offsets[ui] as usize;
                let ce = g.offsets[ui + 1] as usize;
                g.edges[cs..ce].iter().any(|&v| sim_alive[v as usize] != 0)
            })
            .collect();
        next_extra.sort_unstable();

        res.phase3_reclaim_cascade_ns = res
            .phase3_reclaim_cascade_ns
            .saturating_add(t3.elapsed().as_nanos().min(u64::MAX as u128) as u64);

        current_drained.clear();
        current_extra = next_extra;
        round_idx = round_idx.saturating_add(1);
    }

    reclaimed.sort_unstable();
    reclaimed.dedup();
    res.reclaimed_ids = reclaimed;
    for u in 0..n {
        if sim_alive[u] != 0 && sim_in_old[u] != 0 {
            res.surviving_witness_keys.push(g.nodes[u]);
        }
    }
    res
}

// ---------------------------------------------------------------------------
// Self-contained unit tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn key_set(nodes: &[(i64, usize)]) -> SsccKeySet {
        nodes.iter().copied().collect()
    }

    #[test]
    fn witness_set_o1_insert_dedup_remove_and_generational_disjointness() {
        let mut state: GenerationalWitnessState = GenerationalWitnessState::new();
        let a = (5, 0x1000);
        let b = (5, 0x2000);
        let c = (6, 0x3000);

        assert!(state.insert_new(a));
        assert!(!state.insert_new(a)); // dedup
        assert!(state.insert_new(b));
        assert!(state.insert_new(c));
        assert_eq!(state.s_new.len(), 3);

        // Remove middle element (`b`) via swap-remove and verify `c` remains removable.
        assert!(state.remove_any(b));
        assert!(!state.contains_any(b));
        assert!(state.contains_any(a));
        assert!(state.contains_any(c));
        assert_eq!(state.s_new.len(), 2);

        // Promote `a` to `S_OLD`; re-inserting into `S_NEW` must be ignored (`S_NEW ∩ S_OLD = ∅`).
        assert!(state.promote_to_old(a));
        assert!(!state.s_new.contains(a));
        assert!(state.s_old.contains(a));
        assert!(!state.insert_new(a));
        assert_eq!(state.s_old_peak, 1);

        // Minor drain drains `S_NEW` (`c`) while leaving `S_OLD` (`a`) untouched.
        let minor = state.drain_minor();
        assert_eq!(minor, vec![c]);
        assert!(state.s_new.is_empty());
        assert_eq!(state.s_old.len(), 1);

        // Major drain drains both `S_NEW` and `S_OLD`.
        assert!(state.insert_new(b));
        let major = state.drain_major();
        assert_eq!(major.len(), 2);
        assert!(major.contains(&a));
        assert!(major.contains(&b));
        assert_eq!(state.total_len(), 0);
    }

    #[test]
    fn generational_thresholds_follow_adr_0014_policy() {
        assert_eq!(sscc_minor_threshold(0), SSCC_MIN_THRESHOLD);
        assert_eq!(sscc_minor_threshold(10_000), 5_000);
        assert_eq!(sscc_major_threshold(100, 1_000), SSCC_MIN_THRESHOLD);
        assert_eq!(sscc_major_threshold(3_000, 1_000), 6_000);
        assert_eq!(sscc_major_threshold(1_000, 20_000), 10_000);

        let mut state: GenerationalWitnessState = GenerationalWitnessState::new();
        // Zero overhead when S_OLD is empty: never requests major scan.
        for _ in 0..10_000 {
            assert!(!state.note_cycle_alloc_needs_major(100));
        }
        assert_eq!(state.cycle_allocs_since_major, 0);

        // With 1 node in S_OLD, triggers at SSCC_MIN_THRESHOLD (4096) allocations.
        state.promote_to_old((5, 0x1000));
        for _ in 0..(SSCC_MIN_THRESHOLD - 1) {
            assert!(!state.note_cycle_alloc_needs_major(100));
        }
        assert!(state.note_cycle_alloc_needs_major(100));

        // Emptying S_OLD via ARC drop resets `cycle_allocs_since_major` to avoid premature major scan.
        assert!(state.remove_any((5, 0x1000)));
        assert_eq!(state.cycle_allocs_since_major, 0);

        // Embedded-InlineStruct mutating calls suppress `--sscc-compress-scc` while nested.
        assert!(state.effective_compress_scc(true));
        assert!(!state.effective_compress_scc(false));
        state.enter_inline_mut();
        state.enter_inline_mut();
        assert_eq!(state.compress_suppress_depth, 2);
        assert!(!state.effective_compress_scc(true));
        state.exit_inline_mut();
        assert!(!state.effective_compress_scc(true));
        state.exit_inline_mut();
        assert_eq!(state.compress_suppress_depth, 0);
        assert!(state.effective_compress_scc(true));
    }

    #[test]
    fn iterative_tarjan_handles_50000_node_acyclic_chain_without_stack_overflow() {
        const N: usize = 50_000;
        let nodes: Vec<(i64, usize)> = (1..=N).map(|i| (5, i * 8)).collect();
        let live = key_set(&nodes);
        let drained = vec![nodes[0], nodes[N / 2], nodes[N - 1]];

        let cls = classify_live_sccs(
            &drained,
            &live,
            |_| false,
            |(_, ptr), visit| {
                let idx = ptr / 8;
                if idx < N {
                    visit((5, (idx + 1) * 8));
                }
            },
            false,
            true,
        );

        assert_eq!(cls.acyclic_discard.len(), 3);
        assert!(cls.promote_to_old.is_empty());
        assert!(cls.mark_compressed.is_empty());
    }

    #[test]
    fn iterative_tarjan_classifies_self_loop_bridged_sccs_and_figure8_split_guardrail_c() {
        // Topology:
        //   - Self-loop: s -> s
        //   - Figure-8 single SCC (before split): {a, b, c} <-> {d, e} (a->b->c->a, b->d, d->e->d, e->a)
        //   - Acyclic tail off figure-8: e -> leaf1 -> leaf2
        let s = (5, 0x100);
        let a = (5, 0x200);
        let b = (5, 0x208);
        let c = (5, 0x210);
        let d = (5, 0x218);
        let e = (5, 0x220);
        let leaf1 = (5, 0x300);
        let leaf2 = (5, 0x308);
        let live = key_set(&[s, a, b, c, d, e, leaf1, leaf2]);

        let edges = |node: (i64, usize), visit: &mut dyn FnMut((i64, usize))| match node {
            x if x == s => visit(s),
            x if x == a => visit(b),
            x if x == b => {
                visit(c);
                visit(d);
            }
            x if x == c => visit(a),
            x if x == d => visit(e),
            x if x == e => {
                visit(d);
                visit(a);
                visit(leaf1);
            }
            x if x == leaf1 => visit(leaf2),
            _ => {}
        };

        // 1. Base SSCC (`compress_scc = false`): keeps EVERY live-cycle witness (`s, a, d`) and
        //    discards ONLY acyclic `leaf1`.
        let base = classify_live_sccs(
            &[s, a, d, leaf1],
            &live,
            |_| false,
            edges,
            false,
            false,
        );
        assert_eq!(base.acyclic_discard, vec![leaf1]);
        assert_eq!(base.promote_to_old.len(), 3);
        assert!(base.promote_to_old.contains(&s));
        assert!(base.promote_to_old.contains(&a));
        assert!(base.promote_to_old.contains(&d));
        assert!(base.mark_compressed.is_empty());

        // 2a. Opt-in `--sscc-compress-scc` minor scan (`is_major = false`): when `d` is ALREADY
        //     in `S_OLD` and `{a, b}` are newly drained in the same SCC, keep `d`, emit `{a, b}`
        //     in `compressed_discard` (for diag/bit cleanup), mark all 6 cyclic nodes compressed,
        //     and leave `clear_compressed` empty on minor scan.
        let comp_minor = classify_live_sccs(
            &[s, a, b, leaf1],
            &live,
            |k| k == d,
            edges,
            true,
            false,
        );
        assert_eq!(comp_minor.acyclic_discard, vec![leaf1]);
        assert_eq!(comp_minor.promote_to_old, vec![s]);
        assert_eq!(comp_minor.compressed_discard.len(), 2);
        assert!(comp_minor.compressed_discard.contains(&a));
        assert!(comp_minor.compressed_discard.contains(&b));
        assert!(comp_minor.remove_from_old.is_empty());
        assert_eq!(comp_minor.mark_compressed.len(), 6); // s + {a,b,c,d,e}
        assert!(comp_minor.clear_compressed.is_empty());

        // 2b. Opt-in `--sscc-compress-scc` major scan (`is_major = true`): ignores stale
        //     `is_already_in_old` (since `S_OLD` was drained), keeps 1 representative from `{a, d}`,
        //     puts the displaced member in `compressed_discard`, and clears trivial live nodes.
        let comp_major = classify_live_sccs(
            &[s, a, d, leaf1],
            &live,
            |k| k == d,
            edges,
            true,
            true,
        );
        assert_eq!(comp_major.acyclic_discard, vec![leaf1]);
        assert_eq!(comp_major.promote_to_old.len(), 2); // s + 1 of {a, d}
        assert!(comp_major.promote_to_old.contains(&s));
        assert_eq!(comp_major.compressed_discard.len(), 1); // the other of {a, d}
        assert!(comp_major.remove_from_old.is_empty());
        assert_eq!(comp_major.mark_compressed.len(), 6); // s + {a,b,c,d,e}
        assert_eq!(comp_major.clear_compressed.len(), 2); // leaf1 + leaf2

        // 3. After figure-8 bridge deletion (`b->d` and `e->a` severed), `{a,b,c}` and `{d,e}`
        //    split into TWO separate non-trivial SCCs; base SSCC preserves both `a` and `d`.
        let split_edges = |node: (i64, usize), visit: &mut dyn FnMut((i64, usize))| match node {
            x if x == a => visit(b),
            x if x == b => visit(c),
            x if x == c => visit(a),
            x if x == d => visit(e),
            x if x == e => {
                visit(d);
                visit(leaf1);
            }
            x if x == leaf1 => visit(leaf2),
            _ => {}
        };
        let split_live = key_set(&[a, b, c, d, e, leaf1, leaf2]);
        let split_base = classify_live_sccs(
            &[a, d, leaf1],
            &split_live,
            |_| false,
            split_edges,
            false,
            true,
        );
        assert_eq!(split_base.acyclic_discard, vec![leaf1]);
        assert_eq!(split_base.promote_to_old.len(), 2);
        assert!(split_base.promote_to_old.contains(&a));
        assert!(split_base.promote_to_old.contains(&d));
    }

    #[test]
    fn compress_scc_4node_asymmetric_split_exhaustive_all_representatives() {
        // Topology: A -> B -> C <-> D, D -> A (single SCC before split).
        // After deleting D -> A, SCCs are {A} (trivial), {B} (trivial), {C, D} (cyclic).
        // Force EVERY possible representative choice rep ∈ {A, B, C, D} (no HashSet randomness).
        let a = (5, 0x1000);
        let b = (5, 0x1008);
        let c = (5, 0x1010);
        let d = (5, 0x1018);
        let live = key_set(&[a, b, c, d]);

        let post_delete_d_to_a = |node: (i64, usize), visit: &mut dyn FnMut((i64, usize))| match node {
            x if x == a => visit(b),
            x if x == b => visit(c),
            x if x == c => visit(d),
            x if x == d => visit(c),
            _ => {}
        };
        let post_delete_b_to_c = |node: (i64, usize), visit: &mut dyn FnMut((i64, usize))| match node {
            x if x == a => visit(b),
            x if x == c => visit(d),
            x if x == d => {
                visit(c);
                visit(a);
            }
            _ => {}
        };

        for &rep in &[a, b, c, d] {
            // Simulate exact post-overwrite-guard drained set when `D -> A` is deleted:
            //   - rep == A: A already in S_OLD (guard no-op) -> drained = {A}
            //   - rep == B: guard adds A to S_NEW -> drained = {A, B}
            //   - rep == C / D: guard adds A to S_NEW -> drained = {A, rep}
            let drained_da: Vec<(i64, usize)> = if rep == a { vec![a] } else { vec![a, rep] };
            for &is_major in &[true, false] {
                let cls = classify_live_sccs(
                    &drained_da,
                    &live,
                    |k| !is_major && k == rep,
                    post_delete_d_to_a,
                    true,
                    is_major,
                );
                let live_old_cd = cls.promote_to_old.iter().any(|x| *x == c || *x == d)
                    || (!is_major && (rep == c || rep == d));
                assert!(
                    live_old_cd,
                    "4-node split lost witness for {{C,D}} with rep={rep:?} is_major={is_major}: {cls:?}"
                );
                assert!(cls.mark_compressed.contains(&c));
                assert!(cls.mark_compressed.contains(&d));
                if is_major {
                    assert!(cls.clear_compressed.contains(&a));
                    assert!(cls.clear_compressed.contains(&b));
                }
            }

            // Symmetric deletion of `B -> C` for all representatives.
            let drained_bc: Vec<(i64, usize)> = if rep == c { vec![c] } else { vec![c, rep] };
            for &is_major in &[true, false] {
                let cls = classify_live_sccs(
                    &drained_bc,
                    &live,
                    |k| !is_major && k == rep,
                    post_delete_b_to_c,
                    true,
                    is_major,
                );
                let live_old_cd = cls.promote_to_old.iter().any(|x| *x == c || *x == d)
                    || (!is_major && (rep == c || rep == d));
                assert!(
                    live_old_cd,
                    "4-node B->C split lost witness for {{C,D}} with rep={rep:?} is_major={is_major}: {cls:?}"
                );
            }
        }
    }

    #[test]
    fn compress_scc_2node_selfloop_exhaustive_all_representatives() {
        // External review minimal counterexample: A -> B, B -> A, B -> B.
        // After deleting B -> A, SCCs are {A} (trivial) and {B} (non-trivial via self-loop).
        // Force EVERY representative choice rep ∈ {A, B} across both major and minor scans.
        let a = (5, 0x2000);
        let b = (5, 0x2008);
        let live = key_set(&[a, b]);

        let post_delete_b_to_a = |node: (i64, usize), visit: &mut dyn FnMut((i64, usize))| match node {
            x if x == a => visit(b),
            x if x == b => visit(b),
            _ => {}
        };

        for &rep in &[a, b] {
            // If rep == A, overwrite guard on old_val=A is a no-op -> drained = {A}.
            // If rep == B, overwrite guard adds A to S_NEW -> drained = {A, B}.
            let drained: Vec<(i64, usize)> = if rep == a { vec![a] } else { vec![a, b] };
            for &is_major in &[true, false] {
                let cls = classify_live_sccs(
                    &drained,
                    &live,
                    |k| !is_major && k == rep,
                    post_delete_b_to_a,
                    true,
                    is_major,
                );
                let has_b_witness = cls.promote_to_old.contains(&b) || (!is_major && rep == b);
                assert!(
                    has_b_witness,
                    "2-node self-loop lost witness for {{B}} with rep={rep:?} is_major={is_major}: {cls:?}"
                );
                assert!(cls.mark_compressed.contains(&b));
                if is_major {
                    assert!(cls.clear_compressed.contains(&a));
                    assert!(cls.acyclic_discard.contains(&a));
                }
            }
        }
    }

    #[test]
    fn diagnostic_registry_formats_white_cycle_weak_hints_deterministically() {
        let mut reg = WitnessDiagRegistry::new();
        let owner = "TreeNode";
        let field = "parent";
        let file = "tree.tq";
        let desc = TalqorWitnessSiteDesc {
            owner_type_ptr: owner.as_ptr(),
            owner_type_len: owner.len(),
            field_or_op_ptr: field.as_ptr(),
            field_or_op_len: field.len(),
            file_ptr: file.as_ptr(),
            file_len: file.len(),
            line: 42,
            col: 9,
            suggest_weak: 1,
            _pad: [0; 7],
        };
        unsafe {
            reg.register_c_sites(&desc as *const TalqorWitnessSiteDesc, 1);
        }
        let s1 = reg.register_site_info(WitnessSiteInfo {
            owner_type: "list".to_string(),
            field_or_op: "set".to_string(),
            file: "graph.tq".to_string(),
            line: 10,
            col: 5,
            suggest_weak: false,
        });
        assert_eq!(s1, 1);

        reg.record_witness_site((5, 0x1000), 0);
        reg.record_witness_site((5, 0x2000), 0);
        reg.record_witness_site((6, 0x3000), 1);

        let lines = reg.drain_white_cycle_diagnostics(&[(5, 0x1000), (5, 0x2000), (6, 0x3000)]);
        assert_eq!(lines.len(), 2);
        assert!(lines[0].contains("TreeNode.parent (tree.tq:42:9)"));
        assert!(lines[0].contains("in batch (witnesses=2)"));
        assert!(lines[0].contains("consider `weak parent: <Class>?`"));
        assert!(lines[1].contains("list.set (graph.tq:10:5)"));
        assert!(!lines[1].contains("consider `weak"));
        // Drained witnesses must not fire twice.
        assert!(reg.drain_white_cycle_diagnostics(&[(5, 0x1000)]).is_empty());

        // Reloading a JIT module with 0 sites clears stale site metadata and witness mappings.
        reg.record_witness_site((5, 0x4000), 0);
        unsafe {
            reg.register_c_sites(std::ptr::null(), 0);
        }
        assert!(reg.drain_white_cycle_diagnostics(&[(5, 0x4000)]).is_empty());
    }

    fn build_test_csr(
        nodes: &[(i64, usize)],
        drained: &[(i64, usize)],
        old: &[(i64, usize)],
        edges_list: &[(usize, usize)],
    ) -> GcSubgraphCsr {
        let mut csr = GcSubgraphCsr::with_capacity(nodes.len());
        for (i, &n) in nodes.iter().enumerate() {
            csr.nodes.push(n);
            csr.trial_rc.push(1);
            let mut f = CSR_FLAG_LIVE;
            if drained.contains(&n) {
                f |= CSR_FLAG_DRAINED;
            }
            if old.contains(&n) {
                f |= CSR_FLAG_IN_OLD;
            }
            csr.flags.push(f);
            csr.node_to_id.insert(n, i as u32);
        }
        for u in 0..nodes.len() {
            csr.offsets.push(csr.edges.len() as u32);
            for &(src, dst) in edges_list {
                if src == u {
                    if dst == u {
                        csr.flags[u] |= CSR_FLAG_SELF_LOOP;
                    }
                    csr.edges.push(dst as u32);
                }
            }
        }
        csr.offsets.push(csr.edges.len() as u32);
        csr
    }

    /// Returns `true` iff the subgraph of `(0..n, edges_list)` induced on `V \ witnesses` is a DAG.
    fn is_dag_without(n: usize, edges_list: &[(usize, usize)], witnesses: &[usize]) -> bool {
        let mut blocked = vec![false; n];
        for &w in witnesses {
            blocked[w] = true;
        }
        let mut indeg = vec![0usize; n];
        let mut adj = vec![Vec::new(); n];
        for &(u, v) in edges_list {
            if !blocked[u] && !blocked[v] {
                if u == v {
                    return false;
                }
                adj[u].push(v);
                indeg[v] += 1;
            }
        }
        let mut q: Vec<usize> = (0..n).filter(|&u| !blocked[u] && indeg[u] == 0).collect();
        let mut popped = 0usize;
        let expected = (0..n).filter(|&u| !blocked[u]).count();
        while let Some(u) = q.pop() {
            popped += 1;
            for &v in &adj[u] {
                indeg[v] -= 1;
                if indeg[v] == 0 {
                    q.push(v);
                }
            }
        }
        popped == expected
    }

    #[test]
    fn dfs_fvs_compresses_3cycle_figure8_4node_split_and_2node_selfloop_preserving_fvs_dag() {
        // 1. 3-cycle: 0 -> 1 -> 2 -> 0, all 3 witnessed -> DFS-FVS compresses 3 -> 1, G[V\W'] is DAG.
        let n3 = [(5, 0x10), (5, 0x20), (5, 0x30)];
        let e3 = [(0, 1), (1, 2), (2, 0)];
        let csr3 = build_test_csr(&n3, &n3, &[], &e3);
        let cls3 = classify_live_sccs_csr(&csr3, false, true, true, None);
        assert_eq!(cls3.promote_to_old.len(), 1, "3-cycle must compress 3 -> 1: {cls3:?}");
        assert_eq!(cls3.compressed_discard.len(), 2, "{cls3:?}");
        assert!(cls3.mark_compressed.is_empty(), "DFS-FVS never touches IN_COMPRESSED_SCC");
        let w3: Vec<usize> = cls3
            .promote_to_old
            .iter()
            .map(|k| n3.iter().position(|x| x == k).unwrap())
            .collect();
        assert!(is_dag_without(3, &e3, &w3));

        // On Minor GC (`is_major = false`), `--sscc-compress-fvs` must behave like Base SSCC (keep all 3).
        let cls3_minor = classify_live_sccs_csr(&csr3, false, true, false, None);
        assert_eq!(cls3_minor.promote_to_old.len(), 3, "{cls3_minor:?}");
        assert!(cls3_minor.compressed_discard.is_empty());

        // 2. Figure-8: {0->1->0} <-> {2->3->2} bridged by 1->2, 3->0, all 4 witnessed -> compresses 4 -> 2,
        //    and remains a DAG after deleting ANY subset of bridge edges (zero overwrite guards!).
        let n4 = [(5, 0x100), (5, 0x108), (5, 0x110), (5, 0x118)];
        let e_fig8 = [(0, 1), (1, 0), (1, 2), (2, 3), (3, 2), (3, 0)];
        let csr_fig8 = build_test_csr(&n4, &n4, &[], &e_fig8);
        let cls_fig8 = classify_live_sccs_csr(&csr_fig8, false, true, true, None);
        assert!(
            cls_fig8.promote_to_old.len() < 4 && cls_fig8.promote_to_old.len() >= 2,
            "figure-8 must compress 4 -> 2 (tau_DFVS=2): {cls_fig8:?}"
        );
        let w_fig8: Vec<usize> = cls_fig8
            .promote_to_old
            .iter()
            .map(|k| n4.iter().position(|x| x == k).unwrap())
            .collect();
        assert!(is_dag_without(4, &e_fig8, &w_fig8));
        // Deleting any single edge or both bridges preserves DAG property (deletion monotonicity).
        for del in 0..e_fig8.len() {
            let sub: Vec<(usize, usize)> = e_fig8
                .iter()
                .enumerate()
                .filter(|&(i, _)| i != del)
                .map(|(_, &e)| e)
                .collect();
            assert!(is_dag_without(4, &sub, &w_fig8));
        }

        // 3. 4-node asymmetric split: 0 -> 1 -> 2 <-> 3, 3 -> 0 (all 4 witnessed).
        //    DFS-FVS must compress and ALWAYS preserve G[V\W'] DAG across all permutations.
        let e_asym = [(0, 1), (1, 2), (2, 3), (3, 2), (3, 0)];
        let csr_asym = build_test_csr(&n4, &n4, &[], &e_asym);
        let cls_asym = classify_live_sccs_csr(&csr_asym, false, true, true, None);
        assert!(cls_asym.promote_to_old.len() < 4, "{cls_asym:?}");
        let w_asym: Vec<usize> = cls_asym
            .promote_to_old
            .iter()
            .map(|k| n4.iter().position(|x| x == k).unwrap())
            .collect();
        assert!(is_dag_without(4, &e_asym, &w_asym));
        // Delete D -> A (3 -> 0): {C, D} must still be broken!
        let e_asym_split = [(0, 1), (1, 2), (2, 3), (3, 2)];
        assert!(is_dag_without(4, &e_asym_split, &w_asym));

        // 4. 2-node self-loop: 0 -> 1, 1 -> 0, 1 -> 1 (both permutations of node ordering!).
        let n2 = [(5, 0x200), (5, 0x208)];
        let e2_a = [(0, 1), (1, 0), (1, 1)];
        let csr2_a = build_test_csr(&n2, &n2, &[], &e2_a);
        let cls2_a = classify_live_sccs_csr(&csr2_a, false, true, true, None);
        let w2_a: Vec<usize> = cls2_a
            .promote_to_old
            .iter()
            .map(|k| n2.iter().position(|x| x == k).unwrap())
            .collect();
        assert!(w2_a.contains(&1), "self-loop node B must ALWAYS stay in F_K: {cls2_a:?}");
        assert!(is_dag_without(2, &e2_a, &w2_a));
        assert!(is_dag_without(2, &[(0, 1), (1, 1)], &w2_a));

        // Reversed DFS start order (B=0, A=1): 0 -> 1, 0 -> 0, 1 -> 0 -> compresses 2 -> 1 ({B})!
        let e2_b = [(0, 1), (0, 0), (1, 0)];
        let csr2_b = build_test_csr(&n2, &n2, &[], &e2_b);
        let cls2_b = classify_live_sccs_csr(&csr2_b, false, true, true, None);
        assert_eq!(cls2_b.promote_to_old, vec![n2[0]], "starting at B compresses 2 -> 1: {cls2_b:?}");
        assert!(is_dag_without(2, &e2_b, &[0]));
        assert!(is_dag_without(2, &[(1, 0), (0, 0)], &[0]));
    }

    #[test]
    fn verify_full_rescan_independent_passes_on_live_and_catches_missed_white_cycle() {
        let a = (5, 0x100);
        let b = (5, 0x108);
        let c = (5, 0x200);
        let d = (5, 0x208);

        // 1. Live anchored 2-cycle {a <-> b} with external root on `a` (rc(a)=2, rc(b)=1):
        //    independent full rescan must report 0 white nodes, 0 dangling, 0 underflow.
        let ok = verify_full_rescan_independent(
            &[a, b],
            |k| if k == a { 2 } else { 1 },
            |_| true,
            |u, visit| {
                if u == a {
                    visit(b);
                } else if u == b {
                    visit(a);
                }
            },
        );
        assert_eq!(ok.nodes_visited, 2);
        assert_eq!(ok.live_count, 2);
        assert!(ok.white_nodes.is_empty());
        assert!(ok.dangling_witnesses.is_empty());
        assert!(ok.underflow_nodes.is_empty());

        // 2. Uncollected unreachable 2-cycle {c <-> d} (rc(c)=1, rc(d)=1, 0 external roots)
        //    coexisting with live {a <-> b}: verifier MUST detect white_nodes == [c, d]!
        let leaked = verify_full_rescan_independent(
            &[a, c],
            |k| if k == a { 2 } else { 1 },
            |_| true,
            |u, visit| match u {
                x if x == a => visit(b),
                x if x == b => visit(a),
                x if x == c => visit(d),
                x if x == d => visit(c),
                _ => {}
            },
        );
        assert_eq!(leaked.nodes_visited, 4);
        assert_eq!(leaked.live_count, 2);
        assert_eq!(leaked.white_nodes, vec![c, d]);
        assert!(leaked.dangling_witnesses.is_empty());
        assert!(leaked.underflow_nodes.is_empty());

        // 3. Dangling witness (rc == 0) is explicitly flagged.
        let dangling = verify_full_rescan_independent(&[c], |_| 0, |_| true, |_, _| {});
        assert_eq!(dangling.dangling_witnesses, vec![c]);
    }

    #[test]
    fn phase5b_scheduling_decoupled_fixed_and_minor_backoff_policies() {
        // 1. Coupled vs Decoupled: with |S_old| = 20_000 and L = 20_000,
        //    coupled threshold = max(4096, 40_000, 10_000) = 40_000,
        //    decoupled threshold = max(4096, 10_000) = 10_000.
        assert_eq!(sscc_major_threshold(20_000, 20_000), 40_000);
        assert_eq!(sscc_major_threshold_decoupled(20_000), 10_000);

        let mut st_coupled: GenerationalWitnessState = GenerationalWitnessState::new();
        let mut st_decoupled: GenerationalWitnessState = GenerationalWitnessState::new();
        for i in 1..=20_000usize {
            st_coupled.promote_to_old((5, i * 8));
            st_decoupled.promote_to_old((5, i * 8));
        }
        let mut hit_coupled = None;
        let mut hit_decoupled = None;
        for step in 1..=45_000usize {
            if hit_coupled.is_none()
                && st_coupled.note_cycle_alloc_needs_major_with_policy(
                    20_000,
                    SSCC_MAJOR_BUDGET_COUPLED,
                    0,
                )
            {
                hit_coupled = Some(step);
            }
            if hit_decoupled.is_none()
                && st_decoupled.note_cycle_alloc_needs_major_with_policy(
                    20_000,
                    SSCC_MAJOR_BUDGET_DECOUPLED,
                    0,
                )
            {
                hit_decoupled = Some(step);
            }
        }
        assert_eq!(hit_coupled, Some(40_000));
        assert_eq!(hit_decoupled, Some(10_000));

        // 2. Fixed-index alignment fires identically regardless of |S_old| size.
        let mut st_base: GenerationalWitnessState = GenerationalWitnessState::new();
        let mut st_fvs: GenerationalWitnessState = GenerationalWitnessState::new();
        for i in 1..=500usize {
            st_base.promote_to_old((5, i * 8));
        }
        st_fvs.promote_to_old((5, 8)); // 500x smaller S_old
        let mut hits_base = Vec::new();
        let mut hits_fvs = Vec::new();
        for step in 1..=250u64 {
            if st_base.note_cycle_alloc_needs_major_with_policy(1000, SSCC_MAJOR_BUDGET_FIXED, 100) {
                hits_base.push(step);
            }
            if st_fvs.note_cycle_alloc_needs_major_with_policy(1000, SSCC_MAJOR_BUDGET_FIXED, 100) {
                hits_fvs.push(step);
            }
        }
        assert_eq!(hits_base, vec![100, 200]);
        assert_eq!(hits_fvs, vec![100, 200]);
        assert!(!st_base.needs_major_with_policy(10, SSCC_MAJOR_BUDGET_FIXED));

        // 3. Minor backoff: doubles on reclaimed==0 up to 1<<20, halves on >=25% yield, untouched when off.
        let mut st_bo: GenerationalWitnessState = GenerationalWitnessState::new();
        assert_eq!(st_bo.effective_minor_threshold(100, false), SSCC_MIN_THRESHOLD);
        assert_eq!(st_bo.effective_minor_threshold(100, true), SSCC_MIN_THRESHOLD);
        let (t1, d1) = st_bo.update_minor_backoff_after_collect(100, 0, 4096);
        assert_eq!((t1, d1), (8192, true));
        assert_eq!(st_bo.effective_minor_threshold(100, false), SSCC_MIN_THRESHOLD);
        assert_eq!(st_bo.effective_minor_threshold(100, true), 8192);
        let (t2, d2) = st_bo.update_minor_backoff_after_collect(100, 0, 8192);
        assert_eq!((t2, d2), (16384, true));
        let (t3, d3) = st_bo.update_minor_backoff_after_collect(100, 5000, 16384);
        assert_eq!((t3, d3), (8192, false));
    }

    #[test]
    fn phase6c_anti_inversion_eliminates_fvs_trigger_inversion_and_preserves_w_backstop() {
        // 1. Cardinality invariance: Base SSCC (|S_old|=20_000) and DFS-FVS (|S_old|=500)
        //    under identical live heap L=20_000 fire Major GC at the EXACT same alloc index.
        let mut st_base: GenerationalWitnessState = GenerationalWitnessState::new();
        let mut st_fvs: GenerationalWitnessState = GenerationalWitnessState::new();
        for i in 1..=20_000usize {
            st_base.promote_to_old((5, i * 8));
        }
        for i in 1..=500usize {
            st_fvs.promote_to_old((5, i * 8));
        }
        st_base.on_minor_collect_completed(20_000, true);
        st_fvs.on_minor_collect_completed(20_000, true);

        let mut hit_base = None;
        let mut hit_fvs = None;
        for step in 1..=30_000usize {
            if hit_base.is_none()
                && st_base.note_cycle_alloc_needs_major_with_policy(
                    20_000,
                    SSCC_MAJOR_BUDGET_ANTI_INVERSION,
                    0,
                )
            {
                hit_base = Some(step);
            }
            if hit_fvs.is_none()
                && st_fvs.note_cycle_alloc_needs_major_with_policy(
                    20_000,
                    SSCC_MAJOR_BUDGET_ANTI_INVERSION,
                    0,
                )
            {
                hit_fvs = Some(step);
            }
        }
        // T_major_AI(L_base=20_000, L=20_000, b_maj=0) = max(4096, 0, 20_000, 13_333) = 20_000.
        assert_eq!(hit_base, Some(20_000));
        assert_eq!(hit_fvs, Some(20_000));

        // 2. Adaptive Major backoff doubles on empty Major GC (capped at SSCC_MAJOR_BACKOFF_MAX)
        //    and halves when yield >= 25%.
        let (b1, d1) = st_fvs.update_major_backoff_after_collect(20_000, 0, 10_000);
        assert_eq!((b1, d1), (8192, true));
        let (b2, d2) = st_fvs.update_major_backoff_after_collect(20_000, 5000, 10_000);
        assert_eq!((b2, d2), (10_000, false)); // floor = max(cur/2, live_after/2, 4096) = 10_000

        // 3. Theorem 3B-AI W-nonempty backstop fires when S_old is empty and S_new is non-empty.
        let mut st_w: GenerationalWitnessState = GenerationalWitnessState::new();
        st_w.insert_new((5, 0x1000));
        let mut fired_at = None;
        for step in 1..=(SSCC_MINOR_BACKOFF_MAX + 5) {
            if st_w.note_cycle_alloc_needs_major_with_policy(
                1000,
                SSCC_MAJOR_BUDGET_ANTI_INVERSION,
                0,
            ) {
                fired_at = Some(step);
                break;
            }
        }
        assert_eq!(fired_at, Some(SSCC_MINOR_BACKOFF_MAX));
    }

    #[test]
    fn fix5a_offline_snapshot_decomp_lower_bound_and_cascade_parity() {
        // Construct G[C]:
        //   - Dead 2-cycle {0 <-> 1} -> acyclic bridge ext_0 (rc=1) -> dead 2-cycle {2 <-> 3}
        //   - Live 2-cycle {4 <-> 5} (rc(4)=2, rc(5)=1) -> acyclic tail 6 (rc(6)=1)
        //   - Pure acyclic chain 7 -> 8 (rc(7)=1, rc(8)=1)
        let n = 9usize;
        let nodes: Vec<(i64, usize)> = (0..n).map(|i| (5, (i + 1) * 0x100)).collect();
        let mut node_to_id = SsccKeyMap::default();
        for (i, &k) in nodes.iter().enumerate() {
            node_to_id.insert(k, i as u32);
        }
        let rc = vec![1, 1, 2, 1, 2, 1, 1, 1, 1];
        let adj: [Vec<u32>; 9] = [
            vec![1],
            vec![0],
            vec![3],
            vec![2],
            vec![5],
            vec![4, 6],
            vec![],
            vec![8],
            vec![],
        ];
        let mut offsets = Vec::with_capacity(n + 1);
        let mut edges = Vec::new();
        for list in &adj {
            offsets.push(edges.len() as u32);
            edges.extend_from_slice(list);
        }
        offsets.push(edges.len() as u32);
        let mut ext_offsets_from_c = vec![0u32; n + 1];
        // Node 1 has edge to ext_0, which points to node 2 (rc=2 -> drops to 1 when ext_0 frees!).
        for i in 2..=n {
            ext_offsets_from_c[i] = 1;
        }
        let g = FrozenCycleGraph {
            nodes,
            node_to_id,
            rc,
            offsets,
            edges,
            ext_nodes: vec![(5, 0x9000)],
            ext_rc: vec![1],
            ext_offsets_from_c,
            ext_edges_from_c: vec![0],
            ext_out_offsets: vec![0, 1],
            ext_out_targets: vec![(true, 2)],
        };

        let core = analyze_frozen_cycle_graph(&g);
        // Z = {0,1,2,3,4,5} (6), Q = Z ∪ {6} (7), U_unreach_round0 = {0,1} (2), M_min = {0,1} (2)
        assert_eq!(core.z_count, 6);
        assert_eq!(core.q_count, 7);
        assert_eq!(core.u_unreach_count, 2);
        assert_eq!(core.m_min_count, 2);

        // Policy 1: Base W = {0,1,2,3,4,5,7} (includes out-of-Q witness 7)
        let base = simulate_offline_major_gc(&g, &core, &[0, 1, 2, 3, 4, 5, 7], OfflinePolicyKind::Base);
        // Policy 2: DFS-FVS W = {0,2,4} (zero out-of-Q witnesses)
        let fvs = simulate_offline_major_gc(&g, &core, &[0, 2, 4], OfflinePolicyKind::DfsFvs);
        // Policy 3: AllocReg W = C = {0..9}
        let wc = simulate_offline_major_gc(&g, &core, &(0..9u32).collect::<Vec<_>>(), OfflinePolicyKind::AllocRegWc);

        for sim in [&base, &fvs, &wc] {
            assert!(sim.is_valid_dfvs);
            assert_eq!(sim.m_in_q, core.q_count, "First-Round Scan Lower-Bound Lemma");
            assert_eq!(sim.m_out_q == 0, sim.w_out_q == 0);
            assert_eq!(sim.reclaimed_ids, vec![0, 1, 2, 3]);
            assert_eq!(sim.productive_rounds, 2);
        }
        assert_eq!(fvs.m_out_q, 0);
        assert_eq!(fvs.edges_out_q, 0);
        assert_eq!(base.m_out_q, 2); // 7 -> 8
        assert_eq!(wc.m_out_q, 2);

        // Shadow cycle detector catches unwitnessed cycle {2, 3}.
        let mut partial_w = SsccKeySet::default();
        partial_w.insert(g.nodes[0]);
        partial_w.insert(g.nodes[4]);
        let missed = find_unwitnessed_cycles_on_frozen(&g, &partial_w);
        assert_eq!(missed, vec![vec![g.nodes[2], g.nodes[3]]]);

        let stats = compute_pause_distribution_stats(&[100, 300, 200, 400, 500]);
        assert_eq!(stats.count, 5);
        assert_eq!(stats.total_ns, 1500);
        assert_eq!(stats.min_ns, 100);
        assert_eq!(stats.median_ns, 300);
        assert_eq!(stats.max_ns, 500);
    }
}
