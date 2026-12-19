//! Store-Side Cycle Collection (SSCC) core runtime structures & algorithms (ADR 0014 §3.3, §4.4).
//!
//! Self-contained module (wired into `runtime.rs` in Milestone 3C) providing:
//! 1. `O(1)`-removable generational witness sets (`WitnessSet` / `GenerationalWitnessState`)
//!    for `S_NEW` and `S_OLD` with amortized minor/major trigger thresholds;
//! 2. Iterative explicit-stack Tarjan SCC survivor classification (`classify_live_sccs`)
//!    enforcing Guardrail C (base mode never drops live-cycle witnesses; opt-in
//!    `--sscc-compress-scc` selects a single representative preferring existing `S_OLD`);
//! 3. Diagnostic missing-`weak` witness site registry & non-blocking formatter (`--sscc-diag-cycles`).

use std::collections::{BTreeMap, HashMap, HashSet};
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
// O(1)-removable generational witness sets (`S_NEW` and `S_OLD`)
// ---------------------------------------------------------------------------

#[derive(Default)]
pub struct WitnessSet {
    nodes: Vec<(i64, usize)>,
    indices: SsccKeyMap<usize>,
}

impl WitnessSet {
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
        self.indices.contains_key(&key)
    }

    /// Insert `key` if absent. Returns `(new_len, newly_inserted)`.
    #[inline]
    pub fn insert(&mut self, key: (i64, usize)) -> (usize, bool) {
        if !self.indices.contains_key(&key) {
            let idx = self.nodes.len();
            self.nodes.push(key);
            self.indices.insert(key, idx);
            (self.nodes.len(), true)
        } else {
            (self.nodes.len(), false)
        }
    }

    /// Remove `key` in `O(1)` via swap-remove. Returns `(new_len, removed)`.
    #[inline]
    pub fn remove(&mut self, key: (i64, usize)) -> (usize, bool) {
        if let Some(idx) = self.indices.remove(&key) {
            let last_idx = self.nodes.len() - 1;
            if idx != last_idx {
                let moved = self.nodes[last_idx];
                self.nodes.swap_remove(idx);
                self.indices.insert(moved, idx);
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
        self.indices.clear();
        std::mem::take(&mut self.nodes)
    }

    #[inline]
    pub fn clear(&mut self) {
        self.indices.clear();
        self.nodes.clear();
    }

    #[inline]
    pub fn as_slice(&self) -> &[(i64, usize)] {
        &self.nodes
    }
}

#[derive(Default)]
pub struct GenerationalWitnessState {
    pub s_new: WitnessSet,
    pub s_old: WitnessSet,
    pub cycle_allocs_since_major: usize,
    pub s_old_peak: usize,
    /// Active nesting depth of embedded-`InlineStruct` mutating method calls (`#120` item 4).
    /// While `> 0`, `--sscc-compress-scc` compression is suppressed during GC so pre-witnessed
    /// children cannot be `compressed_discard`ed and uncompressed roots cannot be newly compressed.
    pub compress_suppress_depth: u32,
}

impl GenerationalWitnessState {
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
        let (_, inserted) = self.s_new.insert(key);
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
        let (old_len, removed_old) = self.s_old.remove(key);
        if removed_old && old_len == 0 {
            self.cycle_allocs_since_major = 0;
        }
        removed_new || removed_old
    }

    /// Drain `S_NEW` only for a minor collection (`S_OLD` stays intact with `IN_WITNESS = 1`).
    #[inline]
    pub fn drain_minor(&mut self) -> Vec<(i64, usize)> {
        self.s_new.drain_all()
    }

    /// Drain both `S_NEW` and `S_OLD` for a major collection and reset `cycle_allocs_since_major`.
    pub fn drain_major(&mut self) -> Vec<(i64, usize)> {
        self.cycle_allocs_since_major = 0;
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

    /// Zero-overhead amortized major trigger checked on cycle-capable allocation.
    #[inline]
    pub fn note_cycle_alloc_needs_major(&mut self, live_cycle_capable: usize) -> bool {
        if self.s_old.is_empty() {
            return false;
        }
        self.cycle_allocs_since_major = self.cycle_allocs_since_major.saturating_add(1);
        self.cycle_allocs_since_major >= sscc_major_threshold(self.s_old.len(), live_cycle_capable)
    }

    #[inline]
    pub fn needs_minor(&self, live_cycle_capable: usize) -> bool {
        self.s_new.len() >= sscc_minor_threshold(live_cycle_capable)
    }

    #[inline]
    pub fn needs_major(&self, live_cycle_capable: usize) -> bool {
        !self.s_old.is_empty()
            && self.cycle_allocs_since_major
                >= sscc_major_threshold(self.s_old.len(), live_cycle_capable)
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
        self.s_old_peak = 0;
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
}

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

    // Build compact induced adjacency list over `live_set`.
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut has_self_loop = vec![false; n];
    let mut build_edges: u64 = 0;
    for u in 0..n {
        let node = id_to_node[u];
        let neighbors = &mut adj[u];
        let self_loop = &mut has_self_loop[u];
        let track_edges = stats.is_some();
        for_each_edge(node, &mut |target| {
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

    let mut dfs_nodes: u64 = 0;
    let mut dfs_edges: u64 = 0;
    let track_dfs = stats.is_some();

    for start in 0..n {
        if index[start] != UNVISITED {
            continue;
        }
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
                if track_dfs {
                    dfs_edges = dfs_edges.saturating_add(1);
                }
                let v = adj[u][edge_idx];
                call_stack.last_mut().expect("call stack non-empty").1 = edge_idx + 1;
                if index[v] == UNVISITED {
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
        let mut state = GenerationalWitnessState::new();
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

        let mut state = GenerationalWitnessState::new();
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
}
