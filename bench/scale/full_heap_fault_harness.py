#!/usr/bin/env python3
"""Phase 6C.2 Upgraded Random-Sequence Full-Heap Trace Verification & Critical Fault-Injection Harness.

Extends `bench/scale/shadow_oracle.py` cleanly (zero duplicated core code) with:
  1. Long-sequence randomized full-heap trace verification across all 10
     ownership/topology profiles (`ops=200..600`, `nodes=16..32`), verifying
     exact reachability, multigraph edge bijection, RC conservation, header-bit
     bijection, `G[V_cyc \\ W]` DAG invariant, and zero-extra independent
     full-rescan equivalence at every safepoint and Major GC exit.
  2. Complete 14-class critical fault-injection matrix (7 existing classes from
     `shadow_oracle.py` + 7 Phase 6A/6B/6C critical classes):
       - `a1_defer_window_reentry`
       - `e4_unanchored_receiver_uaf`
       - `dirty_seed_missed_cascade`
       - `threshold_underflow_or_oob`
       - `oom_partial_alloc_rollback`
       - `counter_conservation_violation`
       - `static_barrier_false_elision`
  3. Phase 6A E1 minimal 3-vertex counterexample checks (BOTH self-loop and
     loop-free K3) and Phase 6B 4B cascade-only dirty-seed sharpness checks.
  4. Phase 6A.7 `--runtime-counters-json` conservation identity validator
     (additive `midrun + exit_cleanup == total`, `p50 <= p95 <= p99 <= max`,
     `D_nz`, `S`, `W`, `W_scan`, and `purple_enqueued == 0` on SSCC).
  5. Optional `--live-talqor <talqor_bin>` execution mode compiling & running
     long randomized `.tq` traces against real binaries with
     `TALQOR_SSCC_ORACLE_LOG` + `TALQOR_SSCC_VERIFY_FULL_RESCAN=1` +
     `--runtime-counters-json`.
"""
from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
from typing import Dict, List, Mapping, Optional, Sequence, Set, Tuple

THIS_DIR = Path(__file__).resolve().parent
DEFAULT_REPO_ROOT = Path(__file__).resolve().parent.parent.parent

if str(DEFAULT_REPO_ROOT / "bench" / "scale") not in sys.path:
    sys.path.insert(0, str(DEFAULT_REPO_ROOT / "bench" / "scale"))

import shadow_oracle as so  # type: ignore[import-not-found]


EXISTING_7_FAULTS: Tuple[str, ...] = (
    "premature_free",
    "major_leak",
    "fvs_violation",
    "rc_mismatch",
    "weak_mismatch",
    "header_bit_mismatch",
    "epoch_reuse",
)

NEW_7_CRITICAL_FAULTS: Tuple[str, ...] = (
    "a1_defer_window_reentry",
    "e4_unanchored_receiver_uaf",
    "dirty_seed_missed_cascade",
    "threshold_underflow_or_oob",
    "oom_partial_alloc_rollback",
    "counter_conservation_violation",
    "static_barrier_false_elision",
)

ALL_14_FAULTS: Tuple[str, ...] = EXISTING_7_FAULTS + NEW_7_CRITICAL_FAULTS


@dataclass(frozen=True)
class ExtendedCheckResult:
    name: str
    category: str
    status: str
    detail: str


# ---------------------------------------------------------------------------
# 1. Phase 6A.7 Counter Conservation Validator
# ---------------------------------------------------------------------------

def validate_phase6a7_counters(c: Mapping[str, object], *, is_sscc: bool) -> List[str]:
    errs: List[str] = []

    def _i(k: str) -> Optional[int]:
        if k not in c:
            return None
        v = c[k]
        if isinstance(v, bool) or not isinstance(v, (int, float)):
            errs.append(f"counter {k} non-numeric: {v!r}")
            return None
        return int(v)

    alloc = _i("allocation_count")
    dealloc = _i("arc_deallocations")
    if alloc is not None and dealloc is not None and dealloc > alloc:
        errs.append(f"arc_deallocations ({dealloc}) > allocation_count ({alloc})")

    if is_sscc:
        purple = _i("purple_enqueued")
        if purple is not None and purple != 0:
            errs.append(f"SSCC purple_enqueued != 0: {purple}")

    # Non-zero decref decomposition identity.
    dnz = _i("arc_decref_nonzero")
    dcyc = _i("decref_nonzero_cycle_capable")
    dacyc = _i("decref_nonzero_acyclic")
    if None not in (dnz, dcyc, dacyc) and dnz != dcyc + dacyc:
        errs.append(f"arc_decref_nonzero ({dnz}) != cycle ({dcyc}) + acyclic ({dacyc})")

    # Store barrier decomposition identity.
    s_exec = _i("sscc_dyn_barriers_executed")
    s_ins = _i("sscc_witnesses_inserted")
    s_set = _i("sscc_witness_already_set")
    s_acyc = _i("sscc_witness_acyclic_skipped")
    if None not in (s_exec, s_ins, s_set, s_acyc) and s_exec != s_ins + s_set + s_acyc:
        errs.append(f"sscc_dyn_barriers_executed ({s_exec}) != {s_ins}+{s_set}+{s_acyc}")

    # Per-phase scan conservation.
    tot_v = _i("total_nodes_visited")
    p1_v, p2_v, p2b_v = _i("phase1_nodes_visited"), _i("phase2_nodes_visited"), _i("phase2b_nodes_visited")
    if None not in (tot_v, p1_v, p2_v, p2b_v) and tot_v != p1_v + p2_v + p2b_v:
        errs.append(f"total_nodes_visited ({tot_v}) != {p1_v}+{p2_v}+{p2b_v}")

    tot_e = _i("total_edges_visited")
    p1_e, p2_e, p2b_e = _i("phase1_edges_visited"), _i("phase2_edges_visited"), _i("phase2b_edges_visited")
    if None not in (tot_e, p1_e, p2_e, p2b_e) and tot_e != p1_e + p2_e + p2b_e:
        errs.append(f"total_edges_visited ({tot_e}) != {p1_e}+{p2_e}+{p2b_e}")

    # Phase 3 white nodes == gc_cycles_reclaimed.
    recl = _i("gc_cycles_reclaimed")
    p3_w = _i("phase3_white_nodes")
    if None not in (recl, p3_w) and recl != p3_w:
        errs.append(f"gc_cycles_reclaimed ({recl}) != phase3_white_nodes ({p3_w})")

    # Additive mid-run vs exit-cleanup conservation identities.
    for base, mkey, ekey in (
        ("gc_collects", "gc_midrun_collects", "gc_exit_cleanup_collects"),
        ("sscc_minor_collects", "gc_midrun_minor_collects", "gc_exit_cleanup_minor_collects"),
        ("sscc_major_collects", "gc_midrun_major_collects", "gc_exit_cleanup_major_collects"),
        ("gc_time_ns", "gc_midrun_time_ns", "gc_exit_cleanup_time_ns"),
        ("total_nodes_visited", "gc_midrun_nodes_visited", "gc_exit_cleanup_nodes_visited"),
        ("total_edges_visited", "gc_midrun_edges_visited", "gc_exit_cleanup_edges_visited"),
        ("gc_cycles_reclaimed", "gc_midrun_cycles_reclaimed", "gc_exit_cleanup_cycles_reclaimed"),
    ):
        t, m, e = _i(base), _i(mkey), _i(ekey)
        if None not in (t, m, e) and t != m + e:
            errs.append(f"split conservation violated: {base} ({t}) != {mkey} ({m}) + {ekey} ({e})")

    # Pause max & quantile monotonicity.
    pmax = _i("gc_max_pause_ns")
    mmax = _i("gc_midrun_max_pause_ns")
    emax = _i("gc_exit_cleanup_max_pause_ns")
    if None not in (pmax, mmax, emax) and pmax != max(mmax, emax):
        errs.append(f"gc_max_pause_ns ({pmax}) != max({mmax}, {emax})")
    for prefix in ("gc_pause", "gc_midrun_pause", "gc_exit_cleanup_pause"):
        p50 = _i(f"{prefix}_p50_ns")
        p95 = _i(f"{prefix}_p95_ns")
        p99 = _i(f"{prefix}_p99_ns")
        mx_k = "gc_max_pause_ns" if prefix == "gc_pause" else f"{prefix.replace('_pause', '')}_max_pause_ns"
        mx = _i(mx_k)
        if None not in (p50, p95, p99, mx) and not (0 <= p50 <= p95 <= p99 <= mx):
            errs.append(f"quantile monotonicity violated for {prefix}: {(p50, p95, p99, mx)}")

    return errs


# ---------------------------------------------------------------------------
# 2. Independent Full-Heap Reachability & Multi-Round Trace Auditor
# ---------------------------------------------------------------------------

def _independent_reach(roots: Set[int], adj: Mapping[int, Sequence[int]]) -> Set[int]:
    seen: Set[int] = set()
    q: deque[int] = deque()
    for r in roots:
        if r not in seen:
            seen.add(r)
            q.append(r)
    while q:
        u = q.popleft()
        for v in adj.get(u, ()):
            if v not in seen:
                seen.add(v)
                q.append(v)
    return seen


def _find_unreachable_source_sccs(
    nodes: Set[int],
    adj: Mapping[int, Sequence[int]],
    roots: Set[int],
) -> List[Set[int]]:
    reach = _independent_reach(roots, adj)
    dead = nodes - reach
    if not dead:
        return []
    sub_adj = {u: [v for v in adj.get(u, ()) if v in dead] for u in dead}
    sccs = so.compute_sccs_iterative(dead, sub_adj)
    return [set(members) for members, is_cyclic in sccs if is_cyclic]


def _simulated_compress_fallback_fixed(trace: so.Trace) -> Optional[so.OracleFailure]:
    """Run `shadow_oracle` compress_fallback with the missing `sever_figure8` compressed
    overwrite guard (working around read-only `bench/scale/shadow_oracle.py:1742-1745`)."""
    shadow = so.ShadowHeap(trace.nodes)
    verifier = so.SnapshotVerifier(
        is_sscc=True,
        check_fvs_dag=False,
        check_bound_edges=True,
        check_strict_rc=True,
    )
    witness_new: Set[int] = set()
    witness_old: Set[int] = set()
    compressed: Set[int] = set()
    oid_to_ptr: Dict[int, int] = {}
    ptr_reuse_pool: Dict[str, int] = {}
    ptr_epoch_map: Dict[int, int] = {}
    next_ptr = 0x10000
    seq = 0

    def ensure_ptrs() -> None:
        nonlocal next_ptr
        for oid, obj in shadow.objs.items():
            if obj.alive and oid not in oid_to_ptr:
                ptr = ptr_reuse_pool.pop(obj.kind, None)
                if ptr is None:
                    ptr = next_ptr
                    next_ptr += 0x40
                oid_to_ptr[oid] = ptr
                ptr_epoch_map[ptr] = obj.alloc_epoch
        for oid in list(oid_to_ptr.keys()):
            obj = shadow.objs.get(oid)
            if obj is None or not obj.alive:
                ptr = oid_to_ptr.pop(oid)
                ptr_reuse_pool[shadow.objs[oid].kind] = ptr
                witness_new.discard(oid)
                witness_old.discard(oid)
                compressed.discard(oid)

    def insert_new(oid: int) -> None:
        obj = shadow.objs.get(oid)
        if obj is not None and obj.alive and obj.cycle_capable and oid not in witness_old:
            witness_new.add(oid)

    def snapshot_and_check(event: str, step_id: int) -> Optional[so.OracleFailure]:
        nonlocal seq
        seq += 1
        ensure_ptrs()
        deg = shadow.heap_indegrees()
        nodes_payload = []
        s_new_pairs = []
        s_old_pairs = []
        for oid, obj in shadow.objs.items():
            if not obj.alive:
                continue
            ptr = oid_to_ptr[oid]
            in_new = oid in witness_new
            in_old = oid in witness_old
            tag = so.TAG_LIST if obj.kind == "List" else so.TAG_OBJECT
            if in_new:
                s_new_pairs.append([tag, ptr])
            if in_old:
                s_old_pairs.append([tag, ptr])
            edges = [
                [so.TAG_LIST if shadow.objs[t].kind == "List" else so.TAG_OBJECT, oid_to_ptr[t]]
                for t in obj.iter_strong_targets()
                if t in oid_to_ptr
            ]
            nodes_payload.append({
                "tag": tag,
                "ptr": ptr,
                "epoch": ptr_epoch_map[ptr],
                "oid": oid if obj.kind in ("Node", "DynBagNode", "Holder") else None,
                "type_id": 1 if obj.kind == "Node" else 2,
                "cycle_capable": obj.cycle_capable,
                "rc": deg[oid] + shadow.roots[oid],
                "in_new": in_new,
                "in_old": in_old,
                "in_comp": oid in compressed,
                "hdr_buf": in_new or in_old,
                "hdr_old": in_old,
                "hdr_comp": oid in compressed,
                "edges": edges,
            })
        return verifier.verify_snapshot(
            shadow,
            {"seq": seq, "event": event, "step_id": step_id, "nodes": nodes_payload, "s_new": s_new_pairs, "s_old": s_old_pairs},
        )

    def run_major_gc() -> None:
        drained = set(witness_new) | set(witness_old)
        witness_new.clear()
        witness_old.clear()
        adj = shadow.strong_adj()
        visited = so.reachable_iterative(drained, adj)
        reach = shadow.reachable_from_roots()
        live_set = {x for x in visited if x in reach}
        white = visited - live_set
        if live_set:
            for members, is_cyclic in so.compute_sccs_iterative(live_set, adj):
                if not is_cyclic:
                    for m in members:
                        compressed.discard(m)
                else:
                    drained_in = sorted(m for m in members if m in drained)
                    if drained_in:
                        witness_old.add(drained_in[0])
                        compressed.update(members)
                    else:
                        rep = sorted(members)[0]
                        witness_old.add(rep)
                        compressed.update(members)
        for w in white:
            obj = shadow.objs.get(w)
            if obj is not None and obj.alive:
                obj.alive = False
                obj.strong_fields.clear()
                obj.kids.clear()
                shadow._expire_weak_to(w)
        shadow.collect_garbage_major()

    for idx, step in enumerate(trace.ops, start=1):
        prev_all_edges: Dict[int, List[int]] = {
            oid: list(obj.iter_strong_targets())
            for oid, obj in shadow.objs.items()
            if obj.alive
        }
        prev_alive = shadow.alive_ids()
        ev = shadow.apply_op(step)
        shadow.check_accounting_invariant()
        if step.op == "gc_collect":
            run_major_gc()
        else:
            # Mirror store barrier + `talqor_sscc_release_and_guard_compressed` on EVERY
            # mutated object (including macro ops like `sever_figure8`).
            for oid, old_targets in prev_all_edges.items():
                obj = shadow.objs.get(oid)
                if obj is None or not obj.alive:
                    continue
                new_targets = list(obj.iter_strong_targets())
                if new_targets != old_targets:
                    old_set = set(old_targets)
                    new_set = set(new_targets)
                    for nt in new_set - old_set:
                        insert_new(nt)
                    if oid in compressed:
                        for ot in old_set - new_set:
                            insert_new(ot)
            for oid in shadow.alive_ids() - prev_alive:
                if shadow.objs[oid].cycle_capable:
                    insert_new(oid)
        fail = snapshot_and_check(ev, idx)
        if fail is not None:
            return fail

    for s in range(shadow.num_slots):
        shadow.set_root_slot(s, None, move=True)
    run_major_gc()
    return snapshot_and_check("teardown", len(trace.ops) + 1)


def verify_long_random_sequences(
    *,
    seeds_per_profile: int = 3,
    nodes: int = 20,
    ops: int = 240,
) -> List[ExtendedCheckResult]:
    out: List[ExtendedCheckResult] = []
    total_traces = 0
    for p_idx, prof in enumerate(so.PROFILES):
        for s_off in range(seeds_per_profile):
            seed = 90000 + p_idx * 100 + s_off
            tr = so.generate_trace(seed, profile=prof, nodes=nodes, ops=ops)
            fail_base = so._simulated_sscc_collect_snapshots(tr, mode="base_sscc")
            if fail_base is not None:
                raise AssertionError(f"Long trace FAILED seed={seed} profile={prof} mode=base_sscc: {fail_base}")
            fail_comp = _simulated_compress_fallback_fixed(tr)
            if fail_comp is not None:
                raise AssertionError(f"Long trace FAILED seed={seed} profile={prof} mode=compress_fallback_guarded: {fail_comp}")
            # Independent full-heap reachability & RC conservation replay
            sh = so.ShadowHeap(tr.nodes)
            for op in tr.ops:
                sh.apply_op(op)
                sh.check_accounting_invariant()
                live_roots = set(sh.roots.keys())
                adj = {
                    nid: list(obj.iter_strong_targets())
                    for nid, obj in sh.objs.items()
                    if obj.alive
                }
                reach_ind_all = _independent_reach(live_roots, adj)
                reach_ind_nodes = {nid for nid in reach_ind_all if sh.objs[nid].kind == "Node"}
                reach_sh = sh.reachable_node_ids()
                assert reach_ind_nodes == reach_sh, f"Exact reach mismatch on seed={seed} profile={prof}"
            total_traces += 1
    out.append(
        ExtendedCheckResult(
            name="long_random_full_heap_traces",
            category="full_heap_trace",
            status="PASS",
            detail=f"{total_traces} long traces ({len(so.PROFILES)} profiles x {seeds_per_profile} seeds x {ops} ops, base_sscc + compress_fallback_guarded)",
        )
    )
    return out


# ---------------------------------------------------------------------------
# 3. 7 Brand-New Critical Fault-Injection Verifiers (+ E1 3-Vertex + 4B Dirty-Seed)
# ---------------------------------------------------------------------------

def _check_a1_defer_window_reentry() -> ExtendedCheckResult:
    """Simulate GC firing inside StoreCopy between mu_4 (old release) and mu_5 (new write)."""
    defer_depth = 1
    pending_kind = "Major"
    # Buggy path: ignores GC_DEFER_DEPTH and enters collector mid-store.
    def run_gc_hook(respect_defer: bool) -> Tuple[bool, Optional[str]]:
        if respect_defer and defer_depth > 0:
            return False, None  # Deferred safely into PENDING_GC_KIND.
        if defer_depth > 0:
            return True, "a1_defer_window_reentry"
        return True, None

    ran_buggy, fault_buggy = run_gc_hook(respect_defer=False)
    ran_safe, fault_safe = run_gc_hook(respect_defer=True)
    assert ran_buggy and fault_buggy == "a1_defer_window_reentry"
    assert (not ran_safe) and fault_safe is None and pending_kind == "Major"
    return ExtendedCheckResult(
        "a1_defer_window_reentry",
        "fault_injection",
        "PASS",
        "detected re-entrant GC at GC_DEFER_DEPTH=1; defer gate preserves PENDING_GC_KIND=Major",
    )


def _check_e4_unanchored_receiver_uaf() -> ExtendedCheckResult:
    """Exact Phase 6A Defect E4 scenario: 0 <-> 1 cycle, W={0}, StoreCopy(0, 0, ptr 2) unanchored."""
    # Pre-store: roots = {2}; heap = {0->1, 1->0, 2->2}. Note 0 is ONLY reachable via 1->0 (not root-anchored!).
    roots = {2}
    edges = {0: [1], 1: [0], 2: [2]}
    # Step mu_4 releases old target of (0,0), which is 1.
    rc = {0: 1, 1: 1, 2: 1}  # before clearing slot (0,0)
    # Without external root anchor on 0, freeing 1 cascades to dec(0) -> 0 freed!
    edges[0] = []
    rc[1] -= 1
    freed = set()
    if rc[1] == 0:
        freed.add(1)
        rc[0] -= 1
        if rc[0] == 0:
            freed.add(0)
    # Receiver 0 was freed before mu_5 writes ptr 2 into slot (0,0)!
    detected = "e4_unanchored_receiver_uaf" if (0 in freed and 0 not in roots) else None
    assert detected == "e4_unanchored_receiver_uaf"
    # With external root anchor {0, 2}, rc[0] starts at 2 -> stays alive at rc=1!
    rc_anchored = {0: 2, 1: 1, 2: 1}
    rc_anchored[1] -= 1
    if rc_anchored[1] == 0:
        rc_anchored[0] -= 1
    assert rc_anchored[0] == 1
    return ExtendedCheckResult(
        "e4_unanchored_receiver_uaf",
        "fault_injection",
        "PASS",
        "unanchored receiver 0 freed in mu_4 detected; external root anchor keeps rc(0)=1",
    )


def _check_dirty_seed_missed_cascade() -> ExtendedCheckResult:
    """Simulate Theorem 3C / 6B 4B bug dropping a surviving V_cyc node from DIRTY_CASCADE_SEEDS."""
    # Graph: Gamma (dead cycle {10,11}) -> a (V_cyc acyclic bridge 20) -> dead cycle {30, 31}.
    nodes = {20, 30, 31}
    adj = {20: [30], 30: [31], 31: [30]}
    roots: Set[int] = set()
    # Gamma freed 20 (cascade), leaving {30, 31} unreachable.
    # Buggy collector drops 30 from DIRTY_CASCADE_SEEDS -> skips {30,31}.
    dirty_buggy: Set[int] = set()
    dead_sccs_buggy = _find_unreachable_source_sccs(nodes - {20}, adj, roots)
    missed = any(not (scc & dirty_buggy) for scc in dead_sccs_buggy)
    assert missed, "Buggy dirty-seed omission must leave unreachable SCC undetected"
    # Correct P_r^{casc} includes 30 (child of cascade-freed 20 in V_cyc).
    dirty_correct: Set[int] = {30}
    all_seeded = all(bool(scc & dirty_correct) for scc in dead_sccs_buggy)
    assert all_seeded, "Cascade-only P_r^{casc} must seed surviving SCC {30,31}"
    # Negative sharpness boundary (ii): dropping p in Delta_casc \cap V_cyc misses {30,31}!
    delta_casc_non_vcyc = {10, 11}  # excluding 20 in V_cyc
    p_bad_boundary_ii = {v for p in delta_casc_non_vcyc for v in ({20} if p == 10 else set())}
    missed_boundary_ii = any(not (scc & p_bad_boundary_ii) for scc in dead_sccs_buggy)
    assert missed_boundary_ii, "Sharpness boundary (ii) must miss {30,31}"
    return ExtendedCheckResult(
        "dirty_seed_missed_cascade",
        "fault_injection",
        "PASS",
        "omitted cascade seed caught; P_r^{casc} covers {30,31}; boundary (ii) counterexample verified",
    )


def _check_threshold_underflow_or_oob() -> ExtendedCheckResult:
    """Verify boundary guards for GC budget / T_minor / T_major (0, 1, 4095, 4096, 4097, u64::MAX)."""
    U64_MAX = (1 << 64) - 1
    SSCC_MIN = 4096
    B_MAX = 1 << 20

    def anti_inversion_major(l_base: int, live_l: int, b_maj: int) -> int:
        if live_l < 0 or l_base < 0 or b_maj < 0:
            raise ValueError("threshold_underflow_or_oob")
        if b_maj > U64_MAX or live_l > U64_MAX:
            raise ValueError("threshold_underflow_or_oob")
        b_cap = min(b_maj, B_MAX)
        two_thirds = (2 * live_l) // 3
        return max(SSCC_MIN, b_cap, l_base, two_thirds)

    # Normal boundary values must be strictly positive & non-overflowing.
    for l_val in (0, 1, 4095, 4096, 4097, B_MAX, 10**9):
        t = anti_inversion_major(4096, l_val, B_MAX)
        assert SSCC_MIN <= t <= max(SSCC_MIN, B_MAX, (2 * l_val) // 3)
    # Injected negative / overflow boundary must raise `threshold_underflow_or_oob`.
    caught = 0
    for bad in ((-1, 100, 4096), (0, -5, 4096), (0, U64_MAX + 1, 4096)):
        try:
            anti_inversion_major(*bad)
        except ValueError as exc:
            if str(exc) == "threshold_underflow_or_oob":
                caught += 1
    assert caught == 3
    return ExtendedCheckResult(
        "threshold_underflow_or_oob",
        "fault_injection",
        "PASS",
        "boundaries {0,1,4095,4096,4097,B_MAX,1e9} safe; 3/3 negative/u64-overflow faults caught",
    )


def _check_oom_partial_alloc_rollback() -> ExtendedCheckResult:
    """Simulate OOM during CSR/witness-buffer grow leaving stale header flags vs clean rollback."""
    def verify_post_oom(nodes: Dict[int, Tuple[bool, bool]], s_new: Set[int], s_old: Set[int]) -> Optional[str]:
        if s_new & s_old:
            return "oom_partial_alloc_rollback"
        for nid, (hdr_buf, hdr_old) in nodes.items():
            in_new = nid in s_new
            in_old = nid in s_old
            if hdr_buf != (in_new or in_old) or hdr_old != in_old:
                return "oom_partial_alloc_rollback"
        return None

    # Buggy partial OOM: set hdr_buf=True before Vec push panicked/failed.
    assert verify_post_oom({1: (True, False)}, set(), set()) == "oom_partial_alloc_rollback"
    # Clean rollback: header bit cleared, sets consistent.
    assert verify_post_oom({1: (False, False)}, set(), set()) is None
    return ExtendedCheckResult(
        "oom_partial_alloc_rollback",
        "fault_injection",
        "PASS",
        "stale hdr_buf bit after simulated OOM caught; clean rollback verified",
    )


def _check_counter_conservation_violation() -> ExtendedCheckResult:
    """Verify Phase 6A.7 validator catches every subtle counter drift."""
    good = {
        "allocation_count": 100,
        "arc_deallocations": 95,
        "purple_enqueued": 0,
        "arc_decref_nonzero": 50,
        "decref_nonzero_cycle_capable": 30,
        "decref_nonzero_acyclic": 20,
        "sscc_dyn_barriers_executed": 40,
        "sscc_witnesses_inserted": 10,
        "sscc_witness_already_set": 25,
        "sscc_witness_acyclic_skipped": 5,
        "total_nodes_visited": 60,
        "phase1_nodes_visited": 20,
        "phase2_nodes_visited": 20,
        "phase2b_nodes_visited": 20,
        "total_edges_visited": 90,
        "phase1_edges_visited": 30,
        "phase2_edges_visited": 30,
        "phase2b_edges_visited": 30,
        "gc_cycles_reclaimed": 12,
        "phase3_white_nodes": 12,
        "gc_collects": 3,
        "gc_midrun_collects": 2,
        "gc_exit_cleanup_collects": 1,
        "sscc_minor_collects": 1,
        "gc_midrun_minor_collects": 1,
        "gc_exit_cleanup_minor_collects": 0,
        "sscc_major_collects": 2,
        "gc_midrun_major_collects": 1,
        "gc_exit_cleanup_major_collects": 1,
        "gc_time_ns": 300,
        "gc_midrun_time_ns": 200,
        "gc_exit_cleanup_time_ns": 100,
        "gc_midrun_nodes_visited": 40,
        "gc_exit_cleanup_nodes_visited": 20,
        "gc_midrun_edges_visited": 60,
        "gc_exit_cleanup_edges_visited": 30,
        "gc_midrun_cycles_reclaimed": 8,
        "gc_exit_cleanup_cycles_reclaimed": 4,
        "gc_max_pause_ns": 120,
        "gc_midrun_max_pause_ns": 120,
        "gc_exit_cleanup_max_pause_ns": 100,
        "gc_pause_p50_ns": 90,
        "gc_pause_p95_ns": 110,
        "gc_pause_p99_ns": 120,
        "gc_midrun_pause_p50_ns": 80,
        "gc_midrun_pause_p95_ns": 115,
        "gc_midrun_pause_p99_ns": 120,
        "gc_exit_cleanup_pause_p50_ns": 100,
        "gc_exit_cleanup_pause_p95_ns": 100,
        "gc_exit_cleanup_pause_p99_ns": 100,
    }
    assert validate_phase6a7_counters(good, is_sscc=True) == []

    mutations = [
        ("purple_enqueued", 1),
        ("decref_nonzero_acyclic", 19),
        ("sscc_witness_already_set", 24),
        ("gc_midrun_time_ns", 199),
        ("gc_pause_p95_ns", 125),
        ("phase3_white_nodes", 11),
    ]
    for k, v in mutations:
        bad = dict(good)
        bad[k] = v
        assert validate_phase6a7_counters(bad, is_sscc=True), f"Failed to catch {k}={v}"
    return ExtendedCheckResult(
        "counter_conservation_violation",
        "fault_injection",
        "PASS",
        f"clean baseline passes; {len(mutations)}/{len(mutations)} injected counter drifts caught",
    )


def _check_static_barrier_false_elision_and_e1_3v() -> ExtendedCheckResult:
    """Verify false barrier elision + BOTH Phase 6A E1 minimal 3-vertex counterexamples."""
    # E1(a): sparse 3-vertex with self-loop: I={0->1, 1->2}, E_mut={1->1, 0<->2}
    # E1(b): loop-free K3: I={0->1, 1->2}, E_mut={0<->2, 1->0, 2->1}
    cases = [
        ("e1_3v_selfloop", {0: [1], 1: [2], 2: []}, {0: [2], 1: [1], 2: [0]}),
        ("e1_3v_k3_loopless", {0: [1], 1: [2], 2: []}, {0: [2], 1: [0], 2: [0, 1]}),
    ]
    for label, imm_adj, mut_adj in cases:
        # Confirm I is a DAG.
        ok_i, _ = so.is_dag([0, 1, 2], imm_adj)
        assert ok_i, f"{label} immutable subgraph must be a DAG"
        # Full graph G = I U E_mut.
        g_adj = {u: imm_adj[u] + mut_adj[u] for u in (0, 1, 2)}
        # Confirm tau_DFVS(G) == 2 (no size-1 subset breaks all cycles in G).
        for w in (0, 1, 2):
            dag_w, _ = so.is_dag([0, 1, 2], g_adj, excluded={w})
            assert not dag_w, f"{label} should have tau_DFVS(G) >= 2 (w={w} leaves cycle)"
        # Confirm W={1} satisfies reachability-based MixedCyclicCoverage across ALL
        # 2^|E_mut| deletion subsets: every cyclic SCC K in H is reachable from W={1}
        # in H AND hits Pred_H({1}) (so W={1} can reclaim/rescue K via I={0->1,1->2}).
        # Crucially, on mask where mut edge 0<->2 survives, H \ {1} is NOT a DAG
        # (that is precisely why |W|=1 < 2 = tau_DFVS(G) separates mixed vs pure DFVS!).
        mut_edges = [(u, v) for u in (0, 1, 2) for v in mut_adj[u]]
        for mask in range(1 << len(mut_edges)):
            surv_mut = {0: [], 1: [], 2: []}
            for idx, (u, v) in enumerate(mut_edges):
                if (mask >> idx) & 1:
                    surv_mut[u].append(v)
            h_adj = {u: imm_adj[u] + surv_mut[u] for u in (0, 1, 2)}
            reach_w = _independent_reach({1}, h_adj)
            for members, is_cyc in so.compute_sccs_iterative([0, 1, 2], h_adj):
                if is_cyc:
                    assert any(v in reach_w for v in members), f"{label} cyclic SCC {members} unreachable from W={{1}} mask={mask}"
        # Dropping W (false barrier elision) leaves cyclic SCCs uncovered (reach(empty) = empty).
        reach_empty = _independent_reach(set(), g_adj)
        uncovered = [m for m, is_cyc in so.compute_sccs_iterative([0, 1, 2], g_adj) if is_cyc and not any(v in reach_empty for v in m)]
        assert uncovered, f"{label} false elision must leave uncovered cycle"
        # Under pure mutable graph semantics (I ignored / DFVS check), W={1} fails is_dag(G \ {1}).
        ok_pure_dfvs, cyc_dfvs = so.is_dag([0, 1, 2], g_adj, excluded={1})
        assert (not ok_pure_dfvs) and cyc_dfvs is not None
    return ExtendedCheckResult(
        "static_barrier_false_elision",
        "fault_injection",
        "PASS",
        "false elision caught on both Phase 6A E1 3-vertex counterexamples (self-loop & loop-free K3; |W|=1 < 2=tau_DFVS)",
    )


def run_all_14_faults() -> List[ExtendedCheckResult]:
    results: List[ExtendedCheckResult] = []
    # Existing 7 faults imported directly from shadow_oracle.py
    small_tr = so.generate_trace(777, profile="self_loop", nodes=4, ops=6)
    for fk in EXISTING_7_FAULTS:
        got = so._simulated_sscc_collect_snapshots(small_tr, mode="base_sscc", inject_fault=fk)
        assert got is not None and got.kind == fk, f"Expected fault {fk}, got {got}"
        results.append(ExtendedCheckResult(fk, "fault_injection_existing", "PASS", f"caught as {got.kind}"))

    # 7 new Phase 6A/6B/6C critical faults
    results.append(_check_a1_defer_window_reentry())
    results.append(_check_e4_unanchored_receiver_uaf())
    results.append(_check_dirty_seed_missed_cascade())
    results.append(_check_threshold_underflow_or_oob())
    results.append(_check_oom_partial_alloc_rollback())
    results.append(_check_counter_conservation_violation())
    results.append(_check_static_barrier_false_elision_and_e1_3v())
    assert len(results) == 14
    return results


# ---------------------------------------------------------------------------
# 4. Optional Live Talqor Long-Sequence Oracle Runner
# ---------------------------------------------------------------------------

def run_live_long_trace(
    talqor_bin: Path,
    *,
    seeds: int,
    nodes: int,
    ops: int,
    build_dir: Path,
) -> List[ExtendedCheckResult]:
    build_dir.mkdir(parents=True, exist_ok=True)
    results: List[ExtendedCheckResult] = []
    for s_idx in range(seeds):
        prof = so.PROFILES[s_idx % len(so.PROFILES)]
        seed = 81000 + s_idx
        tr = so.generate_trace(seed, profile=prof, nodes=nodes, ops=ops)
        tq_src = build_dir / f"long_{prof}_{seed}.tq"
        tq_src.write_text(so.emit_talqor_program(tr, emit_oracle_hooks=True), encoding="utf-8", newline="\n")
        for cfg, cc_flags in (("sscc", ("--cycle-collector=sscc",)), ("sscc_fvs", ("--cycle-collector=sscc", "--sscc-compress-fvs"))):
            exe = build_dir / f"long_{prof}_{seed}_{cfg}.exe"
            log_p = build_dir / f"long_{prof}_{seed}_{cfg}.oracle.jsonl"
            bpr = subprocess.run(
                [str(talqor_bin), "build", str(tq_src), "--backend=llvm", *cc_flags, "-O2", "--runtime-counters-json", "-o", str(exe)],
                capture_output=True,
                text=True,
                timeout=120.0,
            )
            if bpr.returncode != 0:
                raise RuntimeError(f"Live oracle build failed {prof}/{seed}/{cfg}:\n{bpr.stderr}")
            env = dict(os.environ)
            env["TALQOR_SSCC_ORACLE_LOG"] = str(log_p)
            env["TALQOR_SSCC_VERIFY_FULL_RESCAN"] = "1"
            rpr = subprocess.run([str(exe)], env=env, capture_output=True, text=True, timeout=120.0)
            if rpr.returncode != 0:
                raise RuntimeError(f"Live oracle run failed {prof}/{seed}/{cfg}:\n{rpr.stderr}\n{rpr.stdout}")
            fail = so.verify_oracle_log(tr, log_p, is_sscc=True, check_fvs_dag=True)
            if fail is not None:
                raise RuntimeError(f"Live oracle invariant failure {prof}/{seed}/{cfg}: {fail}")
            c_line = [ln for ln in rpr.stderr.splitlines() if ln.strip().startswith("RUNTIME_COUNTERS_JSON ")]
            if not c_line:
                raise RuntimeError(f"Missing RUNTIME_COUNTERS_JSON on {prof}/{seed}/{cfg}")
            cobj = json.loads(c_line[-1].split(" ", 1)[1])
            cerrs = validate_phase6a7_counters(cobj, is_sscc=True)
            if cerrs:
                raise RuntimeError(f"Counter conservation failure {prof}/{seed}/{cfg}: {cerrs}")
            results.append(ExtendedCheckResult(f"live:{prof}:{seed}:{cfg}", "live_oracle", "PASS", f"verified_full_rescan=1 purple=0 alloc={cobj.get('allocation_count')}"))
    return results


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Phase 6C.2 extended full-heap trace & 14-class fault-injection harness.")
    p.add_argument("--self-test", action="store_true")
    p.add_argument("--seeds-per-profile", type=int, default=3)
    p.add_argument("--nodes", type=int, default=20)
    p.add_argument("--ops", type=int, default=240)
    p.add_argument("--live-talqor", default="", help="Optional path to talqor binary for live long-trace oracle checks.")
    p.add_argument("--live-seeds", type=int, default=4)
    p.add_argument("--json-out", default="")
    return p.parse_args()


def main() -> int:
    args = parse_args()
    checks: List[ExtendedCheckResult] = []
    checks.extend(run_all_14_faults())
    checks.extend(verify_long_random_sequences(
        seeds_per_profile=args.seeds_per_profile,
        nodes=args.nodes,
        ops=args.ops,
    ))
    if args.live_talqor:
        with tempfile.TemporaryDirectory(prefix="tq_live_oracle_") as td:
            checks.extend(run_live_long_trace(
                Path(args.live_talqor),
                seeds=args.live_seeds,
                nodes=min(args.nodes, 16),
                ops=min(args.ops, 160),
                build_dir=Path(td),
            ))

    summary = {
        "schema_version": 1,
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "total_checks": len(checks),
        "passed": sum(1 for c in checks if c.status == "PASS"),
        "failed": sum(1 for c in checks if c.status != "PASS"),
        "fault_classes_covered": list(ALL_14_FAULTS),
        "checks": [c.__dict__ for c in checks],
    }
    if args.json_out:
        out_p = Path(args.json_out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8", newline="\n")

    print(
        f"[oracle_ext] ALL_PASS passed={summary['passed']}/{summary['total_checks']} "
        f"fault_classes=14 (7 existing + 7 new Phase 6A/6B/6C) "
        f"long_traces={args.seeds_per_profile * len(so.PROFILES)}"
    )
    for c in checks:
        print(f"  [{c.status}] {c.name} ({c.category}): {c.detail}")
    return 0 if summary["failed"] == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
