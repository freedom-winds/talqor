#!/usr/bin/env python3
"""Phase 6C Direction 2 — Complete 4x2 Unified Memory-Budget & Anti-Inversion Schedule Matrix Runner.

Implements the complete Phase 6C Milestone 6C.1 scheduling evaluation matrix from
`docs/v18/AI_BETTER_PLAN.md` (Direction ②) and
`docs/research/2026-12-20-phase6c-schedule/01_direction2_rust_cli_spec.md`:

  Rows (4 Collector Algorithm Families):
    1. `br`                  — Bacon-Rajan (CSR)
    2. `sscc_base_dirty`     — SSCC Base + 2-Tier Dirty-Seed CSR (Theorem 3C)
    3. `sscc_fvs_dirty`      — SSCC Major-GC DFS-FVS (`--sscc-compress-fvs`) + 2-Tier Dirty-Seed CSR
    4. `sscc_base_fulldrain` — SSCC Base + Naive Full-Drain CSR (`--sscc-cascade=full-drain`, Thm 3A)

  Columns (2 Primary Trigger / Scheduling Policies + Optional Legacy Coupled Anchor):
    1. `unified_fixed_budget` — Symmetric `--gc-budget-bytes=<B>` (or `--gc-budget-objects=<N>`)
                                across all 4 rows, suppressing collector-specific heuristics so every
                                collector collects at identical `alloc_idx` with identical floating-
                                garbage headroom.
    2. `collector_adaptive`   — `br-adaptive` for BR; `anti-inversion` (`T_major_AI` + bounded
                                `minor_backoff` + `W`-nonempty liveness backstop) for all 3 SSCC rows.
    [Optional anchor: `legacy_coupled_ref` — Phase 5B coupled `2*|S_old|` default for before/after delta.]

Scientific & Reporting Guarantees:
  - Strictly separates uninstrumented paired multi-process wall-time binaries (`n_pairs >= 10`,
    Phase 6C target `n_pairs = 30`, 95% BCa + log-t CIs) from separate `--runtime-counters-json`
    + `TALQOR_GC_ROUND_LOG` diagnostic binaries.
  - Reports **Mid-Run Automatic Collection Cost** (wall time, scanned `|V|+|E|`, pause quantiles
    P50/P95/P99/Max, mid-run reclaimed nodes/bytes/share, Peak RSS) **strictly separated** from
    **Final Exit / End-of-Episode Cleanup Cost**.
  - Verifies 4-way `alloc_idx` and mid-run reclaimed-byte alignment on `unified_fixed_budget`
    and zero DFS-FVS compression inversion (`k_major^FVS == k_major^Base`) on `collector_adaptive`.
"""
from __future__ import annotations

import argparse
import json
import math
import os
import platform
import re
import statistics
import sys
import tempfile
import time
import types
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

SCALE_DIR = Path(__file__).resolve().parent
BENCH_DIR = SCALE_DIR.parent
REPO_ROOT = BENCH_DIR.parent
AWFY_DIR = BENCH_DIR / "awfy"
REAL_APP_DIR = BENCH_DIR / "real_app"
EXT_APP_DIR = BENCH_DIR / "real_app_external"

for _p in (str(BENCH_DIR), str(SCALE_DIR), str(AWFY_DIR), str(REAL_APP_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

if "tokens" not in sys.modules:
    try:
        import tiktoken  # noqa: F401
    except ModuleNotFoundError:
        _tok_stub = types.ModuleType("tokens")
        _tok_stub.compute_token_report = None  # type: ignore[attr-defined]
        _tok_stub.geomean = None  # type: ignore[attr-defined]
        _tok_stub.render_markdown_table = None  # type: ignore[attr-defined]
        sys.modules["tokens"] = _tok_stub

import stats_paired_ci as spci  # noqa: E402
from check_counters import parse_counters_output  # noqa: E402
from run_awfy import (  # noqa: E402
    DEFAULT_LLVM_BIN_DIR,
    DEFAULT_TALQOR_BIN,
    DEFAULT_VCVARS,
    has_thinlto_runtime,
    load_msvc_llvm_env,
    query_version,
)
from run_scale import (  # noqa: E402
    PHASE_RE as SCALE_PHASE_RE,
    RESULT_VERIFIED_RE as SCALE_VERIFIED_RE,
    parse_scale_output,
)
import win_proc  # noqa: E402

RESULTS_DIR = SCALE_DIR / "results"
BUILD_DIR = SCALE_DIR / "build" / "phase6c_4x2_matrix"
CHECKSUM_RE = re.compile(r"^CHECKSUM\s+([0-9]+)\s*$")
STATS_RE = re.compile(r"^STATS\s+([0-9 ]+)\s*$")


# ---------------------------------------------------------------------------
# Workload & 4x2 Matrix Specifications
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class MatrixWorkloadSpec:
    workload_id: str
    name: str
    kind: str  # "scale" | "real_app" | "external"
    provenance: str
    category: str  # "acyclic" | "cyclic"
    source_path: Path
    full_args: Tuple[int, ...]
    quick_args: Tuple[int, ...]
    budget_bytes_full: int
    budget_bytes_quick: int
    budget_objects_full: int
    budget_objects_quick: int


MATRIX_WORKLOADS: Tuple[MatrixWorkloadSpec, ...] = (
    MatrixWorkloadSpec(
        workload_id="cyclic_mixed_graph",
        name="CyclicMixedGraph",
        kind="scale",
        provenance="synthetic_scale",
        category="cyclic",
        source_path=SCALE_DIR / "talqor" / "cyclic_mixed_graph.tq",
        full_args=(200_000, 5),
        quick_args=(50_000, 5),
        budget_bytes_full=2 * 1024 * 1024,
        budget_bytes_quick=512 * 1024,
        budget_objects_full=45_000,
        budget_objects_quick=12_000,
    ),
    MatrixWorkloadSpec(
        workload_id="cyclic_figure8_split",
        name="CyclicFigure8Split",
        kind="scale",
        provenance="synthetic_scale",
        category="cyclic",
        source_path=SCALE_DIR / "talqor" / "cyclic_figure8_split.tq",
        full_args=(100_000, 3),
        quick_args=(10_000, 3),
        budget_bytes_full=1 * 1024 * 1024,
        budget_bytes_quick=128 * 1024,
        budget_objects_full=25_000,
        budget_objects_quick=3_000,
    ),
    MatrixWorkloadSpec(
        workload_id="ir_opt_engine",
        name="ir_opt_engine (in-house)",
        kind="real_app",
        provenance="in_house_real_app",
        category="cyclic",
        source_path=REAL_APP_DIR / "ir_opt_engine.tq",
        full_args=(50_000, 50, 50, 3),
        quick_args=(10_000, 50, 50, 4),
        budget_bytes_full=16 * 1024 * 1024,
        budget_bytes_quick=4 * 1024 * 1024,
        budget_objects_full=150_000,
        budget_objects_quick=35_000,
    ),
    MatrixWorkloadSpec(
        workload_id="acyclic_llist",
        name="AcyclicLList",
        kind="scale",
        provenance="synthetic_scale",
        category="acyclic",
        source_path=SCALE_DIR / "talqor" / "acyclic_llist.tq",
        full_args=(100_000, 4),
        quick_args=(10_000, 4),
        budget_bytes_full=2 * 1024 * 1024,
        budget_bytes_quick=256 * 1024,
        budget_objects_full=50_000,
        budget_objects_quick=5_000,
    ),
    MatrixWorkloadSpec(
        workload_id="acyclic_rbtree",
        name="AcyclicRBTree",
        kind="scale",
        provenance="synthetic_scale",
        category="acyclic",
        source_path=SCALE_DIR / "talqor" / "acyclic_rbtree.tq",
        full_args=(500_000, 2),
        quick_args=(50_000, 2),
        budget_bytes_full=8 * 1024 * 1024,
        budget_bytes_quick=1 * 1024 * 1024,
        budget_objects_full=125_000,
        budget_objects_quick=15_000,
    ),
    MatrixWorkloadSpec(
        workload_id="quad_edge_delaunay",
        name="quad_edge_delaunay (external)",
        kind="external",
        provenance="external_fixed_input",
        category="cyclic",
        source_path=EXT_APP_DIR / "quad_edge_delaunay.tq",
        full_args=(1500, 500, 50, 6),
        quick_args=(600, 250, 50, 6),
        budget_bytes_full=4 * 1024 * 1024,
        budget_bytes_quick=1 * 1024 * 1024,
        budget_objects_full=40_000,
        budget_objects_quick=12_000,
    ),
)

WORKLOAD_BY_ID: Dict[str, MatrixWorkloadSpec] = {w.workload_id: w for w in MATRIX_WORKLOADS}


@dataclass(frozen=True)
class MatrixCellSpec:
    cell_id: str
    row_id: str
    row_label: str
    col_id: str
    col_label: str
    binary_key: str
    build_flags: Tuple[str, ...]
    env_overrides: Tuple[Tuple[str, str], ...]
    uses_unified_budget: bool
    is_sscc: bool = True


PRIMARY_4X2_CELLS: Tuple[MatrixCellSpec, ...] = (
    # Column 1: Unified Fixed Memory Budget
    MatrixCellSpec(
        cell_id="br__unified_budget",
        row_id="br",
        row_label="Bacon-Rajan (CSR)",
        col_id="unified_fixed_budget",
        col_label="Unified Fixed Memory Budget",
        binary_key="br_adaptive",
        build_flags=("--cycle-collector=br-adaptive", "--sscc-adj=csr"),
        env_overrides=(),
        uses_unified_budget=True,
        is_sscc=False,
    ),
    MatrixCellSpec(
        cell_id="sscc_base_dirty__unified_budget",
        row_id="sscc_base_dirty",
        row_label="SSCC Base + Dirty-Seed (Thm 3C)",
        col_id="unified_fixed_budget",
        col_label="Unified Fixed Memory Budget",
        binary_key="sscc_base",
        build_flags=("--cycle-collector=sscc", "--sscc-adj=csr", "--sscc-elision=full"),
        env_overrides=(
            ("TALQOR_SSCC_CASCADE", "dirty-seed"),
            ("TALQOR_SSCC_MAJOR_BUDGET_MODE", "coupled"),
            ("TALQOR_SSCC_MINOR_BACKOFF", "0"),
        ),
        uses_unified_budget=True,
        is_sscc=True,
    ),
    MatrixCellSpec(
        cell_id="sscc_fvs_dirty__unified_budget",
        row_id="sscc_fvs_dirty",
        row_label="SSCC DFS-FVS + Dirty-Seed",
        col_id="unified_fixed_budget",
        col_label="Unified Fixed Memory Budget",
        binary_key="sscc_fvs",
        build_flags=(
            "--cycle-collector=sscc",
            "--sscc-adj=csr",
            "--sscc-elision=full",
            "--sscc-compress-fvs",
        ),
        env_overrides=(
            ("TALQOR_SSCC_CASCADE", "dirty-seed"),
            ("TALQOR_SSCC_MAJOR_BUDGET_MODE", "coupled"),
            ("TALQOR_SSCC_MINOR_BACKOFF", "0"),
        ),
        uses_unified_budget=True,
        is_sscc=True,
    ),
    MatrixCellSpec(
        cell_id="sscc_base_fulldrain__unified_budget",
        row_id="sscc_base_fulldrain",
        row_label="SSCC Base + Naive Full-Drain (Thm 3A)",
        col_id="unified_fixed_budget",
        col_label="Unified Fixed Memory Budget",
        binary_key="sscc_base",
        build_flags=("--cycle-collector=sscc", "--sscc-adj=csr", "--sscc-elision=full"),
        env_overrides=(
            ("TALQOR_SSCC_CASCADE", "full-drain"),
            ("TALQOR_SSCC_MAJOR_BUDGET_MODE", "coupled"),
            ("TALQOR_SSCC_MINOR_BACKOFF", "0"),
        ),
        uses_unified_budget=True,
        is_sscc=True,
    ),
    # Column 2: Collector-Adaptive Schedule (BR adaptive vs SSCC Anti-Inversion Decoupled)
    MatrixCellSpec(
        cell_id="br__adaptive",
        row_id="br",
        row_label="Bacon-Rajan (CSR)",
        col_id="collector_adaptive",
        col_label="Collector-Adaptive (Anti-Inversion)",
        binary_key="br_adaptive",
        build_flags=("--cycle-collector=br-adaptive", "--sscc-adj=csr"),
        env_overrides=(),
        uses_unified_budget=False,
        is_sscc=False,
    ),
    MatrixCellSpec(
        cell_id="sscc_base_dirty__adaptive",
        row_id="sscc_base_dirty",
        row_label="SSCC Base + Dirty-Seed (Thm 3C)",
        col_id="collector_adaptive",
        col_label="Collector-Adaptive (Anti-Inversion)",
        binary_key="sscc_base",
        build_flags=("--cycle-collector=sscc", "--sscc-adj=csr", "--sscc-elision=full"),
        env_overrides=(
            ("TALQOR_SSCC_CASCADE", "dirty-seed"),
            ("TALQOR_SSCC_MAJOR_BUDGET_MODE", "anti-inversion"),
            ("TALQOR_SSCC_MINOR_BACKOFF", "1"),
        ),
        uses_unified_budget=False,
        is_sscc=True,
    ),
    MatrixCellSpec(
        cell_id="sscc_fvs_dirty__adaptive",
        row_id="sscc_fvs_dirty",
        row_label="SSCC DFS-FVS + Dirty-Seed",
        col_id="collector_adaptive",
        col_label="Collector-Adaptive (Anti-Inversion)",
        binary_key="sscc_fvs",
        build_flags=(
            "--cycle-collector=sscc",
            "--sscc-adj=csr",
            "--sscc-elision=full",
            "--sscc-compress-fvs",
        ),
        env_overrides=(
            ("TALQOR_SSCC_CASCADE", "dirty-seed"),
            ("TALQOR_SSCC_MAJOR_BUDGET_MODE", "anti-inversion"),
            ("TALQOR_SSCC_MINOR_BACKOFF", "1"),
        ),
        uses_unified_budget=False,
        is_sscc=True,
    ),
    MatrixCellSpec(
        cell_id="sscc_base_fulldrain__adaptive",
        row_id="sscc_base_fulldrain",
        row_label="SSCC Base + Naive Full-Drain (Thm 3A)",
        col_id="collector_adaptive",
        col_label="Collector-Adaptive (Anti-Inversion)",
        binary_key="sscc_base",
        build_flags=("--cycle-collector=sscc", "--sscc-adj=csr", "--sscc-elision=full"),
        env_overrides=(
            ("TALQOR_SSCC_CASCADE", "full-drain"),
            ("TALQOR_SSCC_MAJOR_BUDGET_MODE", "anti-inversion"),
            ("TALQOR_SSCC_MINOR_BACKOFF", "1"),
        ),
        uses_unified_budget=False,
        is_sscc=True,
    ),
)

LEGACY_COUPLED_ANCHOR = MatrixCellSpec(
    cell_id="sscc_base_dirty__coupled_ref",
    row_id="sscc_base_dirty",
    row_label="SSCC Base (Phase 5B Coupled Ref)",
    col_id="legacy_coupled_ref",
    col_label="Legacy Coupled 2*|S_old|",
    binary_key="sscc_base",
    build_flags=("--cycle-collector=sscc", "--sscc-adj=csr", "--sscc-elision=full"),
    env_overrides=(
        ("TALQOR_SSCC_CASCADE", "dirty-seed"),
        ("TALQOR_SSCC_MAJOR_BUDGET_MODE", "coupled"),
        ("TALQOR_SSCC_MINOR_BACKOFF", "0"),
    ),
    uses_unified_budget=False,
    is_sscc=True,
)


# ---------------------------------------------------------------------------
# Strict Mid-Run vs. Final Exit-Cleanup Decomposition & Verification
# ---------------------------------------------------------------------------

def parse_gc_round_log(path: Path) -> List[Dict[str, object]]:
    if not path.is_file():
        return []
    rounds: List[Dict[str, object]] = []
    for line_no, raw in enumerate(path.read_text(encoding="utf-8", errors="replace").splitlines(), 1):
        s = raw.strip()
        if not s:
            continue
        obj = json.loads(s)
        if not isinstance(obj, dict):
            raise ValueError(f"Malformed GC round log record at {path}:{line_no}")
        rounds.append(obj)
    return rounds


def _quantile_ms(samples_ns: Sequence[int], pct: float) -> float:
    if not samples_ns:
        return 0.0
    s = sorted(int(x) for x in samples_ns)
    n = len(s)
    idx = min(n - 1, max(0, math.ceil((pct / 100.0) * n) - 1))
    return round(s[idx] / 1e6, 3)


def decompose_midrun_vs_exit_cleanup(
    rounds: Sequence[Mapping[str, object]],
    counters: Mapping[str, object],
) -> Dict[str, object]:
    """Strictly separate mid-run automatic GC cost from final exit/episode-end cleanup."""
    def _int(rec: Mapping[str, object], key: str) -> int:
        v = rec.get(key, 0)
        return int(v) if isinstance(v, (int, float)) else 0

    midrun_rounds: List[Mapping[str, object]] = []
    exit_rounds: List[Mapping[str, object]] = []
    n_rounds = len(rounds)

    for idx, r in enumerate(rounds):
        trig = str(r.get("trigger", "")).lower()
        is_last = idx == (n_rounds - 1)
        if trig == "exit":
            exit_rounds.append(r)
        elif trig == "explicit" and is_last:
            exit_rounds.append(r)
        elif trig in ("auto", "explicit"):
            midrun_rounds.append(r)
        else:
            if is_last and int(counters.get("gc_exit_cleanup_collects", 0)) > 0:
                exit_rounds.append(r)
            else:
                midrun_rounds.append(r)

    def _agg(items: Sequence[Mapping[str, object]]) -> Dict[str, object]:
        pauses = [_int(r, "pause_ns") for r in items]
        nv = sum(_int(r, "nodes_visited") for r in items)
        ev = sum(_int(r, "edges_visited") for r in items)
        rep = sum(_int(r, "repeated_node_visits") for r in items)
        rn = sum(_int(r, "reclaimed_nodes") for r in items)
        rb = sum(_int(r, "reclaimed_bytes") for r in items)
        casc = sum(_int(r, "cascade_rounds") for r in items)
        return {
            "count": len(items),
            "minor_count": sum(1 for r in items if r.get("kind") == "minor"),
            "major_count": sum(1 for r in items if r.get("kind") == "major"),
            "br_count": sum(1 for r in items if r.get("kind") == "br"),
            "gc_time_ms": round(sum(pauses) / 1e6, 3),
            "nodes_visited": nv,
            "edges_visited": ev,
            "scanned_v_plus_e": nv + ev,
            "repeated_node_visits": rep,
            "reclaimed_nodes": rn,
            "reclaimed_bytes": rb,
            "reclaimed_mb": round(rb / (1024.0 * 1024.0), 3),
            "cascade_rounds_total": casc,
            "pause_p50_ms": _quantile_ms(pauses, 50.0),
            "pause_p95_ms": _quantile_ms(pauses, 95.0),
            "pause_p99_ms": _quantile_ms(pauses, 99.0),
            "pause_max_ms": round(max(pauses) / 1e6, 3) if pauses else 0.0,
            "alloc_indices": [_int(r, "alloc_idx") for r in items],
        }

    mid = _agg(midrun_rounds)
    ext = _agg(exit_rounds)
    tot = _agg(rounds)
    total_recl_bytes = mid["reclaimed_bytes"] + ext["reclaimed_bytes"]
    midrun_share = (
        round(100.0 * mid["reclaimed_bytes"] / total_recl_bytes, 2)
        if total_recl_bytes > 0
        else 0.0
    )

    return {
        "midrun": mid,
        "exit_cleanup": ext,
        "total": tot,
        "purple_enqueued": int(counters.get("purple_enqueued", 0)),
        "midrun_reclaimed_share_pct": midrun_share,
        "runtime_counter_split": {
            "gc_midrun_collects": int(counters.get("gc_midrun_collects", 0)),
            "gc_midrun_time_ms": round(int(counters.get("gc_midrun_time_ns", 0)) / 1e6, 3),
            "gc_midrun_pause_p50_ms": round(int(counters.get("gc_midrun_pause_p50_ns", 0)) / 1e6, 3),
            "gc_midrun_pause_p95_ms": round(int(counters.get("gc_midrun_pause_p95_ns", 0)) / 1e6, 3),
            "gc_midrun_pause_p99_ms": round(int(counters.get("gc_midrun_pause_p99_ns", 0)) / 1e6, 3),
            "gc_midrun_max_pause_ms": round(int(counters.get("gc_midrun_max_pause_ns", 0)) / 1e6, 3),
            "gc_midrun_nodes_visited": int(counters.get("gc_midrun_nodes_visited", 0)),
            "gc_midrun_edges_visited": int(counters.get("gc_midrun_edges_visited", 0)),
            "gc_midrun_reclaimed_bytes": int(counters.get("gc_midrun_reclaimed_bytes", 0)),
            "gc_exit_cleanup_collects": int(counters.get("gc_exit_cleanup_collects", 0)),
            "gc_exit_cleanup_time_ms": round(int(counters.get("gc_exit_cleanup_time_ns", 0)) / 1e6, 3),
            "gc_exit_cleanup_max_pause_ms": round(int(counters.get("gc_exit_cleanup_max_pause_ns", 0)) / 1e6, 3),
            "gc_exit_cleanup_nodes_visited": int(counters.get("gc_exit_cleanup_nodes_visited", 0)),
            "gc_exit_cleanup_edges_visited": int(counters.get("gc_exit_cleanup_edges_visited", 0)),
            "gc_exit_cleanup_reclaimed_bytes": int(counters.get("gc_exit_cleanup_reclaimed_bytes", 0)),
        },
        "rounds_total": n_rounds,
    }


def verify_unified_budget_4way_alignment(
    split_by_cell: Mapping[str, Mapping[str, object]],
    *,
    expect_reclamation: bool,
) -> Dict[str, object]:
    keys = (
        "br__unified_budget",
        "sscc_base_dirty__unified_budget",
        "sscc_fvs_dirty__unified_budget",
        "sscc_base_fulldrain__unified_budget",
    )
    present = [k for k in keys if k in split_by_cell]
    if len(present) < 2:
        return {"checked": False, "aligned": False, "reason": "fewer than 2 unified_budget cells"}

    alloc_idx_map = {k: list(split_by_cell[k]["midrun"]["alloc_indices"]) for k in present}
    recl_bytes_map = {k: int(split_by_cell[k]["midrun"]["reclaimed_bytes"]) for k in present}
    recl_nodes_map = {k: int(split_by_cell[k]["midrun"]["reclaimed_nodes"]) for k in present}
    ref_k = present[0]
    alloc_aligned = all(alloc_idx_map[k] == alloc_idx_map[ref_k] for k in present[1:])
    recl_aligned = all(
        recl_nodes_map[k] == recl_nodes_map[ref_k] and recl_bytes_map[k] == recl_bytes_map[ref_k]
        for k in present[1:]
    )
    has_midrun = (len(alloc_idx_map[ref_k]) > 0) if expect_reclamation else True
    return {
        "checked": True,
        "aligned": bool(alloc_aligned and recl_aligned and has_midrun),
        "alloc_indices_identical": alloc_aligned,
        "midrun_reclaimed_identical": recl_aligned,
        "alloc_indices_by_cell": alloc_idx_map,
        "midrun_reclaimed_nodes_by_cell": recl_nodes_map,
        "midrun_reclaimed_bytes_by_cell": recl_bytes_map,
    }


def verify_anti_inversion_base_vs_fvs(
    split_by_cell: Mapping[str, Mapping[str, object]],
) -> Dict[str, object]:
    base_k = "sscc_base_dirty__adaptive"
    fvs_k = "sscc_fvs_dirty__adaptive"
    if base_k not in split_by_cell or fvs_k not in split_by_cell:
        return {"checked": False, "zero_inversion": False}
    b_mid = split_by_cell[base_k]["midrun"]
    f_mid = split_by_cell[fvs_k]["midrun"]
    same_maj = b_mid["major_count"] == f_mid["major_count"]
    same_idx = b_mid["alloc_indices"] == f_mid["alloc_indices"]
    return {
        "checked": True,
        "zero_inversion": bool(same_maj and same_idx),
        "base_midrun_majors": b_mid["major_count"],
        "fvs_midrun_majors": f_mid["major_count"],
        "base_alloc_indices": b_mid["alloc_indices"],
        "fvs_alloc_indices": f_mid["alloc_indices"],
    }


# ---------------------------------------------------------------------------
# Compilation, Execution & Output Parsing
# ---------------------------------------------------------------------------

def build_workload_args(
    wl: MatrixWorkloadSpec,
    *,
    samples: int,
    warmup: int,
    quick: bool,
) -> List[str]:
    wargs = wl.quick_args if quick else wl.full_args
    return [str(samples), str(warmup), *(str(x) for x in wargs)]


def parse_workload_output(
    wl: MatrixWorkloadSpec,
    stdout: str,
    expected_samples: int,
    label: str,
) -> Tuple[float, Dict[str, List[float]], Optional[int]]:
    if wl.kind == "scale":
        phases = parse_scale_output(stdout, expected_samples, label)
        return float(statistics.median(phases["total"])), phases, None

    phases: Dict[str, List[float]] = {"construct": [], "work": [], "drop": [], "total": []}
    verified = False
    checksum: Optional[int] = None
    stats_ref: Optional[List[int]] = None
    for raw in stdout.splitlines():
        s = raw.strip()
        m = SCALE_PHASE_RE.match(s)
        if m:
            phases["construct"].append(float(m.group(1)))
            phases["work"].append(float(m.group(2)))
            phases["drop"].append(float(m.group(3)))
            phases["total"].append(float(m.group(4)))
            continue
        mc = CHECKSUM_RE.match(s)
        if mc:
            checksum = int(mc.group(1))
            continue
        ms = STATS_RE.match(s)
        if ms:
            cur = [int(tok) for tok in ms.group(1).split()]
            if stats_ref is None:
                stats_ref = cur
            elif cur != stats_ref:
                raise RuntimeError(f"{label}: non-deterministic STATS {cur} vs {stats_ref}")
            continue
        if SCALE_VERIFIED_RE.match(s):
            verified = True
    if not verified or len(phases["total"]) != expected_samples or checksum is None:
        raise RuntimeError(
            f"{label}: malformed output (verified={verified}, "
            f"samples={len(phases['total'])}/{expected_samples}, checksum={checksum}):\n{stdout}"
        )
    return float(statistics.median(phases["total"])), phases, checksum


def build_workload_binary(
    talqor_bin: Path,
    wl: MatrixWorkloadSpec,
    binary_key: str,
    build_flags: Sequence[str],
    *,
    backend: str,
    use_thinlto: bool,
    with_counters: bool,
    env: Mapping[str, str],
    timeout_sec: float,
    warm_build: bool,
) -> Tuple[Path, float, int]:
    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    suffix = "_counters" if with_counters else "_timed"
    ext = ".exe" if platform.system() == "Windows" else ""
    out_exe = BUILD_DIR / f"{wl.workload_id}_{binary_key}_{backend}{suffix}{ext}"
    if warm_build and out_exe.is_file():
        return out_exe, 0.0, out_exe.stat().st_size
    if out_exe.is_file():
        out_exe.unlink()

    cmd = [
        str(talqor_bin),
        "build",
        str(wl.source_path),
        f"--backend={backend}",
        "-O2",
        *build_flags,
        "-o",
        str(out_exe),
    ]
    if backend == "llvm" and use_thinlto:
        cmd.append("--thinlto")
    if with_counters:
        cmd.append("--runtime-counters-json")

    res = win_proc.run_process(
        cmd,
        cwd=REPO_ROOT,
        env=env,
        timeout_sec=timeout_sec,
        label=f"build {out_exe.name}",
        cpu_affinity_mask=None,
        measure_job_rss=False,
    )
    if not out_exe.is_file():
        raise RuntimeError(f"Build produced no binary at {out_exe}:\n{res.stdout}\n{res.stderr}")
    return out_exe, res.elapsed_sec, out_exe.stat().st_size


def build_cell_runtime_env(
    base_env: Mapping[str, str],
    cell: MatrixCellSpec,
    wl: MatrixWorkloadSpec,
    *,
    quick: bool,
    budget_unit: str,
    round_log_path: Optional[Path] = None,
) -> Dict[str, str]:
    env = dict(base_env)
    for k in (
        "TALQOR_GC_BUDGET_OBJECTS",
        "TALQOR_GC_BUDGET_BYTES",
        "TALQOR_SSCC_CASCADE",
        "TALQOR_SSCC_MAJOR_BUDGET_MODE",
        "TALQOR_SSCC_MAJOR_FIXED_ALLOC_INTERVAL",
        "TALQOR_SSCC_MINOR_BACKOFF",
        "TALQOR_GC_ROUND_LOG",
    ):
        env.pop(k, None)
    for k, v in cell.env_overrides:
        env[k] = v
    if cell.uses_unified_budget:
        if budget_unit == "objects":
            val = wl.budget_objects_quick if quick else wl.budget_objects_full
            env["TALQOR_GC_BUDGET_OBJECTS"] = str(val)
            env["TALQOR_GC_BUDGET_BYTES"] = "0"
        else:
            val = wl.budget_bytes_quick if quick else wl.budget_bytes_full
            env["TALQOR_GC_BUDGET_BYTES"] = str(val)
            env["TALQOR_GC_BUDGET_OBJECTS"] = "0"
    else:
        env["TALQOR_GC_BUDGET_BYTES"] = "0"
        env["TALQOR_GC_BUDGET_OBJECTS"] = "0"
    if round_log_path is not None:
        env["TALQOR_GC_ROUND_LOG"] = str(round_log_path)
    return env


def run_paired_timing_batch(
    wl: MatrixWorkloadSpec,
    cells: Sequence[MatrixCellSpec],
    timed_binaries: Mapping[str, Path],
    base_env: Mapping[str, str],
    *,
    samples: int,
    warmup: int,
    quick: bool,
    budget_unit: str,
    n_pairs: int,
    order: str,
    core_profile: str,
    explicit_cpu: Optional[int],
    max_sibling_util_pct: float,
    timeout_sec: float,
    allow_underpowered: bool,
) -> Dict[str, object]:
    wl_args = build_workload_args(wl, samples=samples, warmup=warmup, quick=quick)
    cmds_by_id: Dict[str, List[str]] = {}
    envs_by_id: Dict[str, Dict[str, str]] = {}
    for c in cells:
        exe = timed_binaries[c.binary_key]
        cmd = [str(exe), *wl_args]
        spci.assert_uninstrumented_cmd(cmd, label=f"6c_4x2:{wl.workload_id}:{c.cell_id}")
        cmds_by_id[c.cell_id] = cmd
        envs_by_id[c.cell_id] = build_cell_runtime_env(
            base_env, c, wl, quick=quick, budget_unit=budget_unit, round_log_path=None
        )

    schedule = spci.build_paired_schedule(
        [c.cell_id for c in cells],
        n_pairs,
        order=order,
        min_pairs=spci.DEFAULT_MIN_PAIRS,
        allow_underpowered=allow_underpowered,
    )
    core_info = spci.select_pinned_core(
        core_profile=core_profile,
        explicit_cpu=explicit_cpu,
        max_sibling_util_pct=max_sibling_util_pct,
    )
    mask: Optional[int] = core_info.get("mask") if isinstance(core_info.get("mask"), int) else None

    values_by_cell: Dict[str, List[float]] = {c.cell_id: [] for c in cells}
    rss_by_cell: Dict[str, List[Optional[int]]] = {c.cell_id: [] for c in cells}
    checksum_ref: Optional[int] = None
    slot_rows: List[Dict[str, object]] = []

    for slot in schedule:
        cid = slot.config_id
        run_label = f"6c_4x2:{wl.workload_id}[p={slot.pair_index},{cid}]"
        res = win_proc.run_process(
            cmds_by_id[cid],
            cwd=wl.source_path.parent,
            env=envs_by_id[cid],
            timeout_sec=timeout_sec,
            label=run_label,
            cpu_affinity_mask=mask,
            measure_job_rss=False,
        )
        total_us, _phases, checksum = parse_workload_output(wl, res.stdout, samples, run_label)
        if checksum is not None:
            if checksum_ref is None:
                checksum_ref = checksum
            elif checksum != checksum_ref:
                raise RuntimeError(f"{run_label}: checksum mismatch {checksum} != {checksum_ref}")
        values_by_cell[cid].append(total_us)
        rss_by_cell[cid].append(res.peak_rss_bytes)
        slot_rows.append(
            {
                "global_index": slot.global_index,
                "pair_index": slot.pair_index,
                "position_in_pair": slot.position_in_pair,
                "cell_id": cid,
                "total_us": round(total_us, 4),
                "peak_rss_bytes": res.peak_rss_bytes,
                "affinity_verified": res.affinity_verified,
            }
        )

    final_core = spci.sample_post_sibling_idle(core_info)
    rss_summary: Dict[str, Dict[str, object]] = {}
    for cid, rss_vals in rss_by_cell.items():
        clean = [r for r in rss_vals if isinstance(r, int) and r > 0]
        if clean:
            rss_summary[cid] = {
                "median_bytes": int(statistics.median(clean)),
                "max_bytes": max(clean),
                "median_mb": round(statistics.median(clean) / (1024.0 * 1024.0), 2),
                "max_mb": round(max(clean) / (1024.0 * 1024.0), 2),
            }
        else:
            rss_summary[cid] = {"median_bytes": None, "max_bytes": None, "median_mb": None, "max_mb": None}

    described_by_cell_us = {cid: spci.describe_samples(v) for cid, v in values_by_cell.items()}
    timing_out: Dict[str, object] = {
        "workload_id": wl.workload_id,
        "workload_name": wl.name,
        "samples": samples,
        "warmup": warmup,
        "n_pairs": n_pairs,
        "order": order,
        "instrumented": False,
        "checksum": checksum_ref,
        "cpu_affinity": final_core,
        "all_affinity_verified": all(bool(r["affinity_verified"]) for r in slot_rows),
        "values_by_cell_us": values_by_cell,
        "described_by_cell_us": described_by_cell_us,
        "peak_rss_by_cell": rss_summary,
        "slots": slot_rows,
    }
    # Flat per-cell summary keys consumed directly by `render_4x2_schedule_matrix` & `check_c15`.
    for cid, desc in described_by_cell_us.items():
        rss_rec = rss_summary.get(cid) or {}
        mean_val = float(desc["mean"])
        cv_pct = (
            round(100.0 * float(desc["stdev"]) / mean_val, 2)
            if mean_val > 0.0
            else 0.0
        )
        timing_out[cid] = {
            "geomean_ms": round(float(desc["geomean"]) / 1000.0, 4),
            "median_ms": round(float(desc["median"]) / 1000.0, 4),
            "cv_pct": cv_pct,
            "peak_rss_mb": rss_rec.get("median_mb"),
            "peak_rss_max_mb": rss_rec.get("max_mb"),
        }
    return timing_out


def run_separate_counter_and_round_log(
    wl: MatrixWorkloadSpec,
    cell: MatrixCellSpec,
    counter_exe: Path,
    base_env: Mapping[str, str],
    *,
    samples: int,
    warmup: int,
    quick: bool,
    budget_unit: str,
    cpu_affinity_mask: Optional[int],
    timeout_sec: float,
) -> Dict[str, object]:
    wl_args = build_workload_args(wl, samples=samples, warmup=warmup, quick=quick)
    with tempfile.TemporaryDirectory(prefix="talqor_6c_rounds_") as td:
        round_log_path = Path(td) / f"{wl.workload_id}_{cell.cell_id}.jsonl"
        env = build_cell_runtime_env(
            base_env, cell, wl, quick=quick, budget_unit=budget_unit, round_log_path=round_log_path
        )
        label = f"counters:{wl.workload_id}:{cell.cell_id}"
        res = win_proc.run_process(
            [str(counter_exe), *wl_args],
            cwd=wl.source_path.parent,
            env=env,
            timeout_sec=timeout_sec,
            label=label,
            cpu_affinity_mask=cpu_affinity_mask,
            measure_job_rss=False,
        )
        _, _, checksum = parse_workload_output(wl, res.stdout, samples, label)
        counters = parse_counters_output(res.stdout, res.stderr, label)
        if not counters:
            raise RuntimeError(f"{label}: missing RUNTIME_COUNTERS_JSON on stderr:\n{res.stderr}")
        if cell.is_sscc and int(counters.get("purple_enqueued", 0)) != 0:
            raise RuntimeError(
                f"{label}: SSCC invariant violation purple_enqueued={counters.get('purple_enqueued')}"
            )
        rounds = parse_gc_round_log(round_log_path)
        split = decompose_midrun_vs_exit_cleanup(rounds, counters)
        return {
            "cell_id": cell.cell_id,
            "instrumented": True,
            "checksum": checksum,
            "peak_rss_bytes_instrumented": res.peak_rss_bytes,
            "counters": counters,
            "midrun_exit_split": split,
            "rounds": rounds,
        }


# ---------------------------------------------------------------------------
# Markdown Report Rendering
# ---------------------------------------------------------------------------

def render_matrix_markdown(payload: Mapping[str, object]) -> str:
    meta = payload["meta"]
    lines = [
        "# Phase 6C Direction 2 — 4×2 Unified Memory-Budget & Anti-Inversion Schedule Matrix",
        "",
        f"- **Generated (UTC)**: `{meta['generated_utc']}`",
        f"- **Platform**: `{meta['platform']}` (`{meta['machine']}`)",
        f"- **Talqor binary**: `{meta['talqor_bin']}` (`{meta['talqor_version']}`, ThinLTO=`{meta['thinlto']}`)",
        f"- **Protocol**: `n_pairs={meta['n_pairs']}`, `budget_unit={meta['budget_unit']}`, `order={meta['order']}`, `core_profile={meta['core_profile']}`, `quick={meta['quick']}`",
        "- **Strict Separation**: Uninstrumented paired wall times (`n_pairs`) are never mixed with separate `--runtime-counters-json` + `TALQOR_GC_ROUND_LOG` processes; Mid-Run Automatic GC metrics are strictly separated from Final Exit / End-of-Episode Cleanup.",
        "",
        "## 4×2 Matrix Results (Paired Geometric Mean Wall Time + Separated Mid-Run vs. Exit Telemetry)",
        "",
        "| Workload | Schedule Col | Collector Row | Wall Geo (ms) | Ratio vs BR-in-Col [95% BCa CI] | Peak RSS (MB) | Mid-Run GC (ms) | Mid-Run `|V|+|E|` | Mid Pause P50/P95/P99/Max (ms) | Mid Reclaimed (MB / %) | Exit Cleanup (ms / MB) |",
        "|---|---|---|---:|---|---:|---:|---:|---|---:|---:|",
    ]
    all_cells = (*PRIMARY_4X2_CELLS, LEGACY_COUPLED_ANCHOR)
    for wid, wdata in payload.get("workloads", {}).items():
        timing = wdata["timing"]
        pairs = wdata["paired_comparisons"]
        cnt_map = wdata["counters_cold"]
        for cell in all_cells:
            cid = cell.cell_id
            if cid not in timing["described_by_cell_us"] or cid not in cnt_map:
                continue
            geo_ms = timing["described_by_cell_us"][cid]["geomean"] / 1000.0
            rss_mb = timing["peak_rss_by_cell"][cid]["median_mb"]
            rss_str = f"{rss_mb:.1f}" if rss_mb is not None else "—"
            br_col_id = "br__unified_budget" if cell.col_id == "unified_fixed_budget" else "br__adaptive"
            if cid == br_col_id:
                ratio_str = "1.000x (col base)"
            else:
                pk = f"{cid}_vs_{br_col_id}"
                ratio_str = spci.format_ratio_ci(pairs[pk], kind="ratio", ci="bca") if pk in pairs else "—"
            sp = cnt_map[cid]["midrun_exit_split"]
            m = sp["midrun"]
            e = sp["exit_cleanup"]
            p_str = f"{m['pause_p50_ms']:.1f} / {m['pause_p95_ms']:.1f} / {m['pause_p99_ms']:.1f} / {m['pause_max_ms']:.1f}"
            lines.append(
                f"| `{wdata['workload_name']}` | `{cell.col_id}` | `{cell.row_label}` "
                f"| {geo_ms:.2f} | {ratio_str} | {rss_str} "
                f"| {m['gc_time_ms']:.2f} | {m['scanned_v_plus_e']:,} | {p_str} "
                f"| {m['reclaimed_mb']:.2f} ({sp['midrun_reclaimed_share_pct']:.1f}%) "
                f"| {e['gc_time_ms']:.2f} / {e['reclaimed_mb']:.2f} |"
            )

    lines.extend([
        "",
        "## Alignment & Anti-Inversion Verification Summary",
        "",
        "| Workload | 4-Way Unified-Budget Aligned | `alloc_idx` Match | Mid-Run Reclaimed Match | Anti-Inversion Zero-Inversion (`Base` vs `FVS`) | `FVS / Base` (Unified) | `FVS / Base` (Adaptive) | `Dirty / FullDrain` (Unified) |",
        "|---|---|---|---|---|---|---|---|",
    ])
    for wid, wdata in payload.get("workloads", {}).items():
        al = wdata["unified_budget_alignment"]
        ai = wdata["anti_inversion_check"]
        pairs = wdata["paired_comparisons"]
        def _f(k: str) -> str:
            return spci.format_ratio_ci(pairs[k], kind="ratio", ci="bca") if k in pairs else "—"
        lines.append(
            f"| `{wdata['workload_name']}` | `{al.get('aligned')}` | `{al.get('alloc_indices_identical')}` "
            f"| `{al.get('midrun_reclaimed_identical')}` | `{ai.get('zero_inversion')}` "
            f"| {_f('sscc_fvs_dirty__unified_budget_vs_sscc_base_dirty__unified_budget')} "
            f"| {_f('sscc_fvs_dirty__adaptive_vs_sscc_base_dirty__adaptive')} "
            f"| {_f('sscc_base_dirty__unified_budget_vs_sscc_base_fulldrain__unified_budget')} |"
        )
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Built-in Unit Self-Test
# ---------------------------------------------------------------------------

def _run_self_test() -> int:
    def _mk_rounds(kind: str, extra_v: int, exit_nodes: int) -> List[Dict[str, object]]:
        return [
            {
                "gc_seq": 1, "kind": kind, "trigger": "auto", "alloc_idx": 150_000,
                "nodes_visited": 200_000 + extra_v, "edges_visited": 350_000 + extra_v,
                "repeated_node_visits": 50_000, "reclaimed_nodes": 80_000,
                "reclaimed_bytes": 8 * 1024 * 1024, "cascade_rounds": 1, "pause_ns": 120_000_000,
            },
            {
                "gc_seq": 2, "kind": kind, "trigger": "auto", "alloc_idx": 300_000,
                "nodes_visited": 210_000 + extra_v, "edges_visited": 360_000 + extra_v,
                "repeated_node_visits": 60_000, "reclaimed_nodes": 90_000,
                "reclaimed_bytes": 9 * 1024 * 1024, "cascade_rounds": 2, "pause_ns": 180_000_000,
            },
            {
                "gc_seq": 3, "kind": kind, "trigger": "auto", "alloc_idx": 450_000,
                "nodes_visited": 220_000 + extra_v, "edges_visited": 370_000 + extra_v,
                "repeated_node_visits": 70_000, "reclaimed_nodes": 85_000,
                "reclaimed_bytes": 8_500_000, "cascade_rounds": 2, "pause_ns": 240_000_000,
            },
            {
                "gc_seq": 4, "kind": kind, "trigger": "explicit", "alloc_idx": 500_000,
                "nodes_visited": exit_nodes, "edges_visited": exit_nodes * 2,
                "repeated_node_visits": exit_nodes, "reclaimed_nodes": exit_nodes,
                "reclaimed_bytes": exit_nodes * 100, "cascade_rounds": 1, "pause_ns": 310_000_000,
            },
        ]

    dummy_cnt = {
        "gc_midrun_collects": 3, "gc_midrun_time_ns": 540_000_000,
        "gc_midrun_pause_p50_ns": 180_000_000, "gc_midrun_pause_p95_ns": 240_000_000,
        "gc_midrun_pause_p99_ns": 240_000_000, "gc_midrun_max_pause_ns": 240_000_000,
        "gc_midrun_reclaimed_bytes": 26_325_792,
        "gc_exit_cleanup_collects": 1, "gc_exit_cleanup_time_ns": 310_000_000,
        "gc_exit_cleanup_max_pause_ns": 310_000_000, "gc_exit_cleanup_reclaimed_bytes": 20_000_000,
    }

    splits = {
        "br__unified_budget": decompose_midrun_vs_exit_cleanup(_mk_rounds("br", 0, 200_000), dummy_cnt),
        "sscc_base_dirty__unified_budget": decompose_midrun_vs_exit_cleanup(_mk_rounds("major", 50_000, 200_000), dummy_cnt),
        "sscc_fvs_dirty__unified_budget": decompose_midrun_vs_exit_cleanup(_mk_rounds("major", 45_000, 200_000), dummy_cnt),
        "sscc_base_fulldrain__unified_budget": decompose_midrun_vs_exit_cleanup(_mk_rounds("major", 180_000, 200_000), dummy_cnt),
        "sscc_base_dirty__adaptive": decompose_midrun_vs_exit_cleanup(_mk_rounds("major", 50_000, 200_000), dummy_cnt),
        "sscc_fvs_dirty__adaptive": decompose_midrun_vs_exit_cleanup(_mk_rounds("major", 45_000, 200_000), dummy_cnt),
    }

    m = splits["br__unified_budget"]["midrun"]
    e = splits["br__unified_budget"]["exit_cleanup"]
    t = splits["br__unified_budget"]["total"]
    assert m["count"] == 3 and e["count"] == 1 and t["count"] == 4
    assert m["reclaimed_nodes"] + e["reclaimed_nodes"] == t["reclaimed_nodes"]
    assert m["reclaimed_bytes"] + e["reclaimed_bytes"] == t["reclaimed_bytes"]
    assert abs((m["gc_time_ms"] + e["gc_time_ms"]) - t["gc_time_ms"]) <= 0.05
    assert splits["sscc_base_dirty__unified_budget"]["purple_enqueued"] == 0
    assert m["pause_p50_ms"] == 180.0 and m["pause_p95_ms"] == 240.0 and m["pause_max_ms"] == 240.0
    assert e["pause_max_ms"] == 310.0 and e["reclaimed_nodes"] == 200_000

    align = verify_unified_budget_4way_alignment(splits, expect_reclamation=True)
    assert align["aligned"] is True, align

    bad_br = _mk_rounds("br", 0, 200_000)
    bad_br[1]["alloc_idx"] = 300_001
    splits_bad = dict(splits)
    splits_bad["br__unified_budget"] = decompose_midrun_vs_exit_cleanup(bad_br, dummy_cnt)
    assert verify_unified_budget_4way_alignment(splits_bad, expect_reclamation=True)["aligned"] is False

    ai = verify_anti_inversion_base_vs_fvs(splits)
    assert ai["zero_inversion"] is True

    wl = WORKLOAD_BY_ID["ir_opt_engine"]
    env_u = build_cell_runtime_env({}, PRIMARY_4X2_CELLS[0], wl, quick=False, budget_unit="bytes")
    assert env_u["TALQOR_GC_BUDGET_BYTES"] == str(wl.budget_bytes_full)
    env_a = build_cell_runtime_env({}, PRIMARY_4X2_CELLS[5], wl, quick=False, budget_unit="bytes")
    assert env_a["TALQOR_SSCC_MAJOR_BUDGET_MODE"] == "anti-inversion"
    assert env_a["TALQOR_SSCC_MINOR_BACKOFF"] == "1"
    assert env_a["TALQOR_GC_BUDGET_BYTES"] == "0"

    desc = spci.describe_samples([10_000.0, 10_200.0, 9_800.0, 10_100.0])
    mean_v = float(desc["mean"])
    cv_v = round(100.0 * float(desc["stdev"]) / mean_v, 2) if mean_v > 0.0 else 0.0
    assert "cv_pct" not in desc and 0.0 < cv_v < 5.0

    print("run_phase6c_4x2_matrix self-test: PASS")
    return 0


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(
        description="Run Phase 6C Direction 2 4x2 Unified Memory-Budget & Anti-Inversion Schedule Matrix."
    )
    p.add_argument("--workloads", default="", help="Comma-separated workload IDs (default: all 6).")
    p.add_argument("--budget-unit", choices=("bytes", "objects"), default="bytes")
    p.add_argument("--include-coupled-anchor", action="store_true", help="Also run Phase 5B legacy coupled anchor.")
    p.add_argument("--quick", action="store_true")
    p.add_argument("--n-pairs", type=int, default=30, help="Paired independent OS processes (default: 30).")
    p.add_argument("--allow-underpowered", action="store_true")
    p.add_argument("--order", choices=("counterbalanced", "fixed"), default="counterbalanced")
    p.add_argument("--samples", type=int, default=1)
    p.add_argument("--warmup", type=int, default=1)
    p.add_argument("--build-workers", type=int, default=4)
    p.add_argument("--backend", choices=("llvm", "cranelift"), default="llvm")
    p.add_argument("--no-lto", action="store_true")
    p.add_argument("--warm-build", action="store_true")
    p.add_argument("--talqor-bin", default=str(DEFAULT_TALQOR_BIN))
    p.add_argument("--vcvars", default=str(DEFAULT_VCVARS))
    p.add_argument("--core-profile", choices=("p_core", "e_core", "none"), default="e_core")
    p.add_argument("--explicit-cpu", type=int, default=None)
    p.add_argument("--max-sibling-util", type=float, default=5.0)
    p.add_argument("--timeout", type=float, default=600.0)
    p.add_argument("--json-out", default=str(RESULTS_DIR / "phase6c_4x2_matrix_latest.json"))
    p.add_argument("--md-out", default=str(RESULTS_DIR / "phase6c_4x2_matrix_latest.md"))
    p.add_argument("--dry-run", action="store_true")
    p.add_argument("--self-test", action="store_true")
    return p.parse_args()


def main() -> int:
    args = parse_args()
    if args.self_test:
        return _run_self_test()

    wanted = [x.strip() for x in args.workloads.split(",") if x.strip()]
    selected = [WORKLOAD_BY_ID[w] for w in wanted] if wanted else list(MATRIX_WORKLOADS)
    cells: Tuple[MatrixCellSpec, ...] = (
        (*PRIMARY_4X2_CELLS, LEGACY_COUPLED_ANCHOR) if args.include_coupled_anchor else PRIMARY_4X2_CELLS
    )

    if args.dry_run:
        print(json.dumps({
            "schema_version": 2,
            "experiment": "phase6c_4x2_unified_budget_matrix",
            "budget_unit": args.budget_unit,
            "n_pairs": args.n_pairs,
            "quick": args.quick,
            "core_profile": args.core_profile,
            "cells": [c.cell_id for c in cells],
            "workloads": [
                {
                    "id": w.workload_id,
                    "args": list(w.quick_args if args.quick else w.full_args),
                    "budget_bytes": w.budget_bytes_quick if args.quick else w.budget_bytes_full,
                    "budget_objects": w.budget_objects_quick if args.quick else w.budget_objects_full,
                }
                for w in selected
            ],
        }, indent=2))
        return 0

    talqor_bin = Path(args.talqor_bin).resolve()
    if not talqor_bin.is_file():
        raise FileNotFoundError(f"Talqor binary not found: {talqor_bin}")

    base_env = dict(os.environ)
    if sys.platform == "win32":
        base_env = load_msvc_llvm_env(
            vcvars_path=Path(args.vcvars),
            llvm_bin_dir=DEFAULT_LLVM_BIN_DIR,
        )
    thinlto_ok, _ = has_thinlto_runtime(talqor_bin)
    use_thinlto = (not args.no_lto) and (args.backend == "llvm") and bool(thinlto_ok)
    talqor_ver = query_version([str(talqor_bin), "version"], env=base_env)

    needed_bins: Dict[str, Tuple[str, ...]] = {}
    for c in cells:
        needed_bins.setdefault(c.binary_key, c.build_flags)

    build_jobs = [
        (wl.workload_id, wl, bkey, bflags, with_cnt)
        for wl in selected
        for bkey, bflags in needed_bins.items()
        for with_cnt in (False, True)
    ]

    def _run_build(job: Tuple[str, MatrixWorkloadSpec, str, Tuple[str, ...], bool]):
        wid, wl, bkey, bflags, with_cnt = job
        exe, bsec, bsize = build_workload_binary(
            talqor_bin, wl, bkey, bflags,
            backend=args.backend, use_thinlto=use_thinlto, with_counters=with_cnt,
            env=base_env, timeout_sec=args.timeout, warm_build=args.warm_build,
        )
        return wid, bkey, with_cnt, exe, bsec, bsize

    timed_bins: Dict[Tuple[str, str], Path] = {}
    counter_bins: Dict[Tuple[str, str], Path] = {}
    compile_rows: List[Dict[str, object]] = []
    max_workers = max(1, min(int(args.build_workers), len(build_jobs) or 1))
    print(f"[build] compiling {len(build_jobs)} binaries (workers={max_workers}, thinlto={use_thinlto})...", flush=True)
    with ThreadPoolExecutor(max_workers=max_workers) as pool:
        for wid, bkey, with_cnt, exe, bsec, bsize in pool.map(_run_build, build_jobs):
            (counter_bins if with_cnt else timed_bins)[(wid, bkey)] = exe
            compile_rows.append({
                "workload_id": wid, "binary_key": bkey, "instrumented": with_cnt,
                "build_sec": round(bsec, 3), "binary_bytes": bsize,
            })

    counter_core = spci.select_pinned_core(
        core_profile=args.core_profile,
        explicit_cpu=args.explicit_cpu,
        max_sibling_util_pct=args.max_sibling_util,
    )
    counter_mask: Optional[int] = (
        counter_core.get("mask") if isinstance(counter_core.get("mask"), int) else None
    )

    workloads_out: Dict[str, object] = {}
    for wl in selected:
        wid = wl.workload_id
        t0 = time.perf_counter()
        print(f"[4x2] starting {wid} (n_pairs={args.n_pairs}, budget_unit={args.budget_unit})...", flush=True)
        w_timed = {bkey: timed_bins[(wid, bkey)] for bkey in needed_bins}
        timing = run_paired_timing_batch(
            wl, cells, w_timed, base_env,
            samples=args.samples, warmup=args.warmup, quick=args.quick,
            budget_unit=args.budget_unit, n_pairs=args.n_pairs, order=args.order,
            core_profile=args.core_profile, explicit_cpu=args.explicit_cpu,
            max_sibling_util_pct=args.max_sibling_util, timeout_sec=args.timeout,
            allow_underpowered=args.allow_underpowered,
        )
        vals = timing["values_by_cell_us"]
        pairs: Dict[str, object] = {}
        pair_specs = [
            ("br__unified_budget", "sscc_base_dirty__unified_budget"),
            ("br__unified_budget", "sscc_fvs_dirty__unified_budget"),
            ("br__unified_budget", "sscc_base_fulldrain__unified_budget"),
            ("sscc_base_dirty__unified_budget", "sscc_fvs_dirty__unified_budget"),
            ("sscc_base_fulldrain__unified_budget", "sscc_base_dirty__unified_budget"),
            ("br__adaptive", "sscc_base_dirty__adaptive"),
            ("br__adaptive", "sscc_fvs_dirty__adaptive"),
            ("br__adaptive", "sscc_base_fulldrain__adaptive"),
            ("sscc_base_dirty__adaptive", "sscc_fvs_dirty__adaptive"),
            ("sscc_base_fulldrain__adaptive", "sscc_base_dirty__adaptive"),
        ]
        if args.include_coupled_anchor:
            pair_specs.extend([
                ("sscc_base_dirty__coupled_ref", "sscc_base_dirty__adaptive"),
                ("br__adaptive", "sscc_base_dirty__coupled_ref"),
            ])
        for base_id, cand_id in pair_specs:
            if base_id in vals and cand_id in vals:
                pairs[f"{cand_id}_vs_{base_id}"] = spci.summarize_paired_comparison(
                    vals[base_id], vals[cand_id],
                    baseline_name=base_id, candidate_name=cand_id,
                    unit="us", allow_underpowered=args.allow_underpowered,
                )

        counters_cold: Dict[str, object] = {}
        splits_map: Dict[str, Mapping[str, object]] = {}
        for cell in cells:
            c_res = run_separate_counter_and_round_log(
                wl, cell, counter_bins[(wid, cell.binary_key)], base_env,
                samples=1, warmup=0, quick=args.quick, budget_unit=args.budget_unit,
                cpu_affinity_mask=counter_mask, timeout_sec=args.timeout,
            )
            counters_cold[cell.cell_id] = c_res
            splits_map[cell.cell_id] = c_res["midrun_exit_split"]

        alignment = verify_unified_budget_4way_alignment(
            splits_map, expect_reclamation=(wl.category == "cyclic")
        )
        anti_inv = verify_anti_inversion_base_vs_fvs(splits_map)
        print(
            f"[4x2] done {wid} in {time.perf_counter() - t0:.1f}s "
            f"(4way_align={alignment.get('aligned')}, zero_inversion={anti_inv.get('zero_inversion')})",
            flush=True,
        )
        workloads_out[wid] = {
            "workload_id": wid,
            "workload_name": wl.name,
            "category": wl.category,
            "provenance": wl.provenance,
            "args": list(wl.quick_args if args.quick else wl.full_args),
            "budget_bytes": wl.budget_bytes_quick if args.quick else wl.budget_bytes_full,
            "budget_objects": wl.budget_objects_quick if args.quick else wl.budget_objects_full,
            "timing": timing,
            "paired_comparisons": pairs,
            "counters_cold": counters_cold,
            "midrun_exit_splits": splits_map,
            "unified_budget_alignment": alignment,
            "anti_inversion": anti_inv,
            "anti_inversion_check": anti_inv,
        }

    payload = {
        "schema_version": 2,
        "meta": {
            "generated_utc": datetime.now(timezone.utc).isoformat(),
            "platform": platform.platform(),
            "machine": platform.machine(),
            "talqor_bin": str(talqor_bin),
            "talqor_version": talqor_ver,
            "backend": args.backend,
            "thinlto": use_thinlto,
            "budget_unit": args.budget_unit,
            "quick": args.quick,
            "n_pairs": args.n_pairs,
            "order": args.order,
            "samples": args.samples,
            "warmup": args.warmup,
            "core_profile": args.core_profile,
            "include_coupled_anchor": args.include_coupled_anchor,
        },
        "compile_rows": compile_rows,
        "workloads": workloads_out,
    }
    json_out = Path(args.json_out)
    md_out = Path(args.md_out)
    json_out.parent.mkdir(parents=True, exist_ok=True)
    md_out.parent.mkdir(parents=True, exist_ok=True)
    json_out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    md_out.write_text(render_matrix_markdown(payload), encoding="utf-8", newline="\n")
    print(f"Wrote {json_out} and {md_out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
