#!/usr/bin/env python3
"""Phase 7C — Unified 4x2 Schedule Matrix, 8-External-App Fixed-Budget Suite,
Instrumentation Amplification Probe & Wide-vs-Narrow (P_casc+) Dirty-Seed Ablation.

Upgrades `bench/scale/run_phase6c_4x2_matrix.py` to resolve Audit items A6 & A7:
  1. Warmup / Sample / Exit Alignment:
     - Eliminates Phase 6C's `warmup=1` steady `Wall` vs. `warmup=0` cold `counters_cold`
       mismatch by defaulting `warmup=0, samples=1` identically across uninstrumented
       `timing`, `counters_aligned`, and `instrumentation_amp` runs. (Optional
       `--steady-warmup N` records a strictly separate timing-only steady series.)
  2. Same-Process Monotonic Wall-Clock Containment (Audit A6 hard gate):
     - Records `total_wall_ns_same_proc` (OS monotonic `time.perf_counter_ns()` bracketing
       the exact same diagnostic child process), `episode_wall_ns_same_proc` (sum of
       in-process `PHASE_US`), `gc_midrun_time_ns_same_proc`, and
       `gc_exit_cleanup_time_ns_same_proc` on the exact same clock in the exact same
       diagnostic process, hard-asserting (zero slack):
           gc_midrun_time_ns_same_proc + gc_exit_cleanup_time_ns_same_proc
             <= total_wall_ns_same_proc
       on every single run.
  3. Paired Instrumentation Amplification Measurement:
     - Dedicated counterbalanced `n_amp_pairs` batch comparing uninstrumented `_timed`
       vs. instrumented `_counters` (+ `TALQOR_GC_ROUND_LOG`) binaries under identical
       `(warmup, samples, env, pinned_core)` to report exact
       `counter_wall / uninstrumented_wall` with 95% paired BCa CI.
  4. `quad_edge_delaunay` Minor/Major Trigger Schedule Log:
     - Extracts and emits per-Minor/Major `alloc_idx`, live `L`, `S_new`, `S_old`,
       `minor_threshold_after`, `reclaimed_nodes`, and `pause_ns` explaining Base vs.
       DFS-FVS divergence (e.g., `8` vs `3` Minors, `7 == 7` Majors) in both JSON and
       Markdown.
  5. Pause Sample Count (`n_pause`) & Quantile Display Restriction:
     - Records `n_pause` and exact nearest-rank quantile estimator definition, and
       automatically restricts main-table display to `(n_pause, P50, Max)` when
       `n_pause < 20` (where `P95 == Max` identically under nearest-rank), to
       `(n_pause, P50, P95, Max)` when `20 <= n_pause < 100`, and full
       `(n_pause, P50, P95, P99, Max)` only when `n_pause >= 100`.
  6. Three Coverage Modes (`--mode all|matrix|external8|cascade_ablation`):
     - (a) `matrix`: Core 6 `4x2` schedule matrix workloads.
     - (b) `external8`: All 8 external applications under unified fixed memory budget,
           explicitly documenting BR backoff rule, byte/object threshold, exit cleanup
           boundary, and 95% paired BCa CIs.
     - (c) `cascade_ablation`: Standalone Wide Dirty-Seed (`P_r`, mode 2, Thm 3C) vs.
           Narrow Cascade Dirty-Seed (`P_casc+`, mode 0, Thm 4B) vs. Full-Drain
           (mode 1, Thm 3A) ablation (plus optional `P_casc`, mode 3 via
           `--include-narrow-nofilter`).
  7. Dual-Platform Support:
     - Windows Raptor Lake (`win_proc`, default E-core CPU 18, `PeakWorkingSetSize`).
     - Native Linux Sapphire Rapids Xeon 8470Q (`measure_rss_exec.c`, default core 206,
       `/proc/cpuinfo`, strict `standalone_linux_cross_platform=True` isolation; falls
       back to `taskset -c <cpu>` only when `--no-rss-wrapper` is explicitly requested).

Note on Phase 7C cascade ABI mapping (see `wide_dirty_seed_patch.md`):
  - `dirty-seed`      (ABI 0): Narrow `P_r^{casc+}` (Thm 4B, `kit/collector.cpp` mode 3)
  - `full-drain`      (ABI 1): Naive full-drain (Thm 3A, `kit/collector.cpp` mode 0)
  - `wide-dirty-seed` (ABI 2): Wide `P_r` (Thm 3C, `kit/collector.cpp` mode 1; matches
                               pre-Phase-7C `5d175cb` `dirty-seed` behavior)
  - `narrow-casc`     (ABI 3): Narrow `P_r^{casc}` without out-degree filter (mode 2)
"""
from __future__ import annotations

import argparse
import json
import math
import os
import platform
import re
import shutil
import socket
import statistics
import subprocess
import sys
import tempfile
import time
import types
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple


def _resolve_repo_root() -> Path:
    here = Path(__file__).resolve()
    for cand in (here.parent.parent.parent, Path.cwd(), Path(r"f:\projects\talqor")):
        if (cand / "bench" / "stats_paired_ci.py").is_file():
            return cand
    return here.parent.parent.parent


REPO_ROOT = _resolve_repo_root()
BENCH_DIR = REPO_ROOT / "bench"
SCALE_DIR = BENCH_DIR / "scale"
AWFY_DIR = BENCH_DIR / "awfy"
REAL_APP_DIR = BENCH_DIR / "real_app"
EXT_APP_DIR = BENCH_DIR / "real_app_external"
LINUX_ORC_DIR = BENCH_DIR / "linux_nim_orc"
RESULTS_DIR = SCALE_DIR / "results"
BUILD_DIR = SCALE_DIR / "build" / "phase7c_matrix_8ext"
RSS_WRAPPER_SRC = LINUX_ORC_DIR / "measure_rss_exec.c"
RSS_WRAPPER_MAX_FLOOR_KB = 2560

DEFAULT_WINDOWS_CPU = 18  # Intel i7-13700H non-HT E-core
DEFAULT_LINUX_CPU = 206   # Intel Xeon Platinum 8470Q isolated physical core

for _p in (str(BENCH_DIR), str(SCALE_DIR), str(AWFY_DIR), str(REAL_APP_DIR)):
    if _p not in sys.path and Path(_p).is_dir():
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

try:
    import win_proc  # type: ignore[import-not-found]
except Exception:
    win_proc = None

CHECKSUM_RE = re.compile(r"^CHECKSUM\s+([0-9]+)\s*$")
STATS_RE = re.compile(r"^STATS\s+([0-9 ]+)\s*$")
WALL_NS_RE = re.compile(r"^WALL_NS_SAME_PROC\s+([0-9]+)\s*$")

QUANTILE_ESTIMATOR_DEF = (
    "nearest-rank: sorted[min(n - 1, max(0, ceil((p / 100.0) * n) - 1))] over ns samples"
)
# Exact distinctness thresholds under nearest-rank ceil(p/100 * n) - 1:
#   P95 < Max requires ceil(0.95 * n) < n  =>  n >= 20
#   P99 < Max requires ceil(0.99 * n) < n  =>  n >= 100
MIN_N_PAUSE_FOR_P95 = 20
MIN_N_PAUSE_FOR_P99 = 100

SCHEDULE_POLICY_DOCUMENTATION: Dict[str, object] = {
    "br_adaptive_backoff_rule": {
        "source": "crates/talqor/src/runtime.rs:6763-6764,7556-7569,10143-10163",
        "initial_purple_threshold": 4096,
        "max_purple_threshold": 1_048_576,
        "live_scaled_formula": "live_scaled = max(floor(L / 2), 4096)",
        "post_collect_update": (
            "if reclaimed == 0: next = clamp(max(cur * 2, live_scaled), 4096, 1048576); "
            "elif 4 * reclaimed >= total_visited: "
            "next = clamp(max(floor(cur / 2), live_scaled), 4096, 1048576); "
            "else: next = clamp(max(cur, live_scaled), 4096, 1048576)"
        ),
    },
    "unified_fixed_budget_rule": {
        "source": "crates/talqor/src/runtime.rs:7480-7530,7658,8225,10610",
        "mechanism": (
            "When TALQOR_GC_BUDGET_BYTES > 0 or TALQOR_GC_BUDGET_OBJECTS > 0, both "
            "BR effective_gc_purple_threshold() and SSCC needs_minor / "
            "note_cycle_alloc_needs_major_with_policy are suppressed. Every collector "
            "fires PendingGcKind::Major strictly when cumulative cycle-capable bytes "
            "(or objects) since last GC >= budget and candidates (PURPLE_ROOTS or "
            "S_new + S_old) are non-empty."
        ),
    },
    "sscc_anti_inversion_rule": {
        "source": "crates/talqor/src/runtime_sscc.rs:101-170,486-512",
        "minor_threshold": "max(4096, floor(L / 2), adaptive_minor_threshold) clamped to 1048576",
        "major_threshold": "max(4096, min(b_maj, 1048576), L_base, floor(2 * L / 3))",
        "w_nonempty_backstop": "max(1048576, w_only_live_base) when S_old == 0 and S_new != 0",
    },
    "exit_cleanup_boundary": (
        "Each workload calls explicit gc_collect() at episode end (round log "
        "trigger='explicit', last round) and/or runtime shutdown executes "
        "talqor_gc_collect_exit_cleanup() (trigger='exit'). Mid-run automatic "
        "collections (trigger='auto' or non-final 'explicit') are strictly separated "
        "from exit cleanup."
    ),
    "cascade_abi_mapping": {
        "dirty-seed": {"abi": 0, "spec": "Thm 4B P_r^{casc+}", "collector_cpp_mode": 3},
        "full-drain": {"abi": 1, "spec": "Thm 3A full drain", "collector_cpp_mode": 0},
        "wide-dirty-seed": {
            "abi": 2,
            "spec": "Thm 3C wide P_r (matches pre-Phase-7C 5d175cb dirty-seed)",
            "collector_cpp_mode": 1,
        },
        "narrow-casc": {
            "abi": 3,
            "spec": "Thm 4B P_r^{casc} (no out-degree filter)",
            "collector_cpp_mode": 2,
        },
    },
}


# ---------------------------------------------------------------------------
# Workload & Cell Specifications (Core 6 + All 8 External Apps)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class MatrixWorkloadSpec:
    workload_id: str
    name: str
    kind: str  # "scale" | "real_app" | "external"
    provenance: str
    category: str  # "acyclic" | "cyclic"
    suites: Tuple[str, ...]  # subset of ("core_4x2", "external_8", "cascade_ablation")
    source_path: Path
    full_args: Tuple[int, ...]
    quick_args: Tuple[int, ...]
    budget_bytes_full: int
    budget_bytes_quick: int
    budget_objects_full: int
    budget_objects_quick: int
    expect_midrun_collects: bool = True
    expect_midrun_reclamation: bool = True
    param_names: Tuple[str, ...] = ()
    external_citation: str = ""


MATRIX_WORKLOADS: Tuple[MatrixWorkloadSpec, ...] = (
    # --- Core 6 (4x2 matrix; matches Phase 6C args/budgets verbatim) ---
    MatrixWorkloadSpec(
        workload_id="cyclic_mixed_graph",
        name="CyclicMixedGraph",
        kind="scale",
        provenance="synthetic_scale",
        category="cyclic",
        suites=("core_4x2", "cascade_ablation"),
        source_path=SCALE_DIR / "talqor" / "cyclic_mixed_graph.tq",
        full_args=(200_000, 5),
        quick_args=(50_000, 5),
        budget_bytes_full=2 * 1024 * 1024,
        budget_bytes_quick=512 * 1024,
        budget_objects_full=45_000,
        budget_objects_quick=12_000,
        param_names=("n", "epochs"),
    ),
    MatrixWorkloadSpec(
        workload_id="cyclic_figure8_split",
        name="CyclicFigure8Split",
        kind="scale",
        provenance="synthetic_scale",
        category="cyclic",
        suites=("core_4x2", "cascade_ablation"),
        source_path=SCALE_DIR / "talqor" / "cyclic_figure8_split.tq",
        full_args=(100_000, 3),
        quick_args=(10_000, 3),
        budget_bytes_full=1 * 1024 * 1024,
        budget_bytes_quick=128 * 1024,
        budget_objects_full=25_000,
        budget_objects_quick=3_000,
        param_names=("n", "epochs"),
    ),
    MatrixWorkloadSpec(
        workload_id="ir_opt_engine",
        name="ir_opt_engine (in-house)",
        kind="real_app",
        provenance="in_house_real_app",
        category="cyclic",
        suites=("core_4x2", "cascade_ablation"),
        source_path=REAL_APP_DIR / "ir_opt_engine.tq",
        full_args=(50_000, 50, 50, 3),
        quick_args=(10_000, 50, 50, 4),
        budget_bytes_full=16 * 1024 * 1024,
        budget_bytes_quick=4 * 1024 * 1024,
        budget_objects_full=150_000,
        budget_objects_quick=35_000,
        param_names=("n", "rho_write_pct", "survival_pct", "epochs"),
    ),
    MatrixWorkloadSpec(
        workload_id="acyclic_llist",
        name="AcyclicLList",
        kind="scale",
        provenance="synthetic_scale",
        category="acyclic",
        suites=("core_4x2",),
        source_path=SCALE_DIR / "talqor" / "acyclic_llist.tq",
        full_args=(100_000, 4),
        quick_args=(10_000, 4),
        budget_bytes_full=2 * 1024 * 1024,
        budget_bytes_quick=256 * 1024,
        budget_objects_full=50_000,
        budget_objects_quick=5_000,
        expect_midrun_collects=False,
        expect_midrun_reclamation=False,
        param_names=("n", "epochs"),
    ),
    MatrixWorkloadSpec(
        workload_id="acyclic_rbtree",
        name="AcyclicRBTree",
        kind="scale",
        provenance="synthetic_scale",
        category="acyclic",
        suites=("core_4x2",),
        source_path=SCALE_DIR / "talqor" / "acyclic_rbtree.tq",
        full_args=(500_000, 2),
        quick_args=(50_000, 2),
        budget_bytes_full=8 * 1024 * 1024,
        budget_bytes_quick=1 * 1024 * 1024,
        budget_objects_full=125_000,
        budget_objects_quick=15_000,
        expect_midrun_reclamation=False,
        param_names=("n", "epochs"),
    ),
    # --- All 8 External Applications (quad_edge is in both core_4x2 and external_8) ---
    MatrixWorkloadSpec(
        workload_id="quad_edge_delaunay",
        name="quad_edge_delaunay (external)",
        kind="external",
        provenance="external_fixed_input",
        category="cyclic",
        suites=("core_4x2", "external_8", "cascade_ablation"),
        source_path=EXT_APP_DIR / "quad_edge_delaunay.tq",
        full_args=(1500, 500, 50, 6),
        quick_args=(600, 250, 50, 6),
        budget_bytes_full=4 * 1024 * 1024,
        budget_bytes_quick=1 * 1024 * 1024,
        budget_objects_full=40_000,
        budget_objects_quick=12_000,
        param_names=("initial_sites", "batch_sites", "survival_pct", "epochs"),
        external_citation="Guibas & Stolfi (TOG '85); Devillers (SoCG '99)",
    ),
    MatrixWorkloadSpec(
        workload_id="jolden_health",
        name="jolden_health (external)",
        kind="external",
        provenance="external_fixed_input",
        category="cyclic",
        suites=("external_8", "cascade_ablation"),
        source_path=EXT_APP_DIR / "jolden_health.tq",
        full_args=(5, 600, 19950301),
        quick_args=(4, 400, 19950301),
        # Phase 6C footprint: full=10.13 MB / 187,965 allocs; quick=1.70 MB / 31,591 allocs.
        budget_bytes_full=2 * 1024 * 1024,
        budget_bytes_quick=512 * 1024,
        budget_objects_full=40_000,
        budget_objects_quick=10_000,
        expect_midrun_reclamation=False,
        param_names=("max_level", "max_time", "seed"),
        external_citation="Rogers et al. (TOPLAS '95); Cahoon & McKinley (PACT '01)",
    ),
    MatrixWorkloadSpec(
        workload_id="jolden_mst",
        name="jolden_mst (external)",
        kind="external",
        provenance="external_fixed_input",
        category="cyclic",
        suites=("external_8", "cascade_ablation"),
        source_path=EXT_APP_DIR / "jolden_mst.tq",
        full_args=(256, 64, 6, 19950302),
        quick_args=(128, 32, 4, 19950302),
        # Phase 6C footprint: full=6.15 MB / 139,902 allocs; quick=1.27 MB / 29,042 allocs.
        budget_bytes_full=2 * 1024 * 1024,
        budget_bytes_quick=512 * 1024,
        budget_objects_full=40_000,
        budget_objects_quick=10_000,
        expect_midrun_reclamation=False,
        param_names=("num_verts", "avg_degree", "epochs", "seed"),
        external_citation="Rogers et al. (TOPLAS '95); Cahoon & McKinley (PACT '01)",
    ),
    MatrixWorkloadSpec(
        workload_id="jolden_perimeter",
        name="jolden_perimeter (external)",
        kind="external",
        provenance="external_fixed_input",
        category="cyclic",
        suites=("external_8", "cascade_ablation"),
        source_path=EXT_APP_DIR / "jolden_perimeter.tq",
        full_args=(10, 4, 10, 19950303),
        quick_args=(9, 4, 8, 19950303),
        # Phase 6C footprint: full=15.05 MB / 144,765 allocs; quick=7.03 MB / 67,605 allocs.
        budget_bytes_full=4 * 1024 * 1024,
        budget_bytes_quick=2 * 1024 * 1024,
        budget_objects_full=40_000,
        budget_objects_quick=20_000,
        expect_midrun_reclamation=False,
        param_names=("max_level", "num_shapes", "epochs", "seed"),
        external_citation="Rogers et al. (TOPLAS '95); Samet (1982)",
    ),
    MatrixWorkloadSpec(
        workload_id="splay_parent_cache",
        name="splay_parent_cache (external)",
        kind="external",
        provenance="external_fixed_input",
        category="cyclic",
        suites=("external_8", "cascade_ablation"),
        source_path=EXT_APP_DIR / "splay_parent_cache.tq",
        full_args=(4096, 16384, 120000, 19850701),
        quick_args=(1024, 4096, 40000, 19850701),
        # Phase 6C footprint: full=2.09 MB / 32,689 allocs; quick=0.66 MB / 10,271 allocs.
        budget_bytes_full=512 * 1024,
        budget_bytes_quick=256 * 1024,
        budget_objects_full=8_000,
        budget_objects_quick=3_000,
        param_names=("capacity", "key_space", "ops", "seed"),
        external_citation="Sleator & Tarjan (JACM '85)",
    ),
    MatrixWorkloadSpec(
        workload_id="jolden_tsp",
        name="jolden_tsp (external)",
        kind="external",
        provenance="external_fixed_input",
        category="cyclic",
        suites=("external_8", "cascade_ablation"),
        source_path=EXT_APP_DIR / "jolden_tsp.tq",
        full_args=(2047, 6, 2, 19950701),
        quick_args=(1023, 5, 2, 19950701),
        # Phase 6C footprint: full=0.26 MB / 3,012 allocs; quick=0.14 MB / 1,653 allocs.
        budget_bytes_full=64 * 1024,
        budget_bytes_quick=32 * 1024,
        budget_objects_full=800,
        budget_objects_quick=400,
        expect_midrun_reclamation=False,
        param_names=("num_cities", "epochs", "two_opt_passes", "seed"),
        external_citation="Carlisle & Rogers (PPoPP '95)",
    ),
    MatrixWorkloadSpec(
        workload_id="cdcl_watched_sat",
        name="cdcl_watched_sat (external)",
        kind="external",
        provenance="external_fixed_input",
        category="cyclic",
        suites=("external_8", "cascade_ablation"),
        source_path=EXT_APP_DIR / "cdcl_watched_sat.tq",
        full_args=(18, 65, 6, 20010618),
        quick_args=(15, 60, 6, 20010618),
        # Phase 6C footprint: full=1.89 MB / 25,015 allocs; quick=1.47 MB / 19,453 allocs.
        budget_bytes_full=512 * 1024,
        budget_bytes_quick=256 * 1024,
        budget_objects_full=6_000,
        budget_objects_quick=4_000,
        param_names=("num_instances", "sat_vars", "php_holes", "seed"),
        external_citation="Moskewicz et al. (DAC '01)",
    ),
    MatrixWorkloadSpec(
        workload_id="dynamic_pagerank",
        name="dynamic_pagerank (external)",
        kind="external",
        provenance="external_fixed_input",
        category="cyclic",
        suites=("external_8", "cascade_ablation"),
        source_path=EXT_APP_DIR / "dynamic_pagerank.tq",
        full_args=(1800, 400, 6, 80, 14, 19991101),
        quick_args=(1200, 250, 6, 60, 12, 19991101),
        # Phase 6C footprint: full=3.71 MB / 56,437 allocs; quick=2.53 MB / 38,889 allocs.
        budget_bytes_full=1 * 1024 * 1024,
        budget_bytes_quick=512 * 1024,
        budget_objects_full=15_000,
        budget_objects_quick=10_000,
        param_names=("init_nodes", "batch_nodes", "epochs", "evict_pct", "pr_iters", "seed"),
        external_citation="Page et al. (1999); Barabasi & Albert (1999)",
    ),
)

WORKLOAD_BY_ID: Dict[str, MatrixWorkloadSpec] = {w.workload_id: w for w in MATRIX_WORKLOADS}
CORE_6_IDS: Tuple[str, ...] = tuple(w.workload_id for w in MATRIX_WORKLOADS if "core_4x2" in w.suites)
EXTERNAL_8_IDS: Tuple[str, ...] = tuple(w.workload_id for w in MATRIX_WORKLOADS if "external_8" in w.suites)
CASCADE_ABLATION_IDS: Tuple[str, ...] = tuple(
    w.workload_id for w in MATRIX_WORKLOADS if "cascade_ablation" in w.suites
)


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
    # Column 1: Unified Fixed Memory Budget (uses narrow P_casc+ default for dirty-seed;
    # wide P_r is evaluated in the standalone cascade ablation & optional coupled anchor).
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
        row_label="SSCC Base + Narrow P_casc+ (Thm 4B)",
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
        row_label="SSCC DFS-FVS + Narrow P_casc+",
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
    # Column 2: Collector-Adaptive Schedule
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
        row_label="SSCC Base + Narrow P_casc+ (Thm 4B)",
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
        row_label="SSCC DFS-FVS + Narrow P_casc+",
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
    row_label="SSCC Base + Wide P_r (Legacy Coupled Ref)",
    col_id="legacy_coupled_ref",
    col_label="Legacy Coupled 2*|S_old|",
    binary_key="sscc_base",
    build_flags=("--cycle-collector=sscc", "--sscc-adj=csr", "--sscc-elision=full"),
    env_overrides=(
        ("TALQOR_SSCC_CASCADE", "wide-dirty-seed"),
        ("TALQOR_SSCC_MAJOR_BUDGET_MODE", "coupled"),
        ("TALQOR_SSCC_MINOR_BACKOFF", "0"),
    ),
    uses_unified_budget=False,
    is_sscc=True,
)

# Standalone Wide vs. Narrow (P_casc+) vs. Full-Drain cascade ablation cells
CASCADE_ABLATION_CELLS: Tuple[MatrixCellSpec, ...] = (
    MatrixCellSpec(
        cell_id="cascade_wide_dirty__unified_budget",
        row_id="sscc_wide_dirty",
        row_label="SSCC Base + Wide Dirty-Seed P_r (Thm 3C, mode=2)",
        col_id="unified_fixed_budget",
        col_label="Unified Fixed Memory Budget",
        binary_key="sscc_base",
        build_flags=("--cycle-collector=sscc", "--sscc-adj=csr", "--sscc-elision=full"),
        env_overrides=(
            ("TALQOR_SSCC_CASCADE", "wide-dirty-seed"),
            ("TALQOR_SSCC_MAJOR_BUDGET_MODE", "coupled"),
            ("TALQOR_SSCC_MINOR_BACKOFF", "0"),
        ),
        uses_unified_budget=True,
        is_sscc=True,
    ),
    MatrixCellSpec(
        cell_id="cascade_narrow_plus__unified_budget",
        row_id="sscc_narrow_plus",
        row_label="SSCC Base + Narrow P_casc+ (Thm 4B, mode=0)",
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
        cell_id="cascade_full_drain__unified_budget",
        row_id="sscc_full_drain",
        row_label="SSCC Base + Naive Full-Drain (Thm 3A, mode=1)",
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
)

CASCADE_NARROW_NOFILTER_CELL = MatrixCellSpec(
    cell_id="cascade_narrow_casc__unified_budget",
    row_id="sscc_narrow_casc",
    row_label="SSCC Base + Narrow P_casc (Thm 4B, mode=3)",
    col_id="unified_fixed_budget",
    col_label="Unified Fixed Memory Budget",
    binary_key="sscc_base",
    build_flags=("--cycle-collector=sscc", "--sscc-adj=csr", "--sscc-elision=full"),
    env_overrides=(
        ("TALQOR_SSCC_CASCADE", "narrow-casc"),
        ("TALQOR_SSCC_MAJOR_BUDGET_MODE", "coupled"),
        ("TALQOR_SSCC_MINOR_BACKOFF", "0"),
    ),
    uses_unified_budget=True,
    is_sscc=True,
)


# ---------------------------------------------------------------------------
# Pause Quantiles, Same-Process Wall Containment & QuadEdge Schedule Log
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


def _quantile_ns(sorted_ns: Sequence[int], pct: float) -> int:
    if not sorted_ns:
        return 0
    n = len(sorted_ns)
    idx = min(n - 1, max(0, math.ceil((pct / 100.0) * n) - 1))
    return int(sorted_ns[idx])


def summarize_pause_quantiles(pauses_ns: Sequence[int]) -> Dict[str, object]:
    """Compute pause summary with explicit `n_pause`, estimator definition, and
    automatic main-table display restriction when `n_pause` cannot distinguish P95/P99."""
    s = sorted(int(x) for x in pauses_ns)
    n = len(s)
    p50_ns = _quantile_ns(s, 50.0)
    p95_ns = _quantile_ns(s, 95.0)
    p99_ns = _quantile_ns(s, 99.0)
    max_ns = s[-1] if n else 0
    p50_ms = round(p50_ns / 1e6, 3)
    p95_ms = round(p95_ns / 1e6, 3)
    p99_ms = round(p99_ns / 1e6, 3)
    max_ms = round(max_ns / 1e6, 3)
    p95_eligible = n >= MIN_N_PAUSE_FOR_P95
    p99_eligible = n >= MIN_N_PAUSE_FOR_P99
    if n == 0:
        display_mode = "empty"
        display_str = "n=0 (—)"
    elif p99_eligible:
        display_mode = "full"
        display_str = f"n={n}: P50={p50_ms:.2f} / P95={p95_ms:.2f} / P99={p99_ms:.2f} / Max={max_ms:.2f}"
    elif p95_eligible:
        display_mode = "p50_p95_max"
        display_str = f"n={n}: P50={p50_ms:.2f} / P95={p95_ms:.2f} / Max={max_ms:.2f}"
    else:
        display_mode = "p50_max_only"
        display_str = f"n={n}: P50={p50_ms:.2f} / Max={max_ms:.2f}"
    return {
        "n_pause": n,
        "quantile_estimator": QUANTILE_ESTIMATOR_DEF,
        "p95_distinct_eligible": p95_eligible,
        "p99_distinct_eligible": p99_eligible,
        "display_mode": display_mode,
        "display_str": display_str,
        "pause_p50_ns": p50_ns,
        "pause_p95_ns": p95_ns,
        "pause_p99_ns": p99_ns,
        "pause_max_ns": max_ns,
        "pause_p50_ms": p50_ms,
        "pause_p95_ms": p95_ms,
        "pause_p99_ms": p99_ms,
        "pause_max_ms": max_ms,
    }


def assert_same_proc_wall_containment(
    *,
    mid_gc_ns: int,
    exit_gc_ns: int,
    total_wall_ns_same_proc: int,
    label: str,
) -> None:
    """Hard Audit A6 invariant: on the exact same clock in the exact same diagnostic
    process, `mid_gc_same_proc + exit_same_proc <= total_wall_same_proc` (zero slack)."""
    if total_wall_ns_same_proc < 0 or mid_gc_ns < 0 or exit_gc_ns < 0:
        raise AssertionError(
            f"{label}: negative timing component "
            f"(mid={mid_gc_ns} ns, exit={exit_gc_ns} ns, wall={total_wall_ns_same_proc} ns)"
        )
    if mid_gc_ns + exit_gc_ns > total_wall_ns_same_proc:
        raise AssertionError(
            f"{label}: Audit A6 same-process wall violation: "
            f"mid_gc_same_proc ({mid_gc_ns} ns) + exit_same_proc ({exit_gc_ns} ns) "
            f"= {mid_gc_ns + exit_gc_ns} ns > total_wall_same_proc ({total_wall_ns_same_proc} ns)"
        )


def decompose_midrun_vs_exit_cleanup(
    rounds: Sequence[Mapping[str, object]],
    counters: Mapping[str, object],
    *,
    total_wall_ns_same_proc: Optional[int] = None,
    episode_wall_ns_same_proc: Optional[int] = None,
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
        pq = summarize_pause_quantiles(pauses)
        nv = sum(_int(r, "nodes_visited") for r in items)
        ev = sum(_int(r, "edges_visited") for r in items)
        rep = sum(_int(r, "repeated_node_visits") for r in items)
        rn = sum(_int(r, "reclaimed_nodes") for r in items)
        rb = sum(_int(r, "reclaimed_bytes") for r in items)
        casc = sum(_int(r, "cascade_rounds") for r in items)
        return {
            "count": len(items),
            "n_pause": pq["n_pause"],
            "minor_count": sum(1 for r in items if r.get("kind") == "minor"),
            "major_count": sum(1 for r in items if r.get("kind") == "major"),
            "br_count": sum(1 for r in items if r.get("kind") == "br"),
            "gc_time_ns": sum(pauses),
            "gc_time_ms": round(sum(pauses) / 1e6, 3),
            "nodes_visited": nv,
            "edges_visited": ev,
            "scanned_v_plus_e": nv + ev,
            "repeated_node_visits": rep,
            "reclaimed_nodes": rn,
            "reclaimed_bytes": rb,
            "reclaimed_mb": round(rb / (1024.0 * 1024.0), 3),
            "cascade_rounds_total": casc,
            "quantile_estimator": pq["quantile_estimator"],
            "p95_distinct_eligible": pq["p95_distinct_eligible"],
            "p99_distinct_eligible": pq["p99_distinct_eligible"],
            "pause_display_mode": pq["display_mode"],
            "pause_display_str": pq["display_str"],
            "pause_p50_ms": pq["pause_p50_ms"],
            "pause_p95_ms": pq["pause_p95_ms"],
            "pause_p99_ms": pq["pause_p99_ms"],
            "pause_max_ms": pq["pause_max_ms"],
            "alloc_indices": [_int(r, "alloc_idx") for r in items],
        }

    mid = _agg(midrun_rounds)
    ext = _agg(exit_rounds)
    tot = _agg(rounds)
    total_recl_bytes = int(mid["reclaimed_bytes"]) + int(ext["reclaimed_bytes"])
    midrun_share = (
        round(100.0 * int(mid["reclaimed_bytes"]) / total_recl_bytes, 2)
        if total_recl_bytes > 0
        else 0.0
    )
    mid_ns_cnt = int(counters.get("gc_midrun_time_ns", 0))
    exit_ns_cnt = int(counters.get("gc_exit_cleanup_time_ns", 0))

    out: Dict[str, object] = {
        "midrun": mid,
        "exit_cleanup": ext,
        "total": tot,
        "purple_enqueued": int(counters.get("purple_enqueued", 0)),
        "midrun_reclaimed_share_pct": midrun_share,
        "runtime_counter_split": {
            "gc_midrun_collects": int(counters.get("gc_midrun_collects", 0)),
            "gc_midrun_time_ns": mid_ns_cnt,
            "gc_midrun_time_ms": round(mid_ns_cnt / 1e6, 3),
            "gc_midrun_pause_p50_ms": round(int(counters.get("gc_midrun_pause_p50_ns", 0)) / 1e6, 3),
            "gc_midrun_pause_p95_ms": round(int(counters.get("gc_midrun_pause_p95_ns", 0)) / 1e6, 3),
            "gc_midrun_pause_p99_ms": round(int(counters.get("gc_midrun_pause_p99_ns", 0)) / 1e6, 3),
            "gc_midrun_max_pause_ms": round(int(counters.get("gc_midrun_max_pause_ns", 0)) / 1e6, 3),
            "gc_midrun_nodes_visited": int(counters.get("gc_midrun_nodes_visited", 0)),
            "gc_midrun_edges_visited": int(counters.get("gc_midrun_edges_visited", 0)),
            "gc_midrun_reclaimed_bytes": int(counters.get("gc_midrun_reclaimed_bytes", 0)),
            "gc_exit_cleanup_collects": int(counters.get("gc_exit_cleanup_collects", 0)),
            "gc_exit_cleanup_time_ns": exit_ns_cnt,
            "gc_exit_cleanup_time_ms": round(exit_ns_cnt / 1e6, 3),
            "gc_exit_cleanup_max_pause_ms": round(int(counters.get("gc_exit_cleanup_max_pause_ns", 0)) / 1e6, 3),
            "gc_exit_cleanup_nodes_visited": int(counters.get("gc_exit_cleanup_nodes_visited", 0)),
            "gc_exit_cleanup_edges_visited": int(counters.get("gc_exit_cleanup_edges_visited", 0)),
            "gc_exit_cleanup_reclaimed_bytes": int(counters.get("gc_exit_cleanup_reclaimed_bytes", 0)),
        },
        "rounds_total": n_rounds,
    }
    if total_wall_ns_same_proc is not None:
        out["total_wall_ns_same_proc"] = int(total_wall_ns_same_proc)
        out["gc_midrun_time_ns_same_proc"] = mid_ns_cnt
        out["gc_exit_cleanup_time_ns_same_proc"] = exit_ns_cnt
        out["same_proc_wall_slack_ns"] = int(total_wall_ns_same_proc) - (mid_ns_cnt + exit_ns_cnt)
        out["same_proc_gc_share_pct"] = (
            round(100.0 * (mid_ns_cnt + exit_ns_cnt) / total_wall_ns_same_proc, 2)
            if total_wall_ns_same_proc > 0
            else 0.0
        )
    if episode_wall_ns_same_proc is not None:
        out["episode_wall_ns_same_proc"] = int(episode_wall_ns_same_proc)
        out["episode_bound_ok"] = (mid_ns_cnt + exit_ns_cnt) <= int(episode_wall_ns_same_proc)
    return out


def verify_unified_budget_4way_alignment(
    split_by_cell: Mapping[str, Mapping[str, object]],
    *,
    keys: Sequence[str] = (
        "br__unified_budget",
        "sscc_base_dirty__unified_budget",
        "sscc_fvs_dirty__unified_budget",
        "sscc_base_fulldrain__unified_budget",
    ),
    expect_midrun_collects: bool = True,
    expect_reclamation: bool = True,
) -> Dict[str, object]:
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
    has_midrun = (len(alloc_idx_map[ref_k]) > 0) if expect_midrun_collects else True
    has_recl = (recl_nodes_map[ref_k] > 0) if expect_reclamation else True
    return {
        "checked": True,
        "aligned": bool(alloc_aligned and recl_aligned and has_midrun),
        "alloc_indices_identical": alloc_aligned,
        "midrun_reclaimed_identical": recl_aligned,
        "has_midrun_collects": has_midrun,
        "has_midrun_reclamation": has_recl,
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
        "base_midrun_minors": b_mid["minor_count"],
        "fvs_midrun_minors": f_mid["minor_count"],
        "base_midrun_majors": b_mid["major_count"],
        "fvs_midrun_majors": f_mid["major_count"],
        "majors_equal": same_maj,
        "base_alloc_indices": b_mid["alloc_indices"],
        "fvs_alloc_indices": f_mid["alloc_indices"],
    }


def build_quad_edge_schedule_log(
    counters_by_cell: Mapping[str, Mapping[str, object]],
) -> Dict[str, object]:
    """Emit structured per-Minor/Major `alloc_idx`, live `L`, and threshold log for
    `quad_edge_delaunay` explaining Base vs. DFS-FVS divergence (e.g. 8 vs 3 Minors, 7 == 7 Majors)."""
    def _extract_rows(cid: str) -> List[Dict[str, object]]:
        entry = counters_by_cell.get(cid)
        if not isinstance(entry, Mapping):
            return []
        rows: List[Dict[str, object]] = []
        for r in entry.get("rounds") or []:
            rows.append({
                "gc_seq": int(r.get("gc_seq", 0)),
                "kind": str(r.get("kind", "")),
                "trigger": str(r.get("trigger", "")),
                "alloc_idx": int(r.get("alloc_idx", 0)),
                "live_before": int(r.get("live_before", 0)),
                "s_new_before": int(r.get("s_new_before", 0)),
                "s_old_before": int(r.get("s_old_before", 0)),
                "s_new_after": int(r.get("s_new_after", 0)),
                "s_old_after": int(r.get("s_old_after", 0)),
                "minor_threshold_after": int(r.get("minor_threshold_after", 0)),
                "reclaimed_nodes": int(r.get("reclaimed_nodes", 0)),
                "reclaimed_bytes": int(r.get("reclaimed_bytes", 0)),
                "cascade_rounds": int(r.get("cascade_rounds", 0)),
                "pause_ms": round(int(r.get("pause_ns", 0)) / 1e6, 3),
            })
        return rows

    base_id = "sscc_base_dirty__adaptive"
    fvs_id = "sscc_fvs_dirty__adaptive"
    br_id = "br__adaptive"
    base_rows = _extract_rows(base_id)
    fvs_rows = _extract_rows(fvs_id)
    br_rows = _extract_rows(br_id)

    def _counts(rows: Sequence[Mapping[str, object]]) -> Tuple[int, int]:
        mid = [r for i, r in enumerate(rows) if str(r["trigger"]) == "auto" or (str(r["trigger"]) == "explicit" and i < len(rows) - 1)]
        return (
            sum(1 for r in mid if r["kind"] == "minor"),
            sum(1 for r in mid if r["kind"] == "major"),
        )

    b_min, b_maj = _counts(base_rows)
    f_min, f_maj = _counts(fvs_rows)
    div_round: Optional[int] = None
    for br_r, fv_r in zip(base_rows, fvs_rows):
        if (
            br_r["kind"] != fv_r["kind"]
            or br_r["alloc_idx"] != fv_r["alloc_idx"]
            or br_r["live_before"] != fv_r["live_before"]
        ):
            div_round = int(br_r["gc_seq"])
            break
    if div_round is None and len(base_rows) != len(fvs_rows):
        div_round = min(len(base_rows), len(fvs_rows)) + 1

    return {
        "base_cell_id": base_id,
        "fvs_cell_id": fvs_id,
        "base_midrun_minors": b_min,
        "fvs_midrun_minors": f_min,
        "base_midrun_majors": b_maj,
        "fvs_midrun_majors": f_maj,
        "first_divergence_gc_seq": div_round,
        "explanation": (
            "DFS-FVS compresses S_old after Major GC, so subsequent writes hit "
            "unwitnessed vertices and fill |S_new| faster, triggering extra Minor GCs "
            "(which alter L and L_base — see Audit A3 / Theorem 5.10)."
        ),
        "rounds_by_cell": {
            base_id: base_rows,
            fvs_id: fvs_rows,
            br_id: br_rows,
        },
    }


# ---------------------------------------------------------------------------
# Dual-Platform Environment, Linux `measure_rss_exec`, Build & Execution
# ---------------------------------------------------------------------------

def resolve_platform(requested: str) -> str:
    if requested in ("windows", "linux"):
        return requested
    return "windows" if sys.platform == "win32" else "linux"


def build_linux_rss_wrapper(
    build_dir: Path,
    env: Mapping[str, str],
    *,
    prebuilt_bin: Optional[Path] = None,
) -> Tuple[Path, Dict[str, object]]:
    if prebuilt_bin is not None:
        wrapper = prebuilt_bin
        if not wrapper.is_file():
            raise RuntimeError(f"--rss-wrapper-bin not found: {wrapper}")
    else:
        if not RSS_WRAPPER_SRC.is_file():
            raise RuntimeError(f"Missing RSS wrapper source: {RSS_WRAPPER_SRC}")
        build_dir.mkdir(parents=True, exist_ok=True)
        wrapper = build_dir / "measure_rss_exec"
        if not wrapper.is_file() or wrapper.stat().st_mtime < RSS_WRAPPER_SRC.stat().st_mtime:
            cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
            if not cc:
                raise RuntimeError("No C compiler found on PATH to compile measure_rss_exec.c")
            cp = subprocess.run(
                [cc, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-o", str(wrapper), str(RSS_WRAPPER_SRC)],
                env=dict(env), capture_output=True, text=True, check=False,
            )
            if cp.returncode != 0:
                raise RuntimeError(f"Failed to compile measure_rss_exec.c:\n{cp.stdout}\n{cp.stderr}")
    cp = subprocess.run([str(wrapper), "--self-test"], env=dict(env), capture_output=True, text=True, check=False)
    if cp.returncode != 0:
        raise RuntimeError(f"measure_rss_exec --self-test failed:\n{cp.stdout}\n{cp.stderr}")
    meta = json.loads(cp.stdout.strip().splitlines()[-1])
    rss_kb = int(meta.get("ru_maxrss_kb", -1))
    if not (0 < rss_kb < RSS_WRAPPER_MAX_FLOOR_KB):
        raise RuntimeError(f"measure_rss_exec floor out of bounds: {rss_kb} KB")
    return wrapper, meta


def probe_host_metadata(plat: str, cpu_id: Optional[int]) -> Dict[str, object]:
    meta: Dict[str, object] = {
        "platform_mode": plat,
        "sys_platform": sys.platform,
        "os_release": platform.platform(),
        "machine": platform.machine(),
        "hostname": socket.gethostname(),
        "python_version": platform.python_version(),
        "logical_cpus": os.cpu_count(),
        "pinned_cpu": cpu_id,
    }
    if plat == "linux" and Path("/proc/cpuinfo").is_file():
        for line in Path("/proc/cpuinfo").read_text(encoding="utf-8", errors="replace").splitlines():
            if line.lower().startswith("model name"):
                meta["cpu_model"] = line.split(":", 1)[1].strip()
                break
    return meta


@dataclass(frozen=True)
class UnifiedProcResult:
    stdout: str
    stderr: str
    proc_wall_ns: int
    peak_rss_bytes: Optional[int]
    affinity_verified: bool
    rss_source: str


def run_pinned_proc(
    cmd: Sequence[str],
    *,
    cwd: Path,
    env: Mapping[str, str],
    plat: str,
    timeout_sec: float,
    label: str,
    win_cpu_mask: Optional[int],
    linux_cpu_id: Optional[int],
    linux_rss_wrapper: Optional[Path],
) -> UnifiedProcResult:
    """Execute one child OS process on Windows (`win_proc`) or Linux Xeon
    (`measure_rss_exec` / `taskset`) while measuring exact monotonic process wall ns."""
    if plat == "windows" and win_proc is not None:
        t0_ns = time.perf_counter_ns()
        res = win_proc.run_process(
            list(cmd),
            cwd=cwd,
            env=env,
            timeout_sec=timeout_sec,
            label=label,
            cpu_affinity_mask=win_cpu_mask,
            measure_job_rss=False,
        )
        wall_ns = time.perf_counter_ns() - t0_ns
        return UnifiedProcResult(
            stdout=res.stdout,
            stderr=res.stderr,
            proc_wall_ns=max(wall_ns, int(round(res.elapsed_sec * 1e9))),
            peak_rss_bytes=res.peak_rss_bytes,
            affinity_verified=bool(res.affinity_verified),
            rss_source="win32_peak_working_set",
        )

    if plat == "linux" and linux_rss_wrapper is not None:
        with tempfile.TemporaryDirectory(prefix="talqor_7c_rss_") as meta_dir:
            meta_path = Path(meta_dir) / "meta.json"
            wrapped = [str(linux_rss_wrapper), "--meta-file", str(meta_path)]
            if linux_cpu_id is not None:
                wrapped.extend(["--core", str(linux_cpu_id)])
            wrapped.extend(["--", *cmd])
            t0_ns = time.perf_counter_ns()
            cp = subprocess.run(
                wrapped, cwd=str(cwd), env=dict(env),
                capture_output=True, text=True, encoding="utf-8", errors="replace",
                timeout=timeout_sec, check=False,
            )
            wall_ns = time.perf_counter_ns() - t0_ns
            if not meta_path.is_file():
                raise RuntimeError(f"{label}: measure_rss_exec wrote no meta (rc={cp.returncode}):\n{cp.stderr}")
            rss_meta = json.loads(meta_path.read_text(encoding="utf-8"))
            rc = int(rss_meta.get("exit_code", cp.returncode))
            if rc != 0:
                raise RuntimeError(f"{label} failed (rc={rc}):\n{cp.stdout}\n{cp.stderr}")
            rss_kb = int(rss_meta.get("ru_maxrss_kb", -1))
            return UnifiedProcResult(
                stdout=cp.stdout,
                stderr=cp.stderr,
                proc_wall_ns=wall_ns,
                peak_rss_bytes=rss_kb * 1024 if rss_kb > 0 else None,
                affinity_verified=(linux_cpu_id is not None),
                rss_source="measure_rss_exec",
            )

    wrapped = (
        ["taskset", "-c", str(linux_cpu_id), *cmd]
        if (plat == "linux" and linux_cpu_id is not None and shutil.which("taskset"))
        else list(cmd)
    )
    t0_ns = time.perf_counter_ns()
    cp = subprocess.run(
        wrapped, cwd=str(cwd), env=dict(env),
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        timeout=timeout_sec, check=False,
    )
    wall_ns = time.perf_counter_ns() - t0_ns
    if cp.returncode != 0:
        raise RuntimeError(f"{label} failed (rc={cp.returncode}):\n{cp.stdout}\n{cp.stderr}")
    return UnifiedProcResult(
        stdout=cp.stdout,
        stderr=cp.stderr,
        proc_wall_ns=wall_ns,
        peak_rss_bytes=None,
        affinity_verified=(plat == "linux" and linux_cpu_id is not None and bool(shutil.which("taskset"))),
        rss_source="none",
    )


def build_workload_args(
    wl: MatrixWorkloadSpec, *, samples: int, warmup: int, quick: bool
) -> List[str]:
    wargs = wl.quick_args if quick else wl.full_args
    return [str(samples), str(warmup), *(str(x) for x in wargs)]


def parse_workload_output(
    wl: MatrixWorkloadSpec, stdout: str, expected_samples: int, label: str
) -> Tuple[float, Dict[str, List[float]], Optional[int], Optional[int]]:
    explicit_wall_ns: Optional[int] = None
    for raw in stdout.splitlines():
        mw = WALL_NS_RE.match(raw.strip())
        if mw:
            explicit_wall_ns = int(mw.group(1))
    if wl.kind == "scale":
        phases = parse_scale_output(stdout, expected_samples, label)
        return float(statistics.median(phases["total"])), phases, None, explicit_wall_ns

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
    return float(statistics.median(phases["total"])), phases, checksum, explicit_wall_ns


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
    plat: str,
) -> Tuple[Path, float, int]:
    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    suffix = "_counters" if with_counters else "_timed"
    ext = ".exe" if plat == "windows" else ""
    out_exe = BUILD_DIR / f"{wl.workload_id}_{binary_key}_{backend}{suffix}{ext}"
    if warm_build and out_exe.is_file():
        return out_exe, 0.0, out_exe.stat().st_size
    if out_exe.is_file():
        out_exe.unlink()

    cmd = [
        str(talqor_bin), "build", str(wl.source_path),
        f"--backend={backend}", "-O2", *build_flags, "-o", str(out_exe),
    ]
    if backend == "llvm" and use_thinlto:
        cmd.append("--thinlto")
    if with_counters:
        cmd.append("--runtime-counters-json")

    t0 = time.perf_counter()
    cp = subprocess.run(
        cmd, cwd=str(REPO_ROOT), env=dict(env),
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        timeout=timeout_sec, check=False,
    )
    elapsed = time.perf_counter() - t0
    if cp.returncode != 0 or not out_exe.is_file():
        raise RuntimeError(f"Build failed for {out_exe.name} (rc={cp.returncode}):\n{cp.stdout}\n{cp.stderr}")
    return out_exe, elapsed, out_exe.stat().st_size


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
    plat: str,
    samples: int,
    warmup: int,
    quick: bool,
    budget_unit: str,
    n_pairs: int,
    order: str,
    win_cpu_mask: Optional[int],
    linux_cpu_id: Optional[int],
    linux_rss_wrapper: Optional[Path],
    timeout_sec: float,
    allow_underpowered: bool,
    tag: str = "7c",
) -> Dict[str, object]:
    wl_args = build_workload_args(wl, samples=samples, warmup=warmup, quick=quick)
    cmds_by_id: Dict[str, List[str]] = {}
    envs_by_id: Dict[str, Dict[str, str]] = {}
    for c in cells:
        cmd = [str(timed_binaries[c.binary_key]), *wl_args]
        spci.assert_uninstrumented_cmd(cmd, label=f"{tag}:{wl.workload_id}:{c.cell_id}")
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
    values_by_cell: Dict[str, List[float]] = {c.cell_id: [] for c in cells}
    rss_by_cell: Dict[str, List[Optional[int]]] = {c.cell_id: [] for c in cells}
    checksum_ref: Optional[int] = None
    slot_rows: List[Dict[str, object]] = []

    for slot in schedule:
        cid = slot.config_id
        run_label = f"{tag}:{wl.workload_id}[p={slot.pair_index},{cid}]"
        res = run_pinned_proc(
            cmds_by_id[cid], cwd=wl.source_path.parent, env=envs_by_id[cid],
            plat=plat, timeout_sec=timeout_sec, label=run_label,
            win_cpu_mask=win_cpu_mask, linux_cpu_id=linux_cpu_id,
            linux_rss_wrapper=linux_rss_wrapper,
        )
        total_us, _phases, checksum, _ = parse_workload_output(wl, res.stdout, samples, run_label)
        if checksum is not None:
            if checksum_ref is None:
                checksum_ref = checksum
            elif checksum != checksum_ref:
                raise RuntimeError(f"{run_label}: checksum mismatch {checksum} != {checksum_ref}")
        values_by_cell[cid].append(total_us)
        rss_by_cell[cid].append(res.peak_rss_bytes)
        slot_rows.append({
            "global_index": slot.global_index,
            "pair_index": slot.pair_index,
            "position_in_pair": slot.position_in_pair,
            "cell_id": cid,
            "total_us": round(total_us, 4),
            "proc_wall_ns": res.proc_wall_ns,
            "peak_rss_bytes": res.peak_rss_bytes,
            "rss_source": res.rss_source,
            "affinity_verified": res.affinity_verified,
        })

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

    described = {cid: spci.describe_samples(v) for cid, v in values_by_cell.items()}
    out: Dict[str, object] = {
        "workload_id": wl.workload_id,
        "workload_name": wl.name,
        "samples": samples,
        "warmup": warmup,
        "n_pairs": n_pairs,
        "order": order,
        "instrumented": False,
        "checksum": checksum_ref,
        "all_affinity_verified": all(bool(r["affinity_verified"]) for r in slot_rows),
        "values_by_cell_us": values_by_cell,
        "described_by_cell_us": described,
        "peak_rss_by_cell": rss_summary,
        "slots": slot_rows,
    }
    for cid, desc in described.items():
        rss_rec = rss_summary.get(cid) or {}
        mean_val = float(desc["mean"])
        cv_pct = round(100.0 * float(desc["stdev"]) / mean_val, 2) if mean_val > 0.0 else 0.0
        out[cid] = {
            "geomean_ms": round(float(desc["geomean"]) / 1000.0, 4),
            "median_ms": round(float(desc["median"]) / 1000.0, 4),
            "cv_pct": cv_pct,
            "peak_rss_mb": rss_rec.get("median_mb"),
            "peak_rss_max_mb": rss_rec.get("max_mb"),
        }
    return out


def run_same_proc_diagnostic(
    wl: MatrixWorkloadSpec,
    cell: MatrixCellSpec,
    counter_exe: Path,
    base_env: Mapping[str, str],
    *,
    plat: str,
    samples: int,
    warmup: int,
    quick: bool,
    budget_unit: str,
    win_cpu_mask: Optional[int],
    linux_cpu_id: Optional[int],
    linux_rss_wrapper: Optional[Path],
    timeout_sec: float,
) -> Dict[str, object]:
    """Run one instrumented diagnostic + round-log process with aligned `(samples, warmup)`
    and hard-assert `mid_gc_same_proc + exit_same_proc <= total_wall_ns_same_proc`."""
    wl_args = build_workload_args(wl, samples=samples, warmup=warmup, quick=quick)
    with tempfile.TemporaryDirectory(prefix="talqor_7c_rounds_") as td:
        round_log_path = Path(td) / f"{wl.workload_id}_{cell.cell_id}.jsonl"
        env = build_cell_runtime_env(
            base_env, cell, wl, quick=quick, budget_unit=budget_unit, round_log_path=round_log_path
        )
        label = f"diag:{wl.workload_id}:{cell.cell_id}"
        res = run_pinned_proc(
            [str(counter_exe), *wl_args], cwd=wl.source_path.parent, env=env,
            plat=plat, timeout_sec=timeout_sec, label=label,
            win_cpu_mask=win_cpu_mask, linux_cpu_id=linux_cpu_id,
            linux_rss_wrapper=linux_rss_wrapper,
        )
        _, phases, checksum, explicit_wall_ns = parse_workload_output(wl, res.stdout, samples, label)
        counters = parse_counters_output(res.stdout, res.stderr, label)
        if not counters:
            raise RuntimeError(f"{label}: missing RUNTIME_COUNTERS_JSON on stderr:\n{res.stderr}")
        if cell.is_sscc and int(counters.get("purple_enqueued", 0)) != 0:
            raise RuntimeError(
                f"{label}: SSCC invariant violation purple_enqueued={counters.get('purple_enqueued')}"
            )
        wall_ns_same_proc = explicit_wall_ns if explicit_wall_ns is not None else res.proc_wall_ns
        wall_clock_src = "in_proc_explicit_ns" if explicit_wall_ns is not None else "os_perf_counter_ns"
        episode_wall_ns = int(round(sum(phases["total"]) * 1000.0))
        mid_ns = int(counters.get("gc_midrun_time_ns", 0))
        exit_ns = int(counters.get("gc_exit_cleanup_time_ns", 0))
        assert_same_proc_wall_containment(
            mid_gc_ns=mid_ns,
            exit_gc_ns=exit_ns,
            total_wall_ns_same_proc=wall_ns_same_proc,
            label=label,
        )
        rounds = parse_gc_round_log(round_log_path)
        split = decompose_midrun_vs_exit_cleanup(
            rounds,
            counters,
            total_wall_ns_same_proc=wall_ns_same_proc,
            episode_wall_ns_same_proc=episode_wall_ns,
        )
        return {
            "cell_id": cell.cell_id,
            "instrumented": True,
            "samples": samples,
            "warmup": warmup,
            "checksum": checksum,
            "wall_clock_source": wall_clock_src,
            "total_wall_ns_same_proc": wall_ns_same_proc,
            "episode_wall_ns_same_proc": episode_wall_ns,
            "gc_midrun_time_ns_same_proc": mid_ns,
            "gc_exit_cleanup_time_ns_same_proc": exit_ns,
            "same_proc_wall_ok": True,
            "peak_rss_bytes_instrumented": res.peak_rss_bytes,
            "counters": counters,
            "midrun_exit_split": split,
            "rounds": rounds,
        }


def run_instrumentation_amplification_pair(
    wl: MatrixWorkloadSpec,
    cell: MatrixCellSpec,
    timed_exe: Path,
    counter_exe: Path,
    base_env: Mapping[str, str],
    *,
    plat: str,
    samples: int,
    warmup: int,
    quick: bool,
    budget_unit: str,
    n_amp_pairs: int,
    win_cpu_mask: Optional[int],
    linux_cpu_id: Optional[int],
    linux_rss_wrapper: Optional[Path],
    timeout_sec: float,
) -> Dict[str, object]:
    """Paired uninstrumented vs. instrumented (+ round log) measurement quantifying
    exact `counter_wall / uninstrumented_wall` amplification factor."""
    wl_args = build_workload_args(wl, samples=samples, warmup=warmup, quick=quick)
    uninst_cmd = [str(timed_exe), *wl_args]
    spci.assert_uninstrumented_cmd(uninst_cmd, label=f"amp_off:{wl.workload_id}:{cell.cell_id}")
    inst_cmd = [str(counter_exe), *wl_args]
    schedule = spci.build_paired_schedule(
        ["off", "on"], n_amp_pairs, order="counterbalanced", min_pairs=1, allow_underpowered=True
    )
    ep_off: List[float] = []
    ep_on: List[float] = []
    proc_off: List[float] = []
    proc_on: List[float] = []
    with tempfile.TemporaryDirectory(prefix="talqor_7c_amp_") as td:
        env_off = build_cell_runtime_env(
            base_env, cell, wl, quick=quick, budget_unit=budget_unit, round_log_path=None
        )
        for slot in schedule:
            is_on = slot.config_id == "on"
            env = (
                build_cell_runtime_env(
                    base_env, cell, wl, quick=quick, budget_unit=budget_unit,
                    round_log_path=Path(td) / f"amp_p{slot.pair_index}.jsonl",
                )
                if is_on
                else env_off
            )
            res = run_pinned_proc(
                inst_cmd if is_on else uninst_cmd,
                cwd=wl.source_path.parent, env=env, plat=plat, timeout_sec=timeout_sec,
                label=f"amp:{wl.workload_id}:{cell.cell_id}[p={slot.pair_index},{slot.config_id}]",
                win_cpu_mask=win_cpu_mask, linux_cpu_id=linux_cpu_id,
                linux_rss_wrapper=linux_rss_wrapper,
            )
            total_us, _, _, _ = parse_workload_output(wl, res.stdout, samples, "amp")
            if is_on:
                ep_on.append(total_us)
                proc_on.append(res.proc_wall_ns / 1000.0)
            else:
                ep_off.append(total_us)
                proc_off.append(res.proc_wall_ns / 1000.0)

    ep_cmp = spci.summarize_paired_comparison(
        ep_off, ep_on, baseline_name="uninstrumented", candidate_name="instrumented",
        unit="us", allow_underpowered=True,
    )
    proc_cmp = spci.summarize_paired_comparison(
        proc_off, proc_on, baseline_name="uninstrumented_proc", candidate_name="instrumented_proc",
        unit="us", allow_underpowered=True,
    )
    return {
        "cell_id": cell.cell_id,
        "n_amp_pairs": n_amp_pairs,
        "samples": samples,
        "warmup": warmup,
        "uninstrumented_episode_geomean_ms": round(spci.describe_samples(ep_off)["geomean"] / 1000.0, 3),
        "instrumented_episode_geomean_ms": round(spci.describe_samples(ep_on)["geomean"] / 1000.0, 3),
        "episode_amp_ratio_geomean": round(float(ep_cmp["paired_ratio_cand_over_base"]["geomean"]), 4),
        "episode_amp_ci95_bca": ep_cmp["paired_ratio_cand_over_base"].get("ci95_bootstrap_bca"),
        "proc_amp_ratio_geomean": round(float(proc_cmp["paired_ratio_cand_over_base"]["geomean"]), 4),
        "proc_amp_ci95_bca": proc_cmp["paired_ratio_cand_over_base"].get("ci95_bootstrap_bca"),
        "episode_comparison": ep_cmp,
        "proc_comparison": proc_cmp,
    }


# ---------------------------------------------------------------------------
# Markdown Rendering
# ---------------------------------------------------------------------------

def render_phase7c_markdown(payload: Mapping[str, object]) -> str:
    meta = payload["meta"]
    lines = [
        "# Phase 7C — Unified Schedule Matrix, 8-External-App Fixed Budget & Cascade Ablation",
        "",
        f"- **Generated (UTC)**: `{meta['generated_utc']}`",
        f"- **Platform**: `{meta['platform']}` (`{meta['platform_mode']}`, `{meta['machine']}`, pinned_cpu=`{meta['pinned_cpu']}`, rss=`{meta['rss_method']}`)",
        f"- **Talqor binary**: `{meta['talqor_bin']}` (`{meta['talqor_version']}`, ThinLTO=`{meta['thinlto']}`)",
        f"- **Aligned Protocol**: `samples={meta['samples']}`, `warmup={meta['warmup']}`, `n_pairs={meta['n_pairs']}`, `n_amp_pairs={meta['n_amp_pairs']}`, `budget_unit={meta['budget_unit']}`, `order={meta['order']}`",
        f"- **Quantile Estimator**: `{QUANTILE_ESTIMATOR_DEF}` (`P95` requires `n_pause >= {MIN_N_PAUSE_FOR_P95}`; `P99` requires `n_pause >= {MIN_N_PAUSE_FOR_P99}`; otherwise main table restricts display to `(n_pause, P50, Max)`).",
        "- **Same-Process Containment Gate**: Hard-asserted `gc_midrun_time_ns_same_proc + gc_exit_cleanup_time_ns_same_proc <= total_wall_ns_same_proc` (zero slack) on every diagnostic process.",
        "",
        "## Scheduling Policy Specification",
        "",
        f"- **BR Adaptive Backoff**: `{SCHEDULE_POLICY_DOCUMENTATION['br_adaptive_backoff_rule']['post_collect_update']}` (`initial=4096`, `max=1048576`).",
        f"- **Unified Fixed Budget**: {SCHEDULE_POLICY_DOCUMENTATION['unified_fixed_budget_rule']['mechanism']}",
        f"- **Exit Cleanup Boundary**: {SCHEDULE_POLICY_DOCUMENTATION['exit_cleanup_boundary']}",
        "",
    ]

    if payload.get("workloads"):
        lines.extend([
            "## 4×2 Matrix & 8-External-App Results (Aligned `warmup`/`samples`, Same-Proc Wall Containment Verified)",
            "",
            "| Workload | Suites | Col | Row | Uninst Wall Geo (ms) | Ratio vs BR-in-Col [95% BCa CI] | Amp (`on/off`) | Diag Wall Same-Proc (ms) | Mid GC Same-Proc (ms) | Exit Same-Proc (ms) | Mid Pause (restricted by `n_pause`) | Mid `|V|+|E|` | Mid Recl (MB / %) | Peak RSS (MB) |",
            "|---|---|---|---|---:|---|---:|---:|---:|---:|---|---:|---:|---:|",
        ])
        all_cells = (*PRIMARY_4X2_CELLS, LEGACY_COUPLED_ANCHOR)
        for wid, wdata in payload["workloads"].items():
            timing = wdata["timing"]
            pairs = wdata["paired_comparisons"]
            cnt_map = wdata["counters_aligned"]
            amp_map = wdata.get("instrumentation_overhead", {})
            suites_str = ",".join(wdata.get("suites", ()))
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
                diag = cnt_map[cid]
                sp = diag["midrun_exit_split"]
                m = sp["midrun"]
                e = sp["exit_cleanup"]
                amp_val = amp_map.get(cid, {}).get("episode_amp_ratio_geomean")
                amp_str = f"{amp_val:.3f}x" if isinstance(amp_val, (int, float)) else "—"
                lines.append(
                    f"| `{wdata['workload_name']}` | `{suites_str}` | `{cell.col_id}` | `{cell.row_label}` "
                    f"| {geo_ms:.2f} | {ratio_str} | {amp_str} "
                    f"| {diag['total_wall_ns_same_proc'] / 1e6:.2f} "
                    f"| {m['gc_time_ns'] / 1e6:.2f} "
                    f"| {e['gc_time_ns'] / 1e6:.2f} "
                    f"| {m['pause_display_str']} | {m['scanned_v_plus_e']:,} "
                    f"| {m['reclaimed_mb']:.2f} ({sp['midrun_reclaimed_share_pct']:.1f}%) | {rss_str} |"
                )

    qe_log = payload.get("quad_edge_schedule_log")
    if isinstance(qe_log, Mapping):
        lines.extend([
            "",
            "## `quad_edge_delaunay` Per-Minor/Major Schedule Log (Base vs. DFS-FVS)",
            "",
            f"- **Mid-run Minors**: Base=`{qe_log['base_midrun_minors']}`, FVS=`{qe_log['fvs_midrun_minors']}` | **Mid-run Majors**: Base=`{qe_log['base_midrun_majors']}`, FVS=`{qe_log['fvs_midrun_majors']}` | **First divergence `gc_seq`**: `{qe_log['first_divergence_gc_seq']}`",
            f"- {qe_log['explanation']}",
            "",
            "| Cell | `gc_seq` | Kind | Trigger | `alloc_idx` | Live `L` | `S_new` | `S_old` | `thr_after` | Reclaimed | Pause (ms) |",
            "|---|---:|---|---|---:|---:|---:|---:|---:|---:|---:|",
        ])
        for cid, rows in qe_log.get("rounds_by_cell", {}).items():
            for r in rows:
                lines.append(
                    f"| `{cid}` | {r['gc_seq']} | `{r['kind']}` | `{r['trigger']}` | {r['alloc_idx']} "
                    f"| {r['live_before']} | {r['s_new_before']} | {r['s_old_before']} "
                    f"| {r['minor_threshold_after']} | {r['reclaimed_nodes']} | {r['pause_ms']:.2f} |"
                )

    if payload.get("cascade_ablation"):
        lines.extend([
            "",
            "## Standalone Cascade Ablation: Wide `P_r` (mode 2) vs. Narrow `P_casc+` (mode 0) vs. Full-Drain (mode 1)",
            "",
            "| Workload | Aligned | `P_casc+ / Wide P_r` [95% BCa CI] | `Wide P_r / FullDrain` [95% BCa CI] | `P_casc+ / FullDrain` [95% BCa CI] | Rounds (`W / N+ / F`) | Mid `|V|+|E|` (`W / N+ / F`) |",
            "|---|---|---|---|---|---|---|",
        ])
        for wid, cdata in payload["cascade_ablation"].items():
            pairs = cdata["paired_comparisons"]
            splits = cdata["midrun_exit_splits"]
            def _fc(k: str) -> str:
                return spci.format_ratio_ci(pairs[k], kind="ratio", ci="bca") if k in pairs else "—"
            w_m = splits["cascade_wide_dirty__unified_budget"]["midrun"]
            n_m = splits["cascade_narrow_plus__unified_budget"]["midrun"]
            f_m = splits["cascade_full_drain__unified_budget"]["midrun"]
            lines.append(
                f"| `{cdata['workload_name']}` | `{cdata['alignment']['aligned']}` "
                f"| {_fc('cascade_narrow_plus__unified_budget_vs_cascade_wide_dirty__unified_budget')} "
                f"| {_fc('cascade_wide_dirty__unified_budget_vs_cascade_full_drain__unified_budget')} "
                f"| {_fc('cascade_narrow_plus__unified_budget_vs_cascade_full_drain__unified_budget')} "
                f"| {w_m['cascade_rounds_total']} / {n_m['cascade_rounds_total']} / {f_m['cascade_rounds_total']} "
                f"| {w_m['scanned_v_plus_e']:,} / {n_m['scanned_v_plus_e']:,} / {f_m['scanned_v_plus_e']:,} |"
            )

    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Built-in Unit Self-Test (zero benchmark execution)
# ---------------------------------------------------------------------------

def _run_self_test() -> int:
    # 1. Pause quantile restriction thresholds
    q5 = summarize_pause_quantiles([10_000_000, 20_000_000, 30_000_000, 40_000_000, 50_000_000])
    assert q5["n_pause"] == 5 and q5["display_mode"] == "p50_max_only" and q5["p95_distinct_eligible"] is False
    assert "P95" not in q5["display_str"] and "P99" not in q5["display_str"]
    q20 = summarize_pause_quantiles([i * 1_000_000 for i in range(1, 21)])
    assert q20["display_mode"] == "p50_p95_max" and q20["p95_distinct_eligible"] is True and q20["p99_distinct_eligible"] is False
    q100 = summarize_pause_quantiles([i * 1_000_000 for i in range(1, 101)])
    assert q100["display_mode"] == "full" and q100["p99_distinct_eligible"] is True

    # 2. Same-process wall containment (zero slack)
    assert_same_proc_wall_containment(mid_gc_ns=100, exit_gc_ns=50, total_wall_ns_same_proc=150, label="exact")
    try:
        assert_same_proc_wall_containment(mid_gc_ns=100, exit_gc_ns=51, total_wall_ns_same_proc=150, label="over_1ns")
    except AssertionError:
        pass
    else:
        raise AssertionError("Expected AssertionError for 1 ns overflow")

    # 3. Suite registries cover all 6 core + all 8 external apps
    assert len(CORE_6_IDS) == 6
    assert len(EXTERNAL_8_IDS) == 8
    assert "quad_edge_delaunay" in CORE_6_IDS and "quad_edge_delaunay" in EXTERNAL_8_IDS

    # 4. Decompose + alignment + anti-inversion + quad_edge schedule log (8 vs 3 Minors, 7 == 7 Majors)
    def _mk_r(seq: int, kind: str, trig: str, alloc: int, live: int, pause_ns: int) -> Dict[str, object]:
        return {
            "gc_seq": seq, "kind": kind, "trigger": trig, "alloc_idx": alloc,
            "live_before": live, "s_new_before": 100, "s_old_before": 50,
            "s_new_after": 0, "s_old_after": 50, "minor_threshold_after": 8192,
            "nodes_visited": 1000, "edges_visited": 2000, "repeated_node_visits": 10,
            "reclaimed_nodes": 100, "reclaimed_bytes": 6400, "cascade_rounds": 1, "pause_ns": pause_ns,
        }

    base_qe = [
        _mk_r(1, "minor", "auto", 4098, 4098, 3_000_000),
        _mk_r(2, "minor", "auto", 12290, 12290, 9_000_000),
        _mk_r(3, "major", "auto", 12291, 12287, 11_000_000),
        _mk_r(4, "minor", "auto", 24987, 24574, 18_000_000),
        *[_mk_r(5 + i, "major", "auto", 30000 + i * 15000, 25000, 30_000_000) for i in range(6)],
        _mk_r(11, "major", "explicit", 129655, 14928, 20_000_000),
    ]
    fvs_qe = [
        _mk_r(1, "minor", "auto", 4098, 4098, 3_000_000),
        _mk_r(2, "minor", "auto", 12290, 12290, 10_000_000),
        _mk_r(3, "major", "auto", 12291, 12287, 12_000_000),
        *[_mk_r(4 + i * 2, "minor", "auto", 20000 + i * 15000, 21000, 20_000_000) for i in range(6)],
        *[_mk_r(5 + i * 2, "major", "auto", 30000 + i * 15000, 23000, 26_000_000) for i in range(6)],
        _mk_r(16, "major", "explicit", 129655, 22360, 28_000_000),
    ]
    qe_log = build_quad_edge_schedule_log({
        "sscc_base_dirty__adaptive": {"rounds": base_qe},
        "sscc_fvs_dirty__adaptive": {"rounds": fvs_qe},
        "br__adaptive": {"rounds": base_qe},
    })
    assert qe_log["base_midrun_minors"] == 3 and qe_log["fvs_midrun_minors"] == 8
    assert qe_log["base_midrun_majors"] == 7 and qe_log["fvs_midrun_majors"] == 7
    assert qe_log["first_divergence_gc_seq"] == 4

    cnt = {
        "gc_midrun_collects": 10, "gc_midrun_time_ns": 221_000_000,
        "gc_exit_cleanup_collects": 1, "gc_exit_cleanup_time_ns": 20_000_000,
    }
    sp = decompose_midrun_vs_exit_cleanup(
        base_qe, cnt, total_wall_ns_same_proc=300_000_000, episode_wall_ns_same_proc=290_000_000
    )
    assert sp["same_proc_wall_slack_ns"] == 59_000_000 and sp["episode_bound_ok"] is True
    assert sp["midrun"]["n_pause"] == 10 and sp["midrun"]["pause_display_mode"] == "p50_max_only"

    # 5. Cascade ablation env wiring distinguishes wide (mode 2) vs narrow P_casc+ (mode 0) vs full-drain (mode 1)
    wl_qe = WORKLOAD_BY_ID["quad_edge_delaunay"]
    e_wide = build_cell_runtime_env({}, CASCADE_ABLATION_CELLS[0], wl_qe, quick=False, budget_unit="bytes")
    e_narrow = build_cell_runtime_env({}, CASCADE_ABLATION_CELLS[1], wl_qe, quick=False, budget_unit="bytes")
    e_full = build_cell_runtime_env({}, CASCADE_ABLATION_CELLS[2], wl_qe, quick=False, budget_unit="bytes")
    e_nf = build_cell_runtime_env({}, CASCADE_NARROW_NOFILTER_CELL, wl_qe, quick=False, budget_unit="bytes")
    assert e_wide["TALQOR_SSCC_CASCADE"] == "wide-dirty-seed"
    assert e_narrow["TALQOR_SSCC_CASCADE"] == "dirty-seed"
    assert e_full["TALQOR_SSCC_CASCADE"] == "full-drain"
    assert e_nf["TALQOR_SSCC_CASCADE"] == "narrow-casc"
    assert e_wide["TALQOR_GC_BUDGET_BYTES"] == str(wl_qe.budget_bytes_full)

    # 6. Markdown rendering smoke check
    md = render_phase7c_markdown({
        "meta": {
            "generated_utc": "2026-12-21T00:00:00+00:00", "platform": "test", "platform_mode": "windows",
            "machine": "AMD64", "pinned_cpu": 18, "rss_method": "win32_peak_working_set",
            "talqor_bin": "talqor", "talqor_version": "1.8.0", "thinlto": True,
            "samples": 1, "warmup": 0, "n_pairs": 30, "n_amp_pairs": 5,
            "budget_unit": "bytes", "order": "counterbalanced",
        },
        "workloads": {},
        "quad_edge_schedule_log": qe_log,
        "cascade_ablation": {},
    })
    assert "Base=`3`, FVS=`8`" in md and "Base=`7`, FVS=`7`" in md
    assert "nearest-rank" in md and "gc_midrun_time_ns_same_proc" in md

    print("run_phase7c_matrix_and_8ext self-test: PASS")
    return 0


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(
        description="Phase 7C unified 4x2 matrix, 8-external-app fixed-budget, and wide-vs-narrow cascade runner."
    )
    p.add_argument("--mode", choices=("all", "matrix", "external8", "cascade_ablation"), default="all")
    p.add_argument("--workloads", default="", help="Optional comma-separated workload IDs overriding --mode selection.")
    p.add_argument("--budget-unit", choices=("bytes", "objects"), default="bytes")
    p.add_argument("--include-coupled-anchor", action="store_true")
    p.add_argument("--include-narrow-nofilter", action="store_true", help="Also run P_casc (mode=3) in cascade ablation.")
    p.add_argument("--quick", action="store_true")
    p.add_argument("--n-pairs", type=int, default=30)
    p.add_argument("--n-amp-pairs", type=int, default=5, help="Paired uninstrumented vs instrumented amplification runs.")
    p.add_argument("--allow-underpowered", action="store_true")
    p.add_argument("--order", choices=("counterbalanced", "fixed"), default="counterbalanced")
    p.add_argument("--samples", type=int, default=1)
    p.add_argument("--warmup", type=int, default=0, help="Aligned warmup for timing, diagnostics, and amplification (default: 0).")
    p.add_argument("--steady-warmup", type=int, default=0, help="Optional extra steady-state timing-only series warmup (0=off).")
    p.add_argument("--build-workers", type=int, default=4)
    p.add_argument("--backend", choices=("llvm", "cranelift"), default="llvm")
    p.add_argument("--no-lto", action="store_true")
    p.add_argument("--warm-build", action="store_true")
    p.add_argument("--platform", choices=("auto", "windows", "linux"), default="auto")
    p.add_argument("--talqor-bin", default=str(DEFAULT_TALQOR_BIN))
    p.add_argument("--vcvars", default=str(DEFAULT_VCVARS))
    p.add_argument("--core-profile", choices=("p_core", "e_core", "none"), default="e_core")
    p.add_argument("--explicit-cpu", type=int, default=None)
    p.add_argument("--rss-wrapper-bin", default="", help="Prebuilt Linux measure_rss_exec binary.")
    p.add_argument("--no-rss-wrapper", action="store_true", help="Disable Linux measure_rss_exec (fallback to taskset).")
    p.add_argument("--max-sibling-util", type=float, default=5.0)
    p.add_argument("--timeout", type=float, default=600.0)
    p.add_argument("--json-out", default=str(RESULTS_DIR / "phase7c_matrix_and_8ext_latest.json"))
    p.add_argument("--md-out", default=str(RESULTS_DIR / "phase7c_matrix_and_8ext_latest.md"))
    p.add_argument("--dry-run", action="store_true")
    p.add_argument("--self-test", action="store_true")
    return p.parse_args()


def main() -> int:
    args = parse_args()
    if args.self_test:
        return _run_self_test()

    plat = resolve_platform(args.platform)
    wanted = [x.strip() for x in args.workloads.split(",") if x.strip()]
    if wanted:
        selected_matrix = [WORKLOAD_BY_ID[w] for w in wanted] if args.mode in ("all", "matrix", "external8") else []
        selected_cascade = [WORKLOAD_BY_ID[w] for w in wanted] if args.mode in ("all", "cascade_ablation") else []
    else:
        if args.mode == "all":
            selected_matrix = list(MATRIX_WORKLOADS)
            selected_cascade = [WORKLOAD_BY_ID[w] for w in CASCADE_ABLATION_IDS]
        elif args.mode == "matrix":
            selected_matrix = [WORKLOAD_BY_ID[w] for w in CORE_6_IDS]
            selected_cascade = []
        elif args.mode == "external8":
            selected_matrix = [WORKLOAD_BY_ID[w] for w in EXTERNAL_8_IDS]
            selected_cascade = []
        else:
            selected_matrix = []
            selected_cascade = [WORKLOAD_BY_ID[w] for w in CASCADE_ABLATION_IDS]

    matrix_cells: Tuple[MatrixCellSpec, ...] = (
        (*PRIMARY_4X2_CELLS, LEGACY_COUPLED_ANCHOR) if args.include_coupled_anchor else PRIMARY_4X2_CELLS
    )
    cascade_cells: Tuple[MatrixCellSpec, ...] = (
        (*CASCADE_ABLATION_CELLS, CASCADE_NARROW_NOFILTER_CELL)
        if args.include_narrow_nofilter
        else CASCADE_ABLATION_CELLS
    )

    if args.dry_run:
        print(json.dumps({
            "schema_version": 3,
            "experiment": "phase7c_matrix_8ext_and_cascade_ablation",
            "platform_mode": plat,
            "mode": args.mode,
            "budget_unit": args.budget_unit,
            "samples": args.samples,
            "warmup": args.warmup,
            "steady_warmup": args.steady_warmup,
            "n_pairs": args.n_pairs,
            "n_amp_pairs": args.n_amp_pairs,
            "quantile_estimator": QUANTILE_ESTIMATOR_DEF,
            "matrix_cells": [c.cell_id for c in matrix_cells],
            "cascade_cells": [c.cell_id for c in cascade_cells],
            "matrix_workloads": [
                {
                    "id": w.workload_id,
                    "suites": list(w.suites),
                    "args": list(w.quick_args if args.quick else w.full_args),
                    "budget_bytes": w.budget_bytes_quick if args.quick else w.budget_bytes_full,
                    "budget_objects": w.budget_objects_quick if args.quick else w.budget_objects_full,
                }
                for w in selected_matrix
            ],
            "cascade_workloads": [w.workload_id for w in selected_cascade],
            "schedule_policy_documentation": SCHEDULE_POLICY_DOCUMENTATION,
        }, indent=2))
        return 0

    talqor_bin = Path(args.talqor_bin).resolve()
    if not talqor_bin.is_file():
        raise FileNotFoundError(f"Talqor binary not found: {talqor_bin}")

    base_env = dict(os.environ)
    if plat == "windows":
        base_env = load_msvc_llvm_env(vcvars_path=Path(args.vcvars), llvm_bin_dir=DEFAULT_LLVM_BIN_DIR)
    thinlto_ok, _ = has_thinlto_runtime(talqor_bin)
    use_thinlto = (not args.no_lto) and (args.backend == "llvm") and bool(thinlto_ok)
    talqor_ver = query_version([str(talqor_bin), "version"], env=base_env)

    win_cpu_mask: Optional[int] = None
    linux_cpu_id: Optional[int] = None
    linux_rss_wrapper: Optional[Path] = None
    rss_wrapper_self_test: Optional[Dict[str, object]] = None
    rss_method = "none"
    pinned_cpu: Optional[int] = args.explicit_cpu

    if plat == "windows" and win_proc is not None:
        core_info = spci.select_pinned_core(
            core_profile=args.core_profile,
            explicit_cpu=args.explicit_cpu if args.explicit_cpu is not None else DEFAULT_WINDOWS_CPU,
            max_sibling_util_pct=args.max_sibling_util,
        )
        win_cpu_mask = core_info.get("mask") if isinstance(core_info.get("mask"), int) else None
        pinned_cpu = core_info.get("cpu_index") if isinstance(core_info.get("cpu_index"), int) else pinned_cpu
        rss_method = "win32_peak_working_set"
    elif plat == "linux":
        linux_cpu_id = args.explicit_cpu if args.explicit_cpu is not None else DEFAULT_LINUX_CPU
        pinned_cpu = linux_cpu_id
        if not args.no_rss_wrapper:
            prebuilt = Path(args.rss_wrapper_bin) if args.rss_wrapper_bin else None
            linux_rss_wrapper, rss_wrapper_self_test = build_linux_rss_wrapper(
                BUILD_DIR, base_env, prebuilt_bin=prebuilt
            )
            rss_method = "measure_rss_exec"

    # Deduplicate builds across matrix + cascade workloads
    needed_bins_by_wl: Dict[str, Dict[str, Tuple[str, ...]]] = {}
    wl_objects: Dict[str, MatrixWorkloadSpec] = {}
    for wl in selected_matrix:
        wl_objects[wl.workload_id] = wl
        bm = needed_bins_by_wl.setdefault(wl.workload_id, {})
        for c in matrix_cells:
            bm.setdefault(c.binary_key, c.build_flags)
    for wl in selected_cascade:
        wl_objects[wl.workload_id] = wl
        bm = needed_bins_by_wl.setdefault(wl.workload_id, {})
        for c in cascade_cells:
            bm.setdefault(c.binary_key, c.build_flags)

    build_jobs = [
        (wid, wl_objects[wid], bkey, bflags, with_cnt)
        for wid, bm in needed_bins_by_wl.items()
        for bkey, bflags in bm.items()
        for with_cnt in (False, True)
    ]

    def _run_build(job: Tuple[str, MatrixWorkloadSpec, str, Tuple[str, ...], bool]):
        wid, wl, bkey, bflags, with_cnt = job
        exe, bsec, bsize = build_workload_binary(
            talqor_bin, wl, bkey, bflags,
            backend=args.backend, use_thinlto=use_thinlto, with_counters=with_cnt,
            env=base_env, timeout_sec=args.timeout, warm_build=args.warm_build, plat=plat,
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

    workloads_out: Dict[str, object] = {}
    quad_edge_schedule_log: Optional[Dict[str, object]] = None
    for wl in selected_matrix:
        wid = wl.workload_id
        t0 = time.perf_counter()
        print(f"[7c] running {wid} (n_pairs={args.n_pairs}, warmup={args.warmup}, samples={args.samples})...", flush=True)
        w_timed = {bkey: timed_bins[(wid, bkey)] for bkey in needed_bins_by_wl[wid]}
        timing = run_paired_timing_batch(
            wl, matrix_cells, w_timed, base_env,
            plat=plat, samples=args.samples, warmup=args.warmup, quick=args.quick,
            budget_unit=args.budget_unit, n_pairs=args.n_pairs, order=args.order,
            win_cpu_mask=win_cpu_mask, linux_cpu_id=linux_cpu_id, linux_rss_wrapper=linux_rss_wrapper,
            timeout_sec=args.timeout, allow_underpowered=args.allow_underpowered, tag="7c",
        )
        steady_timing = None
        if args.steady_warmup > 0:
            steady_timing = run_paired_timing_batch(
                wl, matrix_cells, w_timed, base_env,
                plat=plat, samples=args.samples, warmup=args.steady_warmup, quick=args.quick,
                budget_unit=args.budget_unit, n_pairs=args.n_pairs, order=args.order,
                win_cpu_mask=win_cpu_mask, linux_cpu_id=linux_cpu_id, linux_rss_wrapper=linux_rss_wrapper,
                timeout_sec=args.timeout, allow_underpowered=args.allow_underpowered, tag="7c_steady",
            )

        vals = timing["values_by_cell_us"]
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
        pairs: Dict[str, object] = {}
        for base_id, cand_id in pair_specs:
            if base_id in vals and cand_id in vals:
                pairs[f"{cand_id}_vs_{base_id}"] = spci.summarize_paired_comparison(
                    vals[base_id], vals[cand_id],
                    baseline_name=base_id, candidate_name=cand_id,
                    unit="us", allow_underpowered=args.allow_underpowered,
                )

        counters_aligned: Dict[str, object] = {}
        splits_map: Dict[str, Mapping[str, object]] = {}
        amp_map: Dict[str, object] = {}
        for cell in matrix_cells:
            c_res = run_same_proc_diagnostic(
                wl, cell, counter_bins[(wid, cell.binary_key)], base_env,
                plat=plat, samples=args.samples, warmup=args.warmup, quick=args.quick,
                budget_unit=args.budget_unit, win_cpu_mask=win_cpu_mask,
                linux_cpu_id=linux_cpu_id, linux_rss_wrapper=linux_rss_wrapper,
                timeout_sec=args.timeout,
            )
            counters_aligned[cell.cell_id] = c_res
            splits_map[cell.cell_id] = c_res["midrun_exit_split"]
            if args.n_amp_pairs > 0:
                amp_map[cell.cell_id] = run_instrumentation_amplification_pair(
                    wl, cell, timed_bins[(wid, cell.binary_key)], counter_bins[(wid, cell.binary_key)],
                    base_env, plat=plat, samples=args.samples, warmup=args.warmup, quick=args.quick,
                    budget_unit=args.budget_unit, n_amp_pairs=args.n_amp_pairs,
                    win_cpu_mask=win_cpu_mask, linux_cpu_id=linux_cpu_id,
                    linux_rss_wrapper=linux_rss_wrapper, timeout_sec=args.timeout,
                )

        alignment = verify_unified_budget_4way_alignment(
            splits_map,
            expect_midrun_collects=wl.expect_midrun_collects,
            expect_reclamation=wl.expect_midrun_reclamation,
        )
        anti_inv = verify_anti_inversion_base_vs_fvs(splits_map)
        if wid == "quad_edge_delaunay":
            quad_edge_schedule_log = build_quad_edge_schedule_log(counters_aligned)

        print(
            f"[7c] done {wid} in {time.perf_counter() - t0:.1f}s "
            f"(4way_align={alignment.get('aligned')}, zero_inv={anti_inv.get('zero_inversion')}, same_proc_wall_ok=True)",
            flush=True,
        )
        workloads_out[wid] = {
            "workload_id": wid,
            "workload_name": wl.name,
            "kind": wl.kind,
            "suites": list(wl.suites),
            "category": wl.category,
            "provenance": wl.provenance,
            "external_citation": wl.external_citation,
            "param_names": list(wl.param_names),
            "args": list(wl.quick_args if args.quick else wl.full_args),
            "budget_bytes": wl.budget_bytes_quick if args.quick else wl.budget_bytes_full,
            "budget_objects": wl.budget_objects_quick if args.quick else wl.budget_objects_full,
            "timing": timing,
            "steady_timing": steady_timing,
            "paired_comparisons": pairs,
            "counters_aligned": counters_aligned,
            "instrumentation_overhead": amp_map,
            "midrun_exit_splits": splits_map,
            "unified_budget_alignment": alignment,
            "anti_inversion": anti_inv,
            "anti_inversion_check": anti_inv,
        }

    cascade_out: Dict[str, object] = {}
    for wl in selected_cascade:
        wid = wl.workload_id
        print(f"[cascade] running {wid} ({len(cascade_cells)} arms, n_pairs={args.n_pairs})...", flush=True)
        w_timed = {bkey: timed_bins[(wid, bkey)] for bkey in needed_bins_by_wl[wid]}
        c_timing = run_paired_timing_batch(
            wl, cascade_cells, w_timed, base_env,
            plat=plat, samples=args.samples, warmup=args.warmup, quick=args.quick,
            budget_unit=args.budget_unit, n_pairs=args.n_pairs, order=args.order,
            win_cpu_mask=win_cpu_mask, linux_cpu_id=linux_cpu_id, linux_rss_wrapper=linux_rss_wrapper,
            timeout_sec=args.timeout, allow_underpowered=args.allow_underpowered, tag="7c_casc",
        )
        c_vals = c_timing["values_by_cell_us"]
        c_pair_specs = [
            ("cascade_wide_dirty__unified_budget", "cascade_narrow_plus__unified_budget"),
            ("cascade_full_drain__unified_budget", "cascade_wide_dirty__unified_budget"),
            ("cascade_full_drain__unified_budget", "cascade_narrow_plus__unified_budget"),
        ]
        if args.include_narrow_nofilter:
            c_pair_specs.append(("cascade_narrow_casc__unified_budget", "cascade_narrow_plus__unified_budget"))
        c_pairs = {
            f"{cand}_vs_{base}": spci.summarize_paired_comparison(
                c_vals[base], c_vals[cand], baseline_name=base, candidate_name=cand,
                unit="us", allow_underpowered=args.allow_underpowered,
            )
            for base, cand in c_pair_specs if base in c_vals and cand in c_vals
        }
        c_cnt: Dict[str, object] = {}
        c_splits: Dict[str, Mapping[str, object]] = {}
        for cell in cascade_cells:
            c_res = run_same_proc_diagnostic(
                wl, cell, counter_bins[(wid, cell.binary_key)], base_env,
                plat=plat, samples=args.samples, warmup=args.warmup, quick=args.quick,
                budget_unit=args.budget_unit, win_cpu_mask=win_cpu_mask,
                linux_cpu_id=linux_cpu_id, linux_rss_wrapper=linux_rss_wrapper,
                timeout_sec=args.timeout,
            )
            c_cnt[cell.cell_id] = c_res
            c_splits[cell.cell_id] = c_res["midrun_exit_split"]
        c_align = verify_unified_budget_4way_alignment(
            c_splits,
            keys=[c.cell_id for c in cascade_cells],
            expect_midrun_collects=wl.expect_midrun_collects,
            expect_reclamation=wl.expect_midrun_reclamation,
        )
        cascade_out[wid] = {
            "workload_id": wid,
            "workload_name": wl.name,
            "timing": c_timing,
            "paired_comparisons": c_pairs,
            "counters_aligned": c_cnt,
            "midrun_exit_splits": c_splits,
            "alignment": c_align,
        }

    payload: Dict[str, object] = {
        "schema_version": 3,
        "meta": {
            "generated_utc": datetime.now(timezone.utc).isoformat(),
            "platform": platform.platform(),
            "platform_mode": plat,
            "standalone_linux_cross_platform": (plat == "linux"),
            "must_not_merge_with_windows_table": (plat == "linux"),
            "machine": platform.machine(),
            "host": probe_host_metadata(plat, pinned_cpu),
            "pinned_cpu": pinned_cpu,
            "rss_method": rss_method,
            "rss_wrapper_self_test": rss_wrapper_self_test,
            "talqor_bin": str(talqor_bin),
            "talqor_version": talqor_ver,
            "backend": args.backend,
            "thinlto": use_thinlto,
            "mode": args.mode,
            "budget_unit": args.budget_unit,
            "quick": args.quick,
            "n_pairs": args.n_pairs,
            "n_amp_pairs": args.n_amp_pairs,
            "order": args.order,
            "samples": args.samples,
            "warmup": args.warmup,
            "steady_warmup": args.steady_warmup,
            "core_profile": args.core_profile,
            "include_coupled_anchor": args.include_coupled_anchor,
            "include_narrow_nofilter": args.include_narrow_nofilter,
            "quantile_estimator": QUANTILE_ESTIMATOR_DEF,
            "same_proc_wall_gate_enforced": True,
        },
        "schedule_policy_documentation": SCHEDULE_POLICY_DOCUMENTATION,
        "compile_rows": compile_rows,
        "workloads": workloads_out,
        "quad_edge_schedule_log": quad_edge_schedule_log,
        "cascade_ablation": cascade_out,
    }
    json_out = Path(args.json_out)
    md_out = Path(args.md_out)
    json_out.parent.mkdir(parents=True, exist_ok=True)
    md_out.parent.mkdir(parents=True, exist_ok=True)
    json_out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    md_out.write_text(render_phase7c_markdown(payload), encoding="utf-8", newline="\n")
    if quad_edge_schedule_log is not None:
        qe_path = json_out.with_name(json_out.stem + "_quad_edge_schedule_log.json")
        qe_path.write_text(json.dumps(quad_edge_schedule_log, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"Wrote {json_out} and {md_out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
