#!/usr/bin/env python3
"""Phase 5B Deliverable 2 — SSCC Scheduling Decoupling & Minor-Backoff Ablation Runner.

Implements both priority scheduling experiments from `docs/v18/AI_BETTER_PLAN.md` (5B-2)
and `docs/research/2026-12-20-phase4-review/independent_review_and_disposition.md` (R9):

  - **Experiment B1 (2x2 Decoupling Matrix + Fixed-Allocation-Index Alignment)**:
      `{Base SSCC, DFS-FVS (--sscc-compress-fvs)} x {coupled 2*|S_old|, decoupled L/2}`
      plus exact fixed-allocation-index forced Major GC alignment (`fixed`),
      evaluated on `CyclicMixedGraph`, `CyclicFigure8Split`, and the in-house
      application-scale benchmark `ir_opt_engine` (with symmetric `br_adaptive` context).
      Captures both uninstrumented paired multi-process wall times (`n >= 10`, 95% CIs)
      and separate `--runtime-counters-json` + `TALQOR_GC_ROUND_LOG` per-round telemetry
      (nodes/edges visited per round, cross-round repeated visits, reclaimed nodes/bytes
      per round, `S_old` before/after, max pause, peak RSS, and exact `alloc_idx` alignment).

  - **Experiment B2 (`--sscc-minor-backoff` Cold-Start vs Steady-State & Delayed Reclamation)**:
      Compares default `sscc` (Theorem 3B untouched) against opt-in `--sscc-minor-backoff`
      (`TALQOR_SSCC_MINOR_BACKOFF=1`) and symmetric `br_adaptive` on both acyclic
      (`AcyclicLList`, `AcyclicRBTree`) and cyclic/mixed (`CyclicMixedGraph`,
      `CyclicFigure8Split`, in-house `ir_opt_engine`) workloads under BOTH cold-start
      (`samples=1, warmup=0`) and steady-state (`warmup=1`, default `samples=1` per
      independent OS process across `n >= 10` paired processes) regimes, reporting
      paired multi-process timings (`n >= 10`, 95% CIs), Peak RSS, max pause, backoff
      doublings, peak minor threshold, and delayed reclamation volume.

Scientific integrity guarantees:
  - Strictly separates uninstrumented timing binaries/processes from instrumented
    `--runtime-counters-json` + `TALQOR_GC_ROUND_LOG` diagnostic binaries/processes.
  - Preserves ALL positive and negative empirical outcomes verbatim.
  - Never touches default SSCC scheduling behavior (all new scheduling modes are opt-in).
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
from typing import Callable, Dict, List, Mapping, Optional, Sequence, Tuple

SCALE_DIR = Path(__file__).resolve().parent
BENCH_DIR = SCALE_DIR.parent
REPO_ROOT = BENCH_DIR.parent
AWFY_DIR = BENCH_DIR / "awfy"
REAL_APP_DIR = BENCH_DIR / "real_app"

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
    build_scale_binary,
    parse_scale_output,
)
import win_proc  # noqa: E402


RESULTS_DIR = SCALE_DIR / "results"
BUILD_DIR = SCALE_DIR / "build" / "phase5b_schedule"
IR_OPT_SRC = REAL_APP_DIR / "ir_opt_engine.tq"
IR_OPT_CHECKSUM_RE = re.compile(r"^CHECKSUM\s+([0-9]+)\s*$")
IR_OPT_STATS_RE = re.compile(r"^STATS\s+([0-9 ]+)\s*$")


@dataclass(frozen=True)
class ScheduleWorkloadSpec:
    workload_id: str
    name: str
    kind: str  # "scale" | "real_app"
    provenance: str  # "synthetic_scale" | "in_house_real_app"
    category: str  # "acyclic" | "cyclic"
    source_path: Path
    full_args: Tuple[int, ...]  # scale: (N, extra); real_app: (N, rho, survival, epochs)
    quick_args: Tuple[int, ...]
    fixed_interval_full: int
    fixed_interval_quick: int
    in_b1: bool
    in_b2: bool


SCHEDULE_WORKLOADS: Tuple[ScheduleWorkloadSpec, ...] = (
    ScheduleWorkloadSpec(
        workload_id="cyclic_mixed_graph",
        name="CyclicMixedGraph",
        kind="scale",
        provenance="synthetic_scale",
        category="cyclic",
        source_path=SCALE_DIR / "talqor" / "cyclic_mixed_graph.tq",
        full_args=(200_000, 5),
        quick_args=(50_000, 5),
        fixed_interval_full=65_536,
        fixed_interval_quick=16_384,
        in_b1=True,
        in_b2=True,
    ),
    ScheduleWorkloadSpec(
        workload_id="cyclic_figure8_split",
        name="CyclicFigure8Split",
        kind="scale",
        provenance="synthetic_scale",
        category="cyclic",
        source_path=SCALE_DIR / "talqor" / "cyclic_figure8_split.tq",
        full_args=(100_000, 3),
        quick_args=(10_000, 3),
        fixed_interval_full=65_536,
        fixed_interval_quick=8_192,
        in_b1=True,
        in_b2=True,
    ),
    ScheduleWorkloadSpec(
        workload_id="ir_opt_engine",
        name="ir_opt_engine (in-house)",
        kind="real_app",
        provenance="in_house_real_app",
        category="cyclic",
        source_path=IR_OPT_SRC,
        full_args=(50_000, 50, 50, 3),
        quick_args=(10_000, 50, 50, 4),
        fixed_interval_full=120_000,
        fixed_interval_quick=35_000,
        in_b1=True,
        in_b2=True,
    ),
    ScheduleWorkloadSpec(
        workload_id="acyclic_llist",
        name="AcyclicLList",
        kind="scale",
        provenance="synthetic_scale",
        category="acyclic",
        source_path=SCALE_DIR / "talqor" / "acyclic_llist.tq",
        full_args=(1_000_000, 4),
        quick_args=(100_000, 4),
        fixed_interval_full=0,
        fixed_interval_quick=0,
        in_b1=False,
        in_b2=True,
    ),
    ScheduleWorkloadSpec(
        workload_id="acyclic_rbtree",
        name="AcyclicRBTree",
        kind="scale",
        provenance="synthetic_scale",
        category="acyclic",
        source_path=SCALE_DIR / "talqor" / "acyclic_rbtree.tq",
        full_args=(500_000, 2),
        quick_args=(50_000, 2),
        fixed_interval_full=0,
        fixed_interval_quick=0,
        in_b1=False,
        in_b2=True,
    ),
)

WORKLOAD_BY_ID: Dict[str, ScheduleWorkloadSpec] = {
    w.workload_id: w for w in SCHEDULE_WORKLOADS
}


@dataclass(frozen=True)
class ScheduleConfigSpec:
    config_id: str
    experiment: str  # "b1" | "b2"
    label: str
    binary_key: str  # "sscc_base" | "sscc_fvs" | "br_adaptive"
    build_flags: Tuple[str, ...]
    env_overrides: Tuple[Tuple[str, str], ...]
    uses_fixed_interval: bool = False
    is_sscc: bool = True


B1_CONFIGS: Tuple[ScheduleConfigSpec, ...] = (
    ScheduleConfigSpec(
        config_id="base_coupled",
        experiment="b1",
        label="Base SSCC + Coupled 2*|S_old| (default)",
        binary_key="sscc_base",
        build_flags=("--cycle-collector=sscc", "--sscc-adj=csr", "--sscc-elision=full"),
        env_overrides=(
            ("TALQOR_SSCC_MAJOR_BUDGET_MODE", "coupled"),
            ("TALQOR_SSCC_MAJOR_FIXED_ALLOC_INTERVAL", "0"),
            ("TALQOR_SSCC_MINOR_BACKOFF", "0"),
        ),
    ),
    ScheduleConfigSpec(
        config_id="fvs_coupled",
        experiment="b1",
        label="DFS-FVS + Coupled 2*|S_old|",
        binary_key="sscc_fvs",
        build_flags=(
            "--cycle-collector=sscc",
            "--sscc-adj=csr",
            "--sscc-elision=full",
            "--sscc-compress-fvs",
        ),
        env_overrides=(
            ("TALQOR_SSCC_MAJOR_BUDGET_MODE", "coupled"),
            ("TALQOR_SSCC_MAJOR_FIXED_ALLOC_INTERVAL", "0"),
            ("TALQOR_SSCC_MINOR_BACKOFF", "0"),
        ),
    ),
    ScheduleConfigSpec(
        config_id="base_decoupled",
        experiment="b1",
        label="Base SSCC + Decoupled L/2",
        binary_key="sscc_base",
        build_flags=("--cycle-collector=sscc", "--sscc-adj=csr", "--sscc-elision=full"),
        env_overrides=(
            ("TALQOR_SSCC_MAJOR_BUDGET_MODE", "decoupled"),
            ("TALQOR_SSCC_MAJOR_FIXED_ALLOC_INTERVAL", "0"),
            ("TALQOR_SSCC_MINOR_BACKOFF", "0"),
        ),
    ),
    ScheduleConfigSpec(
        config_id="fvs_decoupled",
        experiment="b1",
        label="DFS-FVS + Decoupled L/2",
        binary_key="sscc_fvs",
        build_flags=(
            "--cycle-collector=sscc",
            "--sscc-adj=csr",
            "--sscc-elision=full",
            "--sscc-compress-fvs",
        ),
        env_overrides=(
            ("TALQOR_SSCC_MAJOR_BUDGET_MODE", "decoupled"),
            ("TALQOR_SSCC_MAJOR_FIXED_ALLOC_INTERVAL", "0"),
            ("TALQOR_SSCC_MINOR_BACKOFF", "0"),
        ),
    ),
    ScheduleConfigSpec(
        config_id="base_fixed",
        experiment="b1",
        label="Base SSCC + Fixed Alloc-Index Major",
        binary_key="sscc_base",
        build_flags=("--cycle-collector=sscc", "--sscc-adj=csr", "--sscc-elision=full"),
        env_overrides=(
            ("TALQOR_SSCC_MAJOR_BUDGET_MODE", "fixed"),
            ("TALQOR_SSCC_MINOR_BACKOFF", "0"),
        ),
        uses_fixed_interval=True,
    ),
    ScheduleConfigSpec(
        config_id="fvs_fixed",
        experiment="b1",
        label="DFS-FVS + Fixed Alloc-Index Major",
        binary_key="sscc_fvs",
        build_flags=(
            "--cycle-collector=sscc",
            "--sscc-adj=csr",
            "--sscc-elision=full",
            "--sscc-compress-fvs",
        ),
        env_overrides=(
            ("TALQOR_SSCC_MAJOR_BUDGET_MODE", "fixed"),
            ("TALQOR_SSCC_MINOR_BACKOFF", "0"),
        ),
        uses_fixed_interval=True,
    ),
    ScheduleConfigSpec(
        config_id="br_adaptive",
        experiment="b1",
        label="Symmetric br-adaptive (reference)",
        binary_key="br_adaptive",
        build_flags=("--cycle-collector=br-adaptive", "--sscc-adj=csr"),
        env_overrides=(),
        is_sscc=False,
    ),
)

B2_CONFIGS: Tuple[ScheduleConfigSpec, ...] = (
    ScheduleConfigSpec(
        config_id="sscc_default",
        experiment="b2",
        label="Base SSCC (minor backoff OFF, Theorem 3B default)",
        binary_key="sscc_base",
        build_flags=("--cycle-collector=sscc", "--sscc-adj=csr", "--sscc-elision=full"),
        env_overrides=(
            ("TALQOR_SSCC_MAJOR_BUDGET_MODE", "coupled"),
            ("TALQOR_SSCC_MAJOR_FIXED_ALLOC_INTERVAL", "0"),
            ("TALQOR_SSCC_MINOR_BACKOFF", "0"),
        ),
    ),
    ScheduleConfigSpec(
        config_id="sscc_minor_backoff",
        experiment="b2",
        label="Base SSCC + --sscc-minor-backoff (opt-in)",
        binary_key="sscc_base",
        build_flags=("--cycle-collector=sscc", "--sscc-adj=csr", "--sscc-elision=full"),
        env_overrides=(
            ("TALQOR_SSCC_MAJOR_BUDGET_MODE", "coupled"),
            ("TALQOR_SSCC_MAJOR_FIXED_ALLOC_INTERVAL", "0"),
            ("TALQOR_SSCC_MINOR_BACKOFF", "1"),
        ),
    ),
    ScheduleConfigSpec(
        config_id="br_adaptive",
        experiment="b2",
        label="Symmetric br-adaptive (reference)",
        binary_key="br_adaptive",
        build_flags=("--cycle-collector=br-adaptive", "--sscc-adj=csr"),
        env_overrides=(),
        is_sscc=False,
    ),
)


# ---------------------------------------------------------------------------
# Per-round GC log parsing, alignment verification, and delayed reclamation
# ---------------------------------------------------------------------------

def parse_gc_round_log(path: Path) -> List[Dict[str, object]]:
    """Parse newline-delimited JSON records emitted by `TALQOR_GC_ROUND_LOG`."""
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


def summarize_gc_rounds(
    rounds: Sequence[Mapping[str, object]],
    counters: Mapping[str, object],
) -> Dict[str, object]:
    """Summarize per-round GC behavior and delayed reclamation volume."""
    major_rounds = [r for r in rounds if r.get("kind") == "major"]
    minor_rounds = [r for r in rounds if r.get("kind") == "minor"]
    br_rounds = [r for r in rounds if r.get("kind") == "br"]

    def _int_field(rec: Mapping[str, object], key: str) -> int:
        val = rec.get(key, 0)
        return int(val) if isinstance(val, (int, float)) else 0

    def _agg_kind(items: Sequence[Mapping[str, object]]) -> Dict[str, object]:
        if not items:
            return {
                "count": 0,
                "nodes_visited_sum": 0,
                "nodes_visited_mean": 0.0,
                "edges_visited_sum": 0,
                "edges_visited_mean": 0.0,
                "repeated_node_visits_sum": 0,
                "reclaimed_nodes_sum": 0,
                "reclaimed_bytes_sum": 0,
                "reclaimed_bytes_mean": 0.0,
                "max_round_reclaimed_nodes": 0,
                "max_round_reclaimed_bytes": 0,
                "max_pause_ms": 0.0,
                "alloc_indices": [],
            }
        n = len(items)
        nv = [_int_field(r, "nodes_visited") for r in items]
        ev = [_int_field(r, "edges_visited") for r in items]
        rv = [_int_field(r, "repeated_node_visits") for r in items]
        rn = [_int_field(r, "reclaimed_nodes") for r in items]
        rb = [_int_field(r, "reclaimed_bytes") for r in items]
        ps = [_int_field(r, "pause_ns") for r in items]
        return {
            "count": n,
            "nodes_visited_sum": sum(nv),
            "nodes_visited_mean": round(sum(nv) / n, 2),
            "edges_visited_sum": sum(ev),
            "edges_visited_mean": round(sum(ev) / n, 2),
            "repeated_node_visits_sum": sum(rv),
            "reclaimed_nodes_sum": sum(rn),
            "reclaimed_bytes_sum": sum(rb),
            "reclaimed_bytes_mean": round(sum(rb) / n, 2),
            "max_round_reclaimed_nodes": max(rn),
            "max_round_reclaimed_bytes": max(rb),
            "max_pause_ms": round(max(ps) / 1e6, 3),
            "alloc_indices": [_int_field(r, "alloc_idx") for r in items],
        }

    # Delayed reclamation volume:
    #   - `final_round_reclaimed_{nodes,bytes}` captures cyclic garbage deferred until the
    #     final explicit/tail collection at episode end.
    #   - `max_single_round_reclaimed_{nodes,bytes}` captures peak deferred batch size.
    #   - `s_new_peak` & `live_cycle_capable_peak` capture buffered & live object backlog.
    last_round = rounds[-1] if rounds else None
    final_reclaimed_nodes = _int_field(last_round, "reclaimed_nodes") if last_round else 0
    final_reclaimed_bytes = _int_field(last_round, "reclaimed_bytes") if last_round else 0
    max_single_nodes = max((_int_field(r, "reclaimed_nodes") for r in rounds), default=0)
    max_single_bytes = max((_int_field(r, "reclaimed_bytes") for r in rounds), default=0)

    return {
        "total_logged_rounds": len(rounds),
        "major": _agg_kind(major_rounds),
        "minor": _agg_kind(minor_rounds),
        "br": _agg_kind(br_rounds),
        "delayed_reclamation": {
            "final_round_reclaimed_nodes": final_reclaimed_nodes,
            "final_round_reclaimed_bytes": final_reclaimed_bytes,
            "max_single_round_reclaimed_nodes": max_single_nodes,
            "max_single_round_reclaimed_bytes": max_single_bytes,
            "total_reclaimed_nodes": int(counters.get("gc_cycles_reclaimed", 0)),
            "total_reclaimed_bytes": int(counters.get("gc_reclaimed_bytes", 0)),
            "sscc_s_new_peak": int(counters.get("sscc_s_new_peak", 0)),
            "sscc_s_old_peak": int(counters.get("sscc_s_old_peak", 0)),
            "live_cycle_capable_peak": int(counters.get("live_cycle_capable_peak", 0)),
            "sscc_minor_backoff_doublings": int(counters.get("sscc_minor_backoff_doublings", 0)),
            "sscc_minor_threshold_peak": int(counters.get("sscc_minor_threshold_peak", 0)),
        },
        "rounds": list(rounds),
    }


def check_fixed_major_alignment(
    base_rounds_summary: Mapping[str, object],
    fvs_rounds_summary: Mapping[str, object],
) -> Dict[str, object]:
    """Verify exact allocation-index alignment between `base_fixed` and `fvs_fixed`."""
    base_major = base_rounds_summary["major"]
    fvs_major = fvs_rounds_summary["major"]
    base_idx = list(base_major["alloc_indices"])
    fvs_idx = list(fvs_major["alloc_indices"])
    # Compare automatic triggered rounds (excluding any final explicit `gc_collect()`
    # whose alloc_idx equals total cycle allocs if both also share it — actually both
    # execute identical deterministic programs so the full sequence must match!).
    exact = (base_idx == fvs_idx) and (len(base_idx) > 0)
    return {
        "exact_alignment": exact,
        "base_major_count": len(base_idx),
        "fvs_major_count": len(fvs_idx),
        "base_alloc_indices": base_idx,
        "fvs_alloc_indices": fvs_idx,
        "per_round_s_old_before": {
            "base": [
                int(r.get("s_old_before", 0))
                for r in base_rounds_summary["rounds"]
                if r.get("kind") == "major"
            ],
            "fvs": [
                int(r.get("s_old_before", 0))
                for r in fvs_rounds_summary["rounds"]
                if r.get("kind") == "major"
            ],
        },
        "per_round_nodes_visited": {
            "base": [
                int(r.get("nodes_visited", 0))
                for r in base_rounds_summary["rounds"]
                if r.get("kind") == "major"
            ],
            "fvs": [
                int(r.get("nodes_visited", 0))
                for r in fvs_rounds_summary["rounds"]
                if r.get("kind") == "major"
            ],
        },
        "per_round_reclaimed_bytes": {
            "base": [
                int(r.get("reclaimed_bytes", 0))
                for r in base_rounds_summary["rounds"]
                if r.get("kind") == "major"
            ],
            "fvs": [
                int(r.get("reclaimed_bytes", 0))
                for r in fvs_rounds_summary["rounds"]
                if r.get("kind") == "major"
            ],
        },
    }


# ---------------------------------------------------------------------------
# Process execution helpers (paired uninstrumented timing + separate counters)
# ---------------------------------------------------------------------------

def build_workload_args(
    wl: ScheduleWorkloadSpec,
    *,
    samples: int,
    warmup: int,
    quick: bool,
) -> List[str]:
    wargs = wl.quick_args if quick else wl.full_args
    if wl.kind == "scale":
        n_val, extra_val = wargs
        return [str(samples), str(warmup), str(n_val), str(extra_val)]
    if wl.kind == "real_app":
        n_val, rho, surv, epochs = wargs
        return [str(samples), str(warmup), str(n_val), str(rho), str(surv), str(epochs)]
    raise ValueError(f"Unsupported workload kind: {wl.kind}")


def parse_workload_total_us(
    wl: ScheduleWorkloadSpec,
    stdout: str,
    expected_samples: int,
    label: str,
) -> Tuple[float, Dict[str, List[float]], Optional[int]]:
    """Parse `PHASE_US` rows and return `(median_total_us, phases, optional_checksum)`."""
    if wl.kind == "scale":
        phases = parse_scale_output(stdout, expected_samples, label)
        return float(statistics.median(phases["total"])), phases, None

    phases = {"construct": [], "work": [], "drop": [], "total": []}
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
        mc = IR_OPT_CHECKSUM_RE.match(s)
        if mc:
            checksum = int(mc.group(1))
            continue
        ms = IR_OPT_STATS_RE.match(s)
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
            f"{label}: malformed real_app output (verified={verified}, "
            f"samples={len(phases['total'])}/{expected_samples}, checksum={checksum}):\n{stdout}"
        )
    return float(statistics.median(phases["total"])), phases, checksum


def build_talqor_workload_binary(
    talqor_bin: Path,
    wl: ScheduleWorkloadSpec,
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
    """Compile one Talqor binary (uninstrumented or `--runtime-counters-json`)."""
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
        raise RuntimeError(
            f"Build produced no binary at {out_exe}:\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
        )
    return out_exe, res.elapsed_sec, out_exe.stat().st_size


def config_runtime_env(
    base_env: Mapping[str, str],
    cfg: ScheduleConfigSpec,
    wl: ScheduleWorkloadSpec,
    *,
    quick: bool,
    round_log_path: Optional[Path] = None,
) -> Dict[str, str]:
    env = dict(base_env)
    # Always start clean from any ambient scheduler env vars.
    for k in (
        "TALQOR_SSCC_MAJOR_BUDGET_MODE",
        "TALQOR_SSCC_MAJOR_FIXED_ALLOC_INTERVAL",
        "TALQOR_SSCC_MINOR_BACKOFF",
        "TALQOR_GC_ROUND_LOG",
    ):
        env.pop(k, None)
    for k, v in cfg.env_overrides:
        env[k] = v
    if cfg.uses_fixed_interval:
        interval = wl.fixed_interval_quick if quick else wl.fixed_interval_full
        env["TALQOR_SSCC_MAJOR_FIXED_ALLOC_INTERVAL"] = str(interval)
    if round_log_path is not None:
        env["TALQOR_GC_ROUND_LOG"] = str(round_log_path)
    return env


def run_paired_timing_batch(
    wl: ScheduleWorkloadSpec,
    configs: Sequence[ScheduleConfigSpec],
    timed_binaries: Mapping[str, Path],
    base_env: Mapping[str, str],
    *,
    samples: int,
    warmup: int,
    quick: bool,
    n_pairs: int,
    order: str,
    core_profile: str,
    explicit_cpu: Optional[int],
    max_sibling_util_pct: float,
    timeout_sec: float,
    allow_underpowered: bool,
    label_prefix: str,
) -> Dict[str, object]:
    """Run strictly uninstrumented paired alternating multi-process timings."""
    wl_args = build_workload_args(wl, samples=samples, warmup=warmup, quick=quick)
    cfg_by_id = {c.config_id: c for c in configs}
    cmds_by_id: Dict[str, List[str]] = {}
    envs_by_id: Dict[str, Dict[str, str]] = {}
    for c in configs:
        exe = timed_binaries[c.binary_key]
        cmd = [str(exe), *wl_args]
        spci.assert_uninstrumented_cmd(cmd, label=f"{label_prefix}:{c.config_id}")
        cmds_by_id[c.config_id] = cmd
        envs_by_id[c.config_id] = config_runtime_env(
            base_env, c, wl, quick=quick, round_log_path=None
        )

    schedule = spci.build_paired_schedule(
        [c.config_id for c in configs],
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

    values_by_cfg: Dict[str, List[float]] = {c.config_id: [] for c in configs}
    rss_by_cfg: Dict[str, List[Optional[int]]] = {c.config_id: [] for c in configs}
    checksum_ref: Optional[int] = None
    slot_rows: List[Dict[str, object]] = []

    for slot in schedule:
        cid = slot.config_id
        cmd = cmds_by_id[cid]
        env = envs_by_id[cid]
        run_label = f"{label_prefix}[p={slot.pair_index},pos={slot.position_in_pair},{cid}]"
        res = win_proc.run_process(
            cmd,
            cwd=wl.source_path.parent,
            env=env,
            timeout_sec=timeout_sec,
            label=run_label,
            cpu_affinity_mask=mask,
            measure_job_rss=False,
        )
        total_us, _phases, checksum = parse_workload_total_us(
            wl, res.stdout, samples, run_label
        )
        if checksum is not None:
            if checksum_ref is None:
                checksum_ref = checksum
            elif checksum != checksum_ref:
                raise RuntimeError(
                    f"{run_label}: checksum mismatch {checksum} != {checksum_ref}"
                )
        values_by_cfg[cid].append(total_us)
        rss_by_cfg[cid].append(res.peak_rss_bytes)
        slot_rows.append(
            {
                "global_index": slot.global_index,
                "pair_index": slot.pair_index,
                "position_in_pair": slot.position_in_pair,
                "config_id": cid,
                "total_us": round(total_us, 4),
                "peak_rss_bytes": res.peak_rss_bytes,
                "affinity_verified": res.affinity_verified,
            }
        )

    final_core = spci.sample_post_sibling_idle(core_info)
    rss_summary: Dict[str, Dict[str, object]] = {}
    for cid, rss_vals in rss_by_cfg.items():
        clean = [r for r in rss_vals if isinstance(r, int) and r > 0]
        if clean:
            rss_summary[cid] = {
                "median_bytes": int(statistics.median(clean)),
                "max_bytes": max(clean),
                "median_mb": round(statistics.median(clean) / (1024.0 * 1024.0), 2),
                "max_mb": round(max(clean) / (1024.0 * 1024.0), 2),
            }
        else:
            rss_summary[cid] = {
                "median_bytes": None,
                "max_bytes": None,
                "median_mb": None,
                "max_mb": None,
            }

    return {
        "workload_id": wl.workload_id,
        "workload_name": wl.name,
        "provenance": wl.provenance,
        "samples": samples,
        "warmup": warmup,
        "n_pairs": n_pairs,
        "order": order,
        "instrumented": False,
        "checksum": checksum_ref,
        "cpu_affinity": final_core,
        "all_affinity_verified": all(bool(r["affinity_verified"]) for r in slot_rows),
        "values_by_config_us": values_by_cfg,
        "described_by_config_us": {
            cid: spci.describe_samples(vals) for cid, vals in values_by_cfg.items()
        },
        "peak_rss_by_config": rss_summary,
        "slots": slot_rows,
    }


def run_separate_counter_and_round_log(
    wl: ScheduleWorkloadSpec,
    cfg: ScheduleConfigSpec,
    counter_exe: Path,
    base_env: Mapping[str, str],
    *,
    samples: int,
    warmup: int,
    quick: bool,
    cpu_affinity_mask: Optional[int],
    timeout_sec: float,
) -> Dict[str, object]:
    """Execute one separate `--runtime-counters-json` + `TALQOR_GC_ROUND_LOG` process."""
    wl_args = build_workload_args(wl, samples=samples, warmup=warmup, quick=quick)
    with tempfile.TemporaryDirectory(prefix="talqor_5b_rounds_") as td:
        round_log_path = Path(td) / f"{wl.workload_id}_{cfg.config_id}.jsonl"
        env = config_runtime_env(
            base_env, cfg, wl, quick=quick, round_log_path=round_log_path
        )
        cmd = [str(counter_exe), *wl_args]
        label = f"counters:{wl.workload_id}:{cfg.config_id}(s={samples},w={warmup})"
        res = win_proc.run_process(
            cmd,
            cwd=wl.source_path.parent,
            env=env,
            timeout_sec=timeout_sec,
            label=label,
            cpu_affinity_mask=cpu_affinity_mask,
            measure_job_rss=False,
        )
        _, _, checksum = parse_workload_total_us(wl, res.stdout, samples, label)
        counters = parse_counters_output(res.stdout, res.stderr, label)
        if not counters:
            raise RuntimeError(f"{label}: missing RUNTIME_COUNTERS_JSON on stderr:\n{res.stderr}")
        if cfg.is_sscc and int(counters.get("purple_enqueued", 0)) != 0:
            raise RuntimeError(
                f"{label}: SSCC invariant violation purple_enqueued={counters.get('purple_enqueued')}"
            )
        rounds = parse_gc_round_log(round_log_path)
        round_summary = summarize_gc_rounds(rounds, counters)
        return {
            "config_id": cfg.config_id,
            "samples": samples,
            "warmup": warmup,
            "instrumented": True,
            "checksum": checksum,
            "peak_rss_bytes_instrumented": res.peak_rss_bytes,
            "counters": counters,
            "round_summary": round_summary,
        }


# ---------------------------------------------------------------------------
# Markdown reporting (honest, unmixed, CI-annotated)
# ---------------------------------------------------------------------------

def _fmt_ms(us_val: float) -> str:
    return f"{us_val / 1000.0:.2f}"


def _render_markdown(payload: Mapping[str, object]) -> str:
    meta = payload["meta"]
    lines: List[str] = [
        "# Phase 5B Deliverable 2 — SSCC Scheduling Decoupling & Minor-Backoff Ablation",
        "",
        f"- **Generated (UTC)**: `{meta['generated_utc']}`",
        f"- **Platform**: `{meta['platform']}` (`{meta['machine']}`)",
        f"- **Talqor binary**: `{meta['talqor_bin']}` (`{meta['talqor_version']}`, ThinLTO=`{meta['thinlto']}`)",
        f"- **Paired protocol**: `n_pairs={meta['n_pairs']}`, `order={meta['order']}`, `quick={meta['quick']}`, `core_profile={meta['core_profile']}`",
        "- **Strict instrumentation separation**: Uninstrumented paired timings (`n >= 10` independent OS processes) are never mixed with separate `--runtime-counters-json` + `TALQOR_GC_ROUND_LOG` processes.",
        "- **Provenance note**: `ir_opt_engine` is an **in-house application-scale benchmark**; all positive and negative empirical results are reported verbatim.",
        "",
    ]

    b1 = payload.get("experiment_b1")
    if isinstance(b1, Mapping) and b1.get("workloads"):
        lines.extend([
            "## Experiment B1 — 2×2 Compression × Major Budget Decoupling + Fixed-Alloc Alignment",
            "",
            "| Workload | Config | Geomean (ms) | Median (ms) | Peak RSS (MB) | Ratio vs `base_coupled` [95% BCa CI] | GC (Min/Maj) | `S_old` Peak | Total Nodes Visited | Repeated Visits | Reclaimed (MB) | Max Pause (ms) |",
            "|---|---|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|",
        ])
        for wl_id, wdata in b1["workloads"].items():
            timing = wdata["timing_steady"]
            cnt_map = wdata["counters_cold"]
            pairs = wdata["paired_comparisons_steady"]
            for cfg in B1_CONFIGS:
                cid = cfg.config_id
                if cid not in timing["described_by_config_us"]:
                    continue
                desc = timing["described_by_config_us"][cid]
                rss_mb = timing["peak_rss_by_config"][cid]["median_mb"]
                rss_str = f"{rss_mb:.1f}" if rss_mb is not None else "—"
                if cid == "base_coupled":
                    ratio_str = "1.000x (baseline)"
                else:
                    comp_key = f"{cid}_vs_base_coupled"
                    ratio_str = (
                        spci.format_ratio_ci(pairs[comp_key], kind="ratio", ci="bca")
                        if comp_key in pairs
                        else "—"
                    )
                c = cnt_map[cid]["counters"]
                recl_mb = int(c.get("gc_reclaimed_bytes", 0)) / (1024.0 * 1024.0)
                pause_ms = int(c.get("gc_max_pause_ns", 0)) / 1e6
                lines.append(
                    f"| `{wdata['workload_name']}` | `{cid}` "
                    f"| {_fmt_ms(desc['geomean'])} | {_fmt_ms(desc['median'])} | {rss_str} "
                    f"| {ratio_str} | {c.get('sscc_minor_collects', 0)}/{c.get('sscc_major_collects', 0)} "
                    f"| {int(c.get('sscc_s_old_peak', 0)):,} | {int(c.get('total_nodes_visited', 0)):,} "
                    f"| {int(c.get('repeated_node_visits', 0)):,} | {recl_mb:.2f} | {pause_ms:.2f} |"
                )

        lines.extend([
            "",
            "### Experiment B1 — Key Decoupled & Fixed-Alignment Paired Comparisons (Steady)",
            "",
            "| Workload | `fvs_coupled / base_coupled` | `fvs_decoupled / base_decoupled` | `base_decoupled / base_coupled` | `fvs_fixed / base_fixed` | Fixed `alloc_idx` Exact Match |",
            "|---|---|---|---|---|---|",
        ])
        for wl_id, wdata in b1["workloads"].items():
            pairs = wdata["paired_comparisons_steady"]
            align = wdata["fixed_alignment"]
            def _f(k: str) -> str:
                return spci.format_ratio_ci(pairs[k], kind="ratio", ci="bca") if k in pairs else "—"
            lines.append(
                f"| `{wdata['workload_name']}` "
                f"| {_f('fvs_coupled_vs_base_coupled')} "
                f"| {_f('fvs_decoupled_vs_base_decoupled')} "
                f"| {_f('base_decoupled_vs_base_coupled')} "
                f"| {_f('fvs_fixed_vs_base_fixed')} "
                f"| `{align['exact_alignment']}` ({align['base_major_count']} rounds) |"
            )
        lines.append("")

    b2 = payload.get("experiment_b2")
    if isinstance(b2, Mapping) and b2.get("workloads"):
        lines.extend([
            "## Experiment B2 — `--sscc-minor-backoff` Cold-Start vs Steady-State & Delayed Reclamation",
            "",
            "| Workload | Regime | Config | Geomean (ms) | Peak RSS (MB) | Ratio vs `sscc_default` [95% BCa CI] | Min/Maj GC | Doublings | Peak Min Thr | `S_new` Peak | Final Reclaimed (nodes / MB) | Max Pause (ms) |",
            "|---|---|---|---:|---:|---|---:|---:|---:|---:|---|---:|",
        ])
        for wl_id, wdata in b2["workloads"].items():
            for regime in ("cold", "steady"):
                timing = wdata[f"timing_{regime}"]
                cnt_map = wdata[f"counters_{regime}"]
                pairs = wdata[f"paired_comparisons_{regime}"]
                for cfg in B2_CONFIGS:
                    cid = cfg.config_id
                    if cid not in timing["described_by_config_us"]:
                        continue
                    desc = timing["described_by_config_us"][cid]
                    rss_mb = timing["peak_rss_by_config"][cid]["median_mb"]
                    rss_str = f"{rss_mb:.1f}" if rss_mb is not None else "—"
                    if cid == "sscc_default":
                        ratio_str = "1.000x (baseline)"
                    else:
                        comp_key = f"{cid}_vs_sscc_default"
                        ratio_str = (
                            spci.format_ratio_ci(pairs[comp_key], kind="ratio", ci="bca")
                            if comp_key in pairs
                            else "—"
                        )
                    c = cnt_map[cid]["counters"]
                    dr = cnt_map[cid]["round_summary"]["delayed_reclamation"]
                    fin_mb = dr["final_round_reclaimed_bytes"] / (1024.0 * 1024.0)
                    pause_ms = int(c.get("gc_max_pause_ns", 0)) / 1e6
                    lines.append(
                        f"| `{wdata['workload_name']}` | `{regime}` | `{cid}` "
                        f"| {_fmt_ms(desc['geomean'])} | {rss_str} | {ratio_str} "
                        f"| {c.get('sscc_minor_collects', 0)}/{c.get('sscc_major_collects', 0)} "
                        f"| {dr['sscc_minor_backoff_doublings']} | {dr['sscc_minor_threshold_peak']:,} "
                        f"| {dr['sscc_s_new_peak']:,} "
                        f"| {dr['final_round_reclaimed_nodes']:,} / {fin_mb:.2f} "
                        f"| {pause_ms:.2f} |"
                    )
        lines.append("")

    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Built-in unit self-test (zero CPU load, no compiler invocation)
# ---------------------------------------------------------------------------

def _run_self_test() -> int:
    with tempfile.TemporaryDirectory(prefix="talqor_5b_selftest_") as td:
        p1 = Path(td) / "base.jsonl"
        p2 = Path(td) / "fvs.jsonl"
        base_recs = [
            {
                "gc_seq": 1,
                "kind": "major",
                "alloc_idx": 65536,
                "live_before": 90000,
                "s_new_before": 500,
                "s_old_before": 40000,
                "s_old_after": 38000,
                "nodes_visited": 85000,
                "edges_visited": 170000,
                "repeated_node_visits": 12000,
                "reclaimed_nodes": 5000,
                "reclaimed_bytes": 200000,
                "cascade_rounds": 1,
                "pause_ns": 9_500_000,
                "minor_threshold_after": 4096,
            },
            {
                "gc_seq": 2,
                "kind": "major",
                "alloc_idx": 131072,
                "live_before": 95000,
                "s_new_before": 600,
                "s_old_before": 42000,
                "s_old_after": 39000,
                "nodes_visited": 88000,
                "edges_visited": 176000,
                "repeated_node_visits": 28000,
                "reclaimed_nodes": 6000,
                "reclaimed_bytes": 240000,
                "cascade_rounds": 2,
                "pause_ns": 10_200_000,
                "minor_threshold_after": 4096,
            },
        ]
        fvs_recs = [
            {**base_recs[0], "s_old_before": 14000, "s_old_after": 13000, "nodes_visited": 85000},
            {**base_recs[1], "s_old_before": 15000, "s_old_after": 13500, "nodes_visited": 88000},
        ]
        p1.write_text("\n".join(json.dumps(r) for r in base_recs) + "\n", encoding="utf-8")
        p2.write_text("\n".join(json.dumps(r) for r in fvs_recs) + "\n", encoding="utf-8")

        fake_counters = {
            "gc_cycles_reclaimed": 11000,
            "gc_reclaimed_bytes": 440000,
            "sscc_s_new_peak": 600,
            "sscc_s_old_peak": 42000,
            "live_cycle_capable_peak": 95000,
            "sscc_minor_backoff_doublings": 0,
            "sscc_minor_threshold_peak": 4096,
        }
        s1 = summarize_gc_rounds(parse_gc_round_log(p1), fake_counters)
        s2 = summarize_gc_rounds(parse_gc_round_log(p2), fake_counters)
        align_ok = check_fixed_major_alignment(s1, s2)
        assert align_ok["exact_alignment"] is True, align_ok
        assert align_ok["base_alloc_indices"] == [65536, 131072]
        assert s1["delayed_reclamation"]["final_round_reclaimed_bytes"] == 240000

        # Negative mismatch test: shifted alloc_idx must be rejected.
        fvs_bad = [fvs_recs[0], {**fvs_recs[1], "alloc_idx": 131073}]
        p2.write_text("\n".join(json.dumps(r) for r in fvs_bad) + "\n", encoding="utf-8")
        s2_bad = summarize_gc_rounds(parse_gc_round_log(p2), fake_counters)
        align_bad = check_fixed_major_alignment(s1, s2_bad)
        assert align_bad["exact_alignment"] is False, align_bad

        # Strict instrumentation separation check.
        try:
            spci.assert_uninstrumented_cmd(["foo.exe", "--runtime-counters-json"])
            raise AssertionError("Expected instrumentation guard failure")
        except ValueError:
            pass

    print("run_5b_schedule_ablation self-test: PASS")
    return 0


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(
        description="Run Phase 5B Deliverable 2 scheduling decoupling (B1) and minor-backoff (B2) ablations."
    )
    p.add_argument("--experiment", choices=("both", "b1", "b2"), default="both")
    p.add_argument("--workloads", default="", help="Optional comma-separated workload IDs.")
    p.add_argument("--quick", action="store_true", help="Use smaller quick workload scales.")
    p.add_argument("--n-pairs", type=int, default=10, help="Paired independent OS processes (default: 10).")
    p.add_argument(
        "--allow-underpowered",
        action="store_true",
        help="Permit n_pairs < 10 for quick smoke tests only.",
    )
    p.add_argument("--order", choices=("counterbalanced", "fixed"), default="counterbalanced")
    p.add_argument("--steady-samples", type=int, default=1)
    p.add_argument("--steady-warmup", type=int, default=1)
    p.add_argument("--build-workers", type=int, default=4, help="Parallel workers for un-timed AOT builds (default: 4).")
    p.add_argument("--backend", choices=("llvm", "cranelift"), default="llvm")
    p.add_argument("--no-lto", action="store_true")
    p.add_argument("--warm-build", action="store_true")
    p.add_argument("--talqor-bin", default=str(DEFAULT_TALQOR_BIN))
    p.add_argument("--vcvars", default=str(DEFAULT_VCVARS))
    p.add_argument("--core-profile", choices=("p_core", "e_core", "none"), default="p_core")
    p.add_argument("--explicit-cpu", type=int, default=None)
    p.add_argument("--max-sibling-util", type=float, default=5.0)
    p.add_argument("--timeout", type=float, default=600.0)
    p.add_argument("--json-out", default=str(RESULTS_DIR / "phase5b_schedule_ablation_latest.json"))
    p.add_argument("--md-out", default=str(RESULTS_DIR / "phase5b_schedule_ablation_latest.md"))
    p.add_argument("--dry-run", action="store_true", help="Print resolved experiment plan and exit.")
    p.add_argument("--self-test", action="store_true", help="Run built-in unit self-tests and exit.")
    return p.parse_args()


def _select_workloads(raw: str, *, for_b1: bool, for_b2: bool) -> List[ScheduleWorkloadSpec]:
    if raw.strip():
        wanted = [x.strip().lower() for x in raw.split(",") if x.strip()]
        out: List[ScheduleWorkloadSpec] = []
        for wid in wanted:
            if wid not in WORKLOAD_BY_ID:
                raise ValueError(
                    f"Unknown workload {wid!r} (valid: {', '.join(WORKLOAD_BY_ID.keys())})"
                )
            wl = WORKLOAD_BY_ID[wid]
            if (for_b1 and wl.in_b1) or (for_b2 and wl.in_b2):
                out.append(wl)
        return out
    return [
        w for w in SCHEDULE_WORKLOADS if (for_b1 and w.in_b1) or (for_b2 and w.in_b2)
    ]


def main() -> int:
    args = parse_args()
    if args.self_test:
        return _run_self_test()

    b1_workloads = _select_workloads(args.workloads, for_b1=True, for_b2=False) if args.experiment in ("both", "b1") else []
    b2_workloads = _select_workloads(args.workloads, for_b1=False, for_b2=True) if args.experiment in ("both", "b2") else []

    if args.dry_run:
        plan = {
            "experiment": args.experiment,
            "quick": args.quick,
            "n_pairs": args.n_pairs,
            "order": args.order,
            "core_profile": args.core_profile,
            "b1_workloads": [
                {
                    "id": w.workload_id,
                    "name": w.name,
                    "provenance": w.provenance,
                    "args": w.quick_args if args.quick else w.full_args,
                    "fixed_interval": w.fixed_interval_quick if args.quick else w.fixed_interval_full,
                    "configs": [c.config_id for c in B1_CONFIGS],
                }
                for w in b1_workloads
            ],
            "b2_workloads": [
                {
                    "id": w.workload_id,
                    "name": w.name,
                    "provenance": w.provenance,
                    "args": w.quick_args if args.quick else w.full_args,
                    "regimes": ["cold(1/0)", f"steady({args.steady_samples}/{args.steady_warmup})"],
                    "configs": [c.config_id for c in B2_CONFIGS],
                }
                for w in b2_workloads
            ],
        }
        print(json.dumps(plan, indent=2))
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

    thinlto_ok, _thinlto_path = has_thinlto_runtime(talqor_bin)
    use_thinlto = (not args.no_lto) and (args.backend == "llvm") and bool(thinlto_ok)
    talqor_ver = query_version([str(talqor_bin), "version"], env=base_env)

    # Compile distinct binaries once per (workload_id, binary_key, instrumented) so coupled,
    # decoupled, fixed, and minor-backoff variants share byte-identical mutator codegen.
    all_workloads: Dict[str, ScheduleWorkloadSpec] = {
        w.workload_id: w for w in (*b1_workloads, *b2_workloads)
    }
    needed_bin_specs: Dict[str, Tuple[str, ...]] = {}
    for cfg in (*B1_CONFIGS, *B2_CONFIGS):
        needed_bin_specs.setdefault(cfg.binary_key, cfg.build_flags)

    timed_bins: Dict[Tuple[str, str], Path] = {}
    counter_bins: Dict[Tuple[str, str], Path] = {}
    compile_rows: List[Dict[str, object]] = []

    build_jobs: List[Tuple[str, ScheduleWorkloadSpec, str, Tuple[str, ...], bool]] = []
    for wid, wl in all_workloads.items():
        for bkey, bflags in needed_bin_specs.items():
            if bkey == "sscc_fvs" and not wl.in_b1:
                continue
            for with_cnt in (False, True):
                build_jobs.append((wid, wl, bkey, bflags, with_cnt))

    def _run_build_job(
        job: Tuple[str, ScheduleWorkloadSpec, str, Tuple[str, ...], bool]
    ) -> Tuple[str, str, bool, Path, float, int]:
        wid, wl, bkey, bflags, with_cnt = job
        exe, bsec, bsize = build_talqor_workload_binary(
            talqor_bin,
            wl,
            bkey,
            bflags,
            backend=args.backend,
            use_thinlto=use_thinlto,
            with_counters=with_cnt,
            env=base_env,
            timeout_sec=args.timeout,
            warm_build=args.warm_build,
        )
        return wid, bkey, with_cnt, exe, bsec, bsize

    max_workers = max(1, min(int(args.build_workers), len(build_jobs) or 1))
    print(f"[build] compiling {len(build_jobs)} binaries (workers={max_workers}, thinlto={use_thinlto})...", flush=True)
    t_build0 = time.perf_counter()
    if max_workers == 1:
        build_results = [_run_build_job(j) for j in build_jobs]
    else:
        with ThreadPoolExecutor(max_workers=max_workers) as pool:
            build_results = list(pool.map(_run_build_job, build_jobs))
    print(f"[build] finished {len(build_results)} binaries in {time.perf_counter() - t_build0:.1f}s", flush=True)

    for wid, bkey, with_cnt, exe, bsec, bsize in build_results:
        if with_cnt:
            counter_bins[(wid, bkey)] = exe
        else:
            timed_bins[(wid, bkey)] = exe
        compile_rows.append(
            {
                "workload_id": wid,
                "binary_key": bkey,
                "instrumented": with_cnt,
                "build_sec": round(bsec, 3),
                "binary_bytes": bsize,
            }
        )

    counter_core = spci.select_pinned_core(
        core_profile=args.core_profile,
        explicit_cpu=args.explicit_cpu,
        max_sibling_util_pct=args.max_sibling_util,
    )
    counter_mask: Optional[int] = (
        counter_core.get("mask") if isinstance(counter_core.get("mask"), int) else None
    )

    b1_out: Dict[str, object] = {"configs": [c.config_id for c in B1_CONFIGS], "workloads": {}}
    for wl in b1_workloads:
        wid = wl.workload_id
        t_wl0 = time.perf_counter()
        print(f"[B1] starting {wid} (n_pairs={args.n_pairs}, steady={args.steady_samples}/{args.steady_warmup}, core={args.core_profile})...", flush=True)
        w_timed = {bkey: timed_bins[(wid, bkey)] for bkey in ("sscc_base", "sscc_fvs", "br_adaptive")}
        timing_steady = run_paired_timing_batch(
            wl,
            B1_CONFIGS,
            w_timed,
            base_env,
            samples=args.steady_samples,
            warmup=args.steady_warmup,
            quick=args.quick,
            n_pairs=args.n_pairs,
            order=args.order,
            core_profile=args.core_profile,
            explicit_cpu=args.explicit_cpu,
            max_sibling_util_pct=args.max_sibling_util,
            timeout_sec=args.timeout,
            allow_underpowered=args.allow_underpowered,
            label_prefix=f"B1_steady:{wid}",
        )
        vals = timing_steady["values_by_config_us"]
        pairs_steady: Dict[str, object] = {}
        for base_id, cand_id in (
            ("base_coupled", "fvs_coupled"),
            ("base_coupled", "base_decoupled"),
            ("base_coupled", "fvs_decoupled"),
            ("base_coupled", "base_fixed"),
            ("base_coupled", "fvs_fixed"),
            ("base_coupled", "br_adaptive"),
            ("base_decoupled", "fvs_decoupled"),
            ("base_fixed", "fvs_fixed"),
            ("br_adaptive", "base_coupled"),
            ("br_adaptive", "fvs_decoupled"),
        ):
            pairs_steady[f"{cand_id}_vs_{base_id}"] = spci.summarize_paired_comparison(
                vals[base_id],
                vals[cand_id],
                baseline_name=base_id,
                candidate_name=cand_id,
                unit="us",
                allow_underpowered=args.allow_underpowered,
            )

        counters_cold: Dict[str, object] = {}
        for cfg in B1_CONFIGS:
            counters_cold[cfg.config_id] = run_separate_counter_and_round_log(
                wl,
                cfg,
                counter_bins[(wid, cfg.binary_key)],
                base_env,
                samples=1,
                warmup=0,
                quick=args.quick,
                cpu_affinity_mask=counter_mask,
                timeout_sec=args.timeout,
            )

        alignment = check_fixed_major_alignment(
            counters_cold["base_fixed"]["round_summary"],
            counters_cold["fvs_fixed"]["round_summary"],
        )
        print(
            f"[B1] done {wid} in {time.perf_counter() - t_wl0:.1f}s "
            f"(fixed_align={alignment['exact_alignment']}, major_rounds={alignment['base_major_count']})",
            flush=True,
        )
        b1_out["workloads"][wid] = {
            "workload_id": wid,
            "workload_name": wl.name,
            "provenance": wl.provenance,
            "args": list(wl.quick_args if args.quick else wl.full_args),
            "fixed_interval": wl.fixed_interval_quick if args.quick else wl.fixed_interval_full,
            "timing_steady": timing_steady,
            "paired_comparisons_steady": pairs_steady,
            "counters_cold": counters_cold,
            "fixed_alignment": alignment,
        }

    b2_out: Dict[str, object] = {"configs": [c.config_id for c in B2_CONFIGS], "workloads": {}}
    for wl in b2_workloads:
        wid = wl.workload_id
        t_wl0 = time.perf_counter()
        print(f"[B2] starting {wid} (n_pairs={args.n_pairs}, cold=1/0, steady={args.steady_samples}/{args.steady_warmup}, core={args.core_profile})...", flush=True)
        w_timed = {bkey: timed_bins[(wid, bkey)] for bkey in ("sscc_base", "br_adaptive")}
        w_entry: Dict[str, object] = {
            "workload_id": wid,
            "workload_name": wl.name,
            "provenance": wl.provenance,
            "category": wl.category,
            "args": list(wl.quick_args if args.quick else wl.full_args),
        }
        for regime, (s_cnt, w_cnt) in (
            ("cold", (1, 0)),
            ("steady", (args.steady_samples, args.steady_warmup)),
        ):
            timing_r = run_paired_timing_batch(
                wl,
                B2_CONFIGS,
                w_timed,
                base_env,
                samples=s_cnt,
                warmup=w_cnt,
                quick=args.quick,
                n_pairs=args.n_pairs,
                order=args.order,
                core_profile=args.core_profile,
                explicit_cpu=args.explicit_cpu,
                max_sibling_util_pct=args.max_sibling_util,
                timeout_sec=args.timeout,
                allow_underpowered=args.allow_underpowered,
                label_prefix=f"B2_{regime}:{wid}",
            )
            vals_r = timing_r["values_by_config_us"]
            pairs_r: Dict[str, object] = {}
            for base_id, cand_id in (
                ("sscc_default", "sscc_minor_backoff"),
                ("sscc_default", "br_adaptive"),
                ("br_adaptive", "sscc_default"),
                ("br_adaptive", "sscc_minor_backoff"),
            ):
                pairs_r[f"{cand_id}_vs_{base_id}"] = spci.summarize_paired_comparison(
                    vals_r[base_id],
                    vals_r[cand_id],
                    baseline_name=base_id,
                    candidate_name=cand_id,
                    unit="us",
                    allow_underpowered=args.allow_underpowered,
                )
            counters_r: Dict[str, object] = {}
            for cfg in B2_CONFIGS:
                counters_r[cfg.config_id] = run_separate_counter_and_round_log(
                    wl,
                    cfg,
                    counter_bins[(wid, cfg.binary_key)],
                    base_env,
                    samples=s_cnt,
                    warmup=w_cnt,
                    quick=args.quick,
                    cpu_affinity_mask=counter_mask,
                    timeout_sec=args.timeout,
                )
            w_entry[f"timing_{regime}"] = timing_r
            w_entry[f"paired_comparisons_{regime}"] = pairs_r
            w_entry[f"counters_{regime}"] = counters_r
        print(f"[B2] done {wid} in {time.perf_counter() - t_wl0:.1f}s", flush=True)
        b2_out["workloads"][wid] = w_entry

    payload: Dict[str, object] = {
        "schema_version": 1,
        "meta": {
            "generated_utc": datetime.now(timezone.utc).isoformat(),
            "platform": platform.platform(),
            "machine": platform.machine(),
            "talqor_bin": str(talqor_bin),
            "talqor_version": talqor_ver,
            "backend": args.backend,
            "thinlto": use_thinlto,
            "experiment": args.experiment,
            "quick": args.quick,
            "n_pairs": args.n_pairs,
            "order": args.order,
            "steady_samples": args.steady_samples,
            "steady_warmup": args.steady_warmup,
            "core_profile": args.core_profile,
        },
        "compile_rows": compile_rows,
        "experiment_b1": b1_out if b1_workloads else None,
        "experiment_b2": b2_out if b2_workloads else None,
    }

    json_out = Path(args.json_out)
    md_out = Path(args.md_out)
    json_out.parent.mkdir(parents=True, exist_ok=True)
    md_out.parent.mkdir(parents=True, exist_ok=True)
    json_out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    md_out.write_text(_render_markdown(payload).rstrip("\n") + "\n", encoding="utf-8", newline="\n")
    print(f"Wrote {json_out} and {md_out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
