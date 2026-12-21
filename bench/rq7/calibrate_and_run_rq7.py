#!/usr/bin/env python3
"""Phase 7D RQ7 2D Mechanism Grid Pre-Calibrator, Instrumentation Verifier & Runner.

Implements the complete pre-specified protocol from
`docs/research/2026-12-21-phase6-ecoop-audit/kit/`:
  - `experiment-grid.csv`: 49 cells (`x in {2,4,8,16,32,64,128}` x `y in {0,10,25,50,75,90,100}`)
    x 3 variants (`B`: BR_CSR, `F`: SSCC_Base_Dirty force_all, `C`: SSCC_Base_Dirty checked;
    DFS-FVS OFF) x 2 schedules (`U`: common_per_epoch, `A`: adaptive) = 294 configs.
  - `run-order.csv`: 1,470 balanced paired blocks x 6 variants = 8,820 timed processes/platform
    (6 seeds `1201..1206`, 5 repeats/seed, exact position balance).
  - Supplementary controls reported strictly separately:
      (i)  `rq7_control_acyclic_tree.tq`  — same-type acyclic tree
      (ii) `rq7_control_inring_decref.tq` — in-ring temporary owning handles

Strict scientific separation guarantees:
  1. Counter-only pre-calibration (`calibrate`): measures base `(D_0, S)` via `epochs=M` minus
     `epochs=0` delta (100% excluding warmup, setup, and exit cleanup), solves
     `extra_decrefs_epoch` so `|x_meas - x_target| / x_target <= 5%` before ANY formal timing,
     and marks unreachable coordinates (`reachable=False`, never substituting zero).
  2. Separate instrumentation & correctness verification (`verify`): runs `--runtime-counters-json`
     + `TALQOR_GC_ROUND_LOG` (logging `D_nz`, `P_enq`, `purple_already_buffered`, `S`, `(1-e)S`,
     `I_W`, `repeated_node_visits` vs `total_nodes_visited`, pause quantiles, exit pending bytes,
     `alloc_idx` parity across `UB/UF/UC`, `CHECKSUM` parity, and `0` leaks), plus `verify_mode=1`
     strict logical-ID root-array `y_meas` verification across all epochs.
  3. Uninstrumented formal timing (`run`): executes exact `kit/run-order.csv` order with
     resumable JSONL checkpointing, hard-guarding every timed build/run via
     `stats_paired_ci.assert_uninstrumented_cmd`, pinning CPU cores on Windows (`win_proc.py`)
     and Linux (`measure_rss_exec.c`), and never filling timeouts/errors/unreachable rows with 0.

Run `--self-test` for fast pure-Python validation (zero benchmarks launched, zero CPU load).
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import os
import platform
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

RQ7_DIR = Path(__file__).resolve().parent
BENCH_DIR = RQ7_DIR.parent
REPO_ROOT = BENCH_DIR.parent
AWFY_DIR = BENCH_DIR / "awfy"
LINUX_ORC_DIR = BENCH_DIR / "linux_nim_orc"
KIT_DIR = REPO_ROOT / "docs" / "research" / "2026-12-21-phase6-ecoop-audit" / "kit"
DEFAULT_GRID_CSV = KIT_DIR / "experiment-grid.csv"
DEFAULT_ORDER_CSV = KIT_DIR / "run-order.csv"
DEFAULT_WORKLOAD_TQ = RQ7_DIR / "rq7_grid_workload.tq"
DEFAULT_TREE_CONTROL_TQ = RQ7_DIR / "rq7_control_acyclic_tree.tq"
DEFAULT_INRING_CONTROL_TQ = RQ7_DIR / "rq7_control_inring_decref.tq"
DEFAULT_RESULTS_DIR = RQ7_DIR / "results"
DEFAULT_BUILD_DIR = RQ7_DIR / "build"

for _p in (str(BENCH_DIR), str(AWFY_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import stats_paired_ci as spci  # noqa: E402

try:
    import win_proc as _win_proc  # type: ignore[import-not-found]
except Exception:
    _win_proc = None

SCHEMA_VERSION = "phase7d_rq7_v1"
DEFAULT_WINDOWS_CPU = 18  # Intel i7-13700H non-HT E-core
DEFAULT_LINUX_CPU = 206   # Intel Xeon Platinum 8470Q isolated physical core
DEFAULT_WINDOWS_VCVARS = Path(
    r"C:\Program Files\Microsoft Visual Studio\2022\Enterprise\VC\Auxiliary\Build\vcvars64.bat"
)
DEFAULT_WINDOWS_LLVM_BIN = Path(r"G:\Programs\LLVM\bin")
RSS_WRAPPER_SRC = LINUX_ORC_DIR / "measure_rss_exec.c"
RSS_WRAPPER_MAX_FLOOR_KB = 2560

UNIFIED_SENTINEL_BUDGET_OBJECTS = 1_000_000_000
MAX_CALIBRATION_REL_ERR = 0.05
COUNTERS_PREFIX = "RUNTIME_COUNTERS_JSON "

RQ7_TIMING_RE = re.compile(r"^RQ7_TIMING\s+(-?[0-9]+)\s+(-?[0-9]+)\s+(-?[0-9]+)\s*$")
RQ7_SUMMARY_RE = re.compile(
    r"^RQ7_SUMMARY\s+([0-9]+)\s+([0-9]+)\s+([0-9]+)\s+([0-9]+)\s+([0-9]+)\s+"
    r"([0-9]+)\s+([0-9]+)\s+([0-9]+)\s+([0-9]+)\s*$"
)
EPOCH_VERIFY_RE = re.compile(
    r"^EPOCH_VERIFY\s+([0-9]+)\s+([0-9]+)\s+([0-9]+)\s+([0-9]+)\s+([0-9]+(?:\.[0-9]+)?)\s*$"
)
CHECKSUM_RE = re.compile(r"^CHECKSUM\s+(-?[0-9]+)\s*$")
RESULT_VERIFIED_RE = re.compile(r"^RESULT\b.*\bverified=true\b")

EXPECTED_X_TARGETS: Tuple[int, ...] = (2, 4, 8, 16, 32, 64, 128)
EXPECTED_Y_TARGETS: Tuple[int, ...] = (0, 10, 25, 50, 75, 90, 100)
EXPECTED_SEEDS: Tuple[int, ...] = (1201, 1202, 1203, 1204, 1205, 1206)
VARIANT_CODES: Tuple[str, ...] = ("UB", "UF", "UC", "AB", "AF", "AC")


# ---------------------------------------------------------------------------
# Data models & frozen variant flag definitions
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class VariantSpec:
    code: str            # UB | UF | UC | AB | AF | AC
    collector: str       # BR_CSR | SSCC_Base_Dirty
    store_barrier: str   # not_applicable | force_all | checked
    schedule: str        # common_per_epoch | adaptive
    explicit_epoch_gc: int
    build_flags: Tuple[str, ...]
    env_overrides: Tuple[Tuple[str, str], ...]
    is_sscc: bool


VARIANT_SPECS: Dict[str, VariantSpec] = {
    "UB": VariantSpec(
        code="UB",
        collector="BR_CSR",
        store_barrier="not_applicable",
        schedule="common_per_epoch",
        explicit_epoch_gc=1,
        build_flags=(
            "--cycle-collector=br-fixed",
            "--sscc-adj=csr",
            f"--gc-budget-objects={UNIFIED_SENTINEL_BUDGET_OBJECTS}",
        ),
        env_overrides=(),
        is_sscc=False,
    ),
    "UF": VariantSpec(
        code="UF",
        collector="SSCC_Base_Dirty",
        store_barrier="force_all",
        schedule="common_per_epoch",
        explicit_epoch_gc=1,
        build_flags=(
            "--cycle-collector=sscc",
            "--sscc-adj=csr",
            "--sscc-elision=none",
            "--sscc-cascade=dirty-seed",
            f"--gc-budget-objects={UNIFIED_SENTINEL_BUDGET_OBJECTS}",
        ),
        env_overrides=(
            ("TALQOR_SSCC_COMPRESS_FVS", "0"),
            ("TALQOR_SSCC_CASCADE", "dirty-seed"),
        ),
        is_sscc=True,
    ),
    "UC": VariantSpec(
        code="UC",
        collector="SSCC_Base_Dirty",
        store_barrier="checked",
        schedule="common_per_epoch",
        explicit_epoch_gc=1,
        build_flags=(
            "--cycle-collector=sscc",
            "--sscc-adj=csr",
            "--sscc-elision=full",
            "--sscc-cascade=dirty-seed",
            f"--gc-budget-objects={UNIFIED_SENTINEL_BUDGET_OBJECTS}",
        ),
        env_overrides=(
            ("TALQOR_SSCC_COMPRESS_FVS", "0"),
            ("TALQOR_SSCC_CASCADE", "dirty-seed"),
        ),
        is_sscc=True,
    ),
    "AB": VariantSpec(
        code="AB",
        collector="BR_CSR",
        store_barrier="not_applicable",
        schedule="adaptive",
        explicit_epoch_gc=0,
        build_flags=(
            "--cycle-collector=br-adaptive",
            "--sscc-adj=csr",
        ),
        env_overrides=(),
        is_sscc=False,
    ),
    "AF": VariantSpec(
        code="AF",
        collector="SSCC_Base_Dirty",
        store_barrier="force_all",
        schedule="adaptive",
        explicit_epoch_gc=0,
        build_flags=(
            "--cycle-collector=sscc",
            "--sscc-adj=csr",
            "--sscc-elision=none",
            "--sscc-cascade=dirty-seed",
            "--sscc-major-budget=anti-inversion",
            "--sscc-minor-backoff",
        ),
        env_overrides=(
            ("TALQOR_SSCC_COMPRESS_FVS", "0"),
            ("TALQOR_SSCC_CASCADE", "dirty-seed"),
            ("TALQOR_SSCC_MAJOR_BUDGET_MODE", "anti-inversion"),
            ("TALQOR_SSCC_MINOR_BACKOFF", "1"),
        ),
        is_sscc=True,
    ),
    "AC": VariantSpec(
        code="AC",
        collector="SSCC_Base_Dirty",
        store_barrier="checked",
        schedule="adaptive",
        explicit_epoch_gc=0,
        build_flags=(
            "--cycle-collector=sscc",
            "--sscc-adj=csr",
            "--sscc-elision=full",
            "--sscc-cascade=dirty-seed",
            "--sscc-major-budget=anti-inversion",
            "--sscc-minor-backoff",
        ),
        env_overrides=(
            ("TALQOR_SSCC_COMPRESS_FVS", "0"),
            ("TALQOR_SSCC_CASCADE", "dirty-seed"),
            ("TALQOR_SSCC_MAJOR_BUDGET_MODE", "anti-inversion"),
            ("TALQOR_SSCC_MINOR_BACKOFF", "1"),
        ),
        is_sscc=True,
    ),
}


@dataclass(frozen=True)
class GridConfig:
    cell_id: str
    config_id: str
    variant_code: str
    x_target: int
    y_target_pct: int
    initial_rings: int
    nodes_per_ring: int
    persistent_rings: int
    new_rings_per_epoch: int
    replaced_old_rings_per_epoch: int
    discarded_new_rings_per_epoch: int
    measured_epochs: int
    collector: str
    store_barrier: str
    schedule: str
    seed_count: int
    paired_blocks_per_seed: int
    planned_runs_per_platform: int
    status: str


@dataclass(frozen=True)
class RunOrderRow:
    order_index: int
    block_id: str
    position: int
    cell_id: str
    config_id: str
    variant_code: str
    workload_seed: int
    repeat_index: int
    status: str


# ---------------------------------------------------------------------------
# CSV loading & structural validation
# ---------------------------------------------------------------------------

def load_experiment_grid(csv_path: Path) -> Tuple[List[GridConfig], Dict[str, GridConfig]]:
    configs: List[GridConfig] = []
    by_id: Dict[str, GridConfig] = {}
    with csv_path.open("r", encoding="utf-8", newline="") as fh:
        reader = csv.DictReader(fh)
        for row in reader:
            cfg_id = row["config_id"].strip()
            vcode = cfg_id.rsplit("_", 1)[-1]
            if vcode not in VARIANT_SPECS:
                raise ValueError(f"Unknown variant suffix {vcode!r} in config_id={cfg_id!r}")
            vspec = VARIANT_SPECS[vcode]
            collector = row["collector"].strip()
            barrier = row["store_barrier"].strip()
            sched = row["schedule"].strip()
            if (collector, barrier, sched) != (vspec.collector, vspec.store_barrier, vspec.schedule):
                raise ValueError(
                    f"Config {cfg_id} mismatch: CSV={(collector, barrier, sched)} vs "
                    f"spec={(vspec.collector, vspec.store_barrier, vspec.schedule)}"
                )
            cfg = GridConfig(
                cell_id=row["cell_id"].strip(),
                config_id=cfg_id,
                variant_code=vcode,
                x_target=int(row["x_target"]),
                y_target_pct=int(row["y_target_pct"]),
                initial_rings=int(row["initial_rings"]),
                nodes_per_ring=int(row["nodes_per_ring"]),
                persistent_rings=int(row["persistent_rings"]),
                new_rings_per_epoch=int(row["new_rings_per_epoch"]),
                replaced_old_rings_per_epoch=int(row["replaced_old_rings_per_epoch"]),
                discarded_new_rings_per_epoch=int(row["discarded_new_rings_per_epoch"]),
                measured_epochs=int(row["measured_epochs"]),
                collector=collector,
                store_barrier=barrier,
                schedule=sched,
                seed_count=int(row["seed_count"]),
                paired_blocks_per_seed=int(row["paired_blocks_per_seed"]),
                planned_runs_per_platform=int(row["planned_runs_per_platform"]),
                status=row["status"].strip(),
            )
            if cfg.persistent_rings + cfg.replaced_old_rings_per_epoch != cfg.initial_rings:
                raise ValueError(f"Ring conservation mismatch in {cfg_id}")
            if cfg.discarded_new_rings_per_epoch != cfg.persistent_rings:
                raise ValueError(f"Discarded ring mismatch in {cfg_id}")
            configs.append(cfg)
            by_id[cfg_id] = cfg
    return configs, by_id


def load_run_order(
    csv_path: Path, grid_by_id: Mapping[str, GridConfig]
) -> List[RunOrderRow]:
    rows: List[RunOrderRow] = []
    with csv_path.open("r", encoding="utf-8", newline="") as fh:
        reader = csv.DictReader(fh)
        for row in reader:
            cfg_id = row["config_id"].strip()
            if cfg_id not in grid_by_id:
                raise ValueError(f"run-order config_id={cfg_id!r} missing from experiment-grid.csv")
            cell_id = row["cell_id"].strip()
            if grid_by_id[cfg_id].cell_id != cell_id:
                raise ValueError(f"cell_id mismatch for {cfg_id}: {cell_id}")
            rows.append(
                RunOrderRow(
                    order_index=int(row["order_index"]),
                    block_id=row["block_id"].strip(),
                    position=int(row["position"]),
                    cell_id=cell_id,
                    config_id=cfg_id,
                    variant_code=cfg_id.rsplit("_", 1)[-1],
                    workload_seed=int(row["workload_seed"]),
                    repeat_index=int(row["repeat_index"]),
                    status=row["status"].strip(),
                )
            )
    rows.sort(key=lambda r: r.order_index)
    return rows


def validate_kit_plan(
    configs: Sequence[GridConfig], order_rows: Sequence[RunOrderRow]
) -> Dict[str, object]:
    cells = sorted({c.cell_id for c in configs})
    xs = sorted({c.x_target for c in configs})
    ys = sorted({c.y_target_pct for c in configs})
    seeds = sorted({r.workload_seed for r in order_rows})
    blocks = sorted({r.block_id for r in order_rows})
    pos_balance = Counter((r.variant_code, r.position) for r in order_rows)

    if len(configs) != 294 or len(cells) != 49:
        raise ValueError(f"Expected 294 configs / 49 cells, got {len(configs)} / {len(cells)}")
    if tuple(xs) != EXPECTED_X_TARGETS or tuple(ys) != EXPECTED_Y_TARGETS:
        raise ValueError(f"Unexpected grid axes x={xs}, y={ys}")
    if len(order_rows) != 8820 or len(blocks) != 1470:
        raise ValueError(f"Expected 8820 rows / 1470 blocks, got {len(order_rows)} / {len(blocks)}")
    if tuple(seeds) != EXPECTED_SEEDS:
        raise ValueError(f"Unexpected seeds {seeds}")
    for vc in VARIANT_CODES:
        for pos in range(1, 7):
            if pos_balance[(vc, pos)] != 245:
                raise ValueError(
                    f"Imbalanced Latin position ({vc}, pos={pos}): {pos_balance[(vc, pos)]} != 245"
                )
    return {
        "configs": len(configs),
        "cells": len(cells),
        "order_rows": len(order_rows),
        "blocks": len(blocks),
        "seeds": seeds,
        "x_targets": xs,
        "y_targets": ys,
        "position_balance_per_cell_variant": 245,
    }


# ---------------------------------------------------------------------------
# Parsing helpers for RQ7 stdout, runtime counters JSON, & GC round log
# ---------------------------------------------------------------------------

def parse_rq7_stdout(stdout: str) -> Dict[str, object]:
    timing: Optional[Tuple[int, int, int]] = None
    summary: Optional[Dict[str, int]] = None
    epoch_verifies: List[Dict[str, object]] = []
    checksum: Optional[int] = None
    verified = False

    for raw in stdout.splitlines():
        line = raw.strip()
        if not line:
            continue
        m_t = RQ7_TIMING_RE.match(line)
        if m_t:
            timing = (int(m_t.group(1)), int(m_t.group(2)), int(m_t.group(3)))
            continue
        m_s = RQ7_SUMMARY_RE.match(line)
        if m_s:
            summary = {
                "workload_seed": int(m_s.group(1)),
                "y_target_pct": int(m_s.group(2)),
                "extra_decrefs_epoch": int(m_s.group(3)),
                "measured_epochs": int(m_s.group(4)),
                "explicit_epoch_gc": int(m_s.group(5)),
                "pool_size": int(m_s.group(6)),
                "distinct_pool_touched": int(m_s.group(7)),
                "total_explicit_reclaimed": int(m_s.group(8)),
                "exit_reclaimed": int(m_s.group(9)),
            }
            continue
        m_ev = EPOCH_VERIFY_RE.match(line)
        if m_ev:
            epoch_verifies.append(
                {
                    "epoch": int(m_ev.group(1)),
                    "live_nodes": int(m_ev.group(2)),
                    "surviving_initial_nodes": int(m_ev.group(3)),
                    "surviving_initial_rings": int(m_ev.group(4)),
                    "y_meas_pct": float(m_ev.group(5)),
                }
            )
            continue
        m_c = CHECKSUM_RE.match(line)
        if m_c:
            checksum = int(m_c.group(1))
            continue
        if RESULT_VERIFIED_RE.match(line):
            verified = True

    if not verified or timing is None or summary is None or checksum is None:
        raise RuntimeError(
            f"Incomplete RQ7 stdout (verified={verified}, timing={timing}, "
            f"summary={summary}, checksum={checksum}):\n{stdout[:1000]}"
        )
    mid_ns, exit_ns, tot_ns = timing
    if mid_ns < 0 or exit_ns < 0 or tot_ns != mid_ns + exit_ns:
        raise RuntimeError(f"Non-additive RQ7_TIMING: mid={mid_ns}, exit={exit_ns}, total={tot_ns}")
    return {
        "mid_run_ns": mid_ns,
        "exit_cleanup_ns": exit_ns,
        "total_ns": tot_ns,
        "mid_run_ms": round(mid_ns / 1e6, 6),
        "exit_cleanup_ms": round(exit_ns / 1e6, 6),
        "total_ms": round(tot_ns / 1e6, 6),
        "checksum": checksum,
        "summary": summary,
        "epoch_verifies": epoch_verifies,
    }


def extract_runtime_counters_json(stdout: str, stderr: str) -> Optional[Dict[str, object]]:
    for stream in (stderr, stdout):
        for raw in reversed(stream.splitlines()):
            s = raw.strip()
            if s.startswith(COUNTERS_PREFIX):
                return json.loads(s[len(COUNTERS_PREFIX):].strip())
    return None


def parse_gc_round_log(path: Path) -> List[Dict[str, object]]:
    if not path.is_file():
        return []
    out: List[Dict[str, object]] = []
    for raw in path.read_text(encoding="utf-8", errors="replace").splitlines():
        s = raw.strip()
        if s:
            out.append(json.loads(s))
    return out


def compute_measured_window_ds(
    cnt_measured: Mapping[str, object], cnt_zero_epoch: Mapping[str, object]
) -> Tuple[int, int]:
    """Return exact measured-epoch (D_nz, S_cycle_capable) via epochs=M minus epochs=0 delta.

    Excludes warmup, initial epoch-0 construction, and exit cleanup identically.
    """
    def _i(m: Mapping[str, object], k: str) -> int:
        v = m.get(k, 0)
        return int(v) if isinstance(v, (int, float)) else 0

    d_nz = _i(cnt_measured, "decref_nonzero_cycle_capable") - _i(
        cnt_zero_epoch, "decref_nonzero_cycle_capable"
    )
    s_meas = (
        _i(cnt_measured, "sscc_dyn_barriers_executed")
        - _i(cnt_measured, "sscc_witness_acyclic_skipped")
    ) - (
        _i(cnt_zero_epoch, "sscc_dyn_barriers_executed")
        - _i(cnt_zero_epoch, "sscc_witness_acyclic_skipped")
    )
    return d_nz, s_meas


def solve_extra_decrefs_per_epoch(
    x_target: float, d_base: int, s_base: int, measured_epochs: int
) -> Tuple[int, bool, float]:
    """Analytically solve `extra_decrefs_epoch` for target `x = D_nz / S`.

    Returns `(extra_decrefs_epoch, reachable, predicted_x)`.
    Never fabricates a negative extra count; if `d_base / s_base > x_target * 1.05`,
    marks `reachable = False` and returns `0`.
    """
    if s_base <= 0 or measured_epochs <= 0:
        return 0, False, float("nan")
    base_x = d_base / s_base
    if base_x > x_target * (1.0 + MAX_CALIBRATION_REL_ERR):
        return 0, False, base_x
    needed_total = max(0, int(round(x_target * s_base - d_base)))
    per_epoch = max(0, int(round(needed_total / measured_epochs)))
    pred_x = (d_base + per_epoch * measured_epochs) / s_base
    return per_epoch, True, pred_x


def check_alloc_idx_parity(
    rounds_by_variant: Mapping[str, Sequence[Mapping[str, object]]]
) -> Dict[str, object]:
    """Verify identical per-round `alloc_idx` across `UB`, `UF`, `UC` (`common_per_epoch`)."""
    keys = [k for k in ("UB", "UF", "UC") if k in rounds_by_variant]
    if len(keys) < 2:
        return {"checked": False, "aligned": False, "reason": "fewer than 2 U variants"}
    idx_map = {k: [int(r.get("alloc_idx", -1)) for r in rounds_by_variant[k]] for k in keys}
    recl_map = {k: [int(r.get("reclaimed_nodes", -1)) for r in rounds_by_variant[k]] for k in keys}
    ref = keys[0]
    alloc_ok = all(idx_map[k] == idx_map[ref] for k in keys[1:])
    recl_ok = all(recl_map[k] == recl_map[ref] for k in keys[1:])
    return {
        "checked": True,
        "aligned": bool(alloc_ok and recl_ok),
        "alloc_idx_identical": alloc_ok,
        "reclaimed_nodes_identical": recl_ok,
        "round_count": len(idx_map[ref]),
        "alloc_indices": idx_map,
    }


# ---------------------------------------------------------------------------
# Platform environment, binary compilation, & pinned execution
# ---------------------------------------------------------------------------

def resolve_platform(requested: str) -> str:
    if requested in ("windows", "linux"):
        return requested
    return "windows" if sys.platform == "win32" else "linux"


def default_talqor_bin(plat: str) -> Path:
    name = "talqor.exe" if plat == "windows" else "talqor"
    local = REPO_ROOT / "target" / "release" / name
    if local.is_file():
        return local
    return local


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_commit_sha() -> str:
    cp = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    return cp.stdout.strip() if cp.returncode == 0 else "unknown"


def query_talqor_version(talqor_bin: Path, env: Mapping[str, str]) -> str:
    cp = subprocess.run(
        [str(talqor_bin), "version"],
        env=dict(env),
        capture_output=True,
        text=True,
        check=False,
    )
    return (cp.stdout.strip() or cp.stderr.strip() or "unknown").splitlines()[0]


def load_platform_env(plat: str, vcvars_path: Path, llvm_bin_dir: Path) -> Dict[str, str]:
    env = dict(os.environ)
    if plat != "windows" or sys.platform != "win32":
        return env
    if vcvars_path.is_file():
        cp = subprocess.run(
            ["cmd", "/c", f'call "{vcvars_path}" >nul && set'],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        if cp.returncode == 0:
            for line in cp.stdout.splitlines():
                if "=" in line:
                    k, v = line.split("=", 1)
                    if k:
                        env[k] = v
    if llvm_bin_dir.is_dir():
        env["PATH"] = f"{llvm_bin_dir};{env.get('PATH', '')}"
        env.setdefault("LLVM_SYS_180_PREFIX", str(llvm_bin_dir.parent))
    return env


def build_linux_rss_wrapper(build_dir: Path, env: Mapping[str, str]) -> Optional[Path]:
    if sys.platform == "win32" or not RSS_WRAPPER_SRC.is_file():
        return None
    build_dir.mkdir(parents=True, exist_ok=True)
    wrapper = build_dir / "measure_rss_exec"
    if not wrapper.is_file() or wrapper.stat().st_mtime < RSS_WRAPPER_SRC.stat().st_mtime:
        cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
        if not cc:
            return None
        cp = subprocess.run(
            [cc, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-o", str(wrapper), str(RSS_WRAPPER_SRC)],
            env=dict(env),
            capture_output=True,
            text=True,
            check=False,
        )
        if cp.returncode != 0:
            return None
    cp = subprocess.run([str(wrapper), "--self-test"], env=dict(env), capture_output=True, text=True, check=False)
    if cp.returncode != 0:
        return None
    meta = json.loads(cp.stdout.strip().splitlines()[-1])
    if not (0 < int(meta.get("ru_maxrss_kb", -1)) < RSS_WRAPPER_MAX_FLOOR_KB):
        return None
    return wrapper


def build_variant_binary(
    source_tq: Path,
    variant: VariantSpec,
    *,
    plat: str,
    build_dir: Path,
    talqor_bin: Path,
    env: Mapping[str, str],
    backend: str,
    llvm_opt: str,
    use_thinlto: bool,
    counters: bool,
    timeout_sec: float = 180.0,
    force_rebuild: bool = False,
) -> Tuple[Path, List[str], bool]:
    """Compile (or reuse up-to-date) RQ7 binary (timed OR `--runtime-counters-json`)."""
    source_tq = source_tq.resolve()
    build_dir.mkdir(parents=True, exist_ok=True)
    ext = ".exe" if plat == "windows" else ""
    tag = "counters" if counters else "timed"
    exe = build_dir / f"{source_tq.stem}_{variant.code}_{backend}_{tag}{ext}"

    def _cmd(thinlto: bool) -> List[str]:
        c = [
            str(talqor_bin),
            "build",
            str(source_tq),
            f"--backend={backend}",
            "-O2",
        ]
        if backend == "llvm":
            c.append(f"--llvm-opt={llvm_opt}")
            if thinlto:
                c.append("--thinlto")
        c.extend(variant.build_flags)
        c.extend(["-o", str(exe)])
        if counters:
            c.append("--runtime-counters-json")
        else:
            spci.assert_uninstrumented_cmd(c, label=f"RQ7 timed build {source_tq.name}/{variant.code}")
        return c

    want_thinlto = bool(use_thinlto and backend == "llvm")
    cmd = _cmd(want_thinlto)
    if (
        not force_rebuild
        and exe.is_file()
        and exe.stat().st_size > 0
        and exe.stat().st_mtime >= source_tq.stat().st_mtime
    ):
        return exe, cmd, want_thinlto
    cp = subprocess.run(
        cmd,
        cwd=str(RQ7_DIR),
        env=dict(env),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout_sec,
        check=False,
    )
    thinlto_used = want_thinlto
    if cp.returncode != 0 and want_thinlto:
        fallback = _cmd(False)
        cp2 = subprocess.run(
            fallback,
            cwd=str(RQ7_DIR),
            env=dict(env),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_sec,
            check=False,
        )
        if cp2.returncode == 0:
            cp = cp2
            cmd = fallback
            thinlto_used = False
    if cp.returncode != 0:
        raise RuntimeError(
            f"Build failed for {source_tq.name}/{variant.code} (counters={counters}, rc={cp.returncode}):\n"
            f"CMD: {' '.join(cmd)}\nSTDOUT:\n{cp.stdout}\nSTDERR:\n{cp.stderr}"
        )
    return exe, cmd, thinlto_used


def run_rq7_process(
    exe: Path,
    variant: VariantSpec,
    *,
    workload_seed: int,
    y_target_pct: int,
    extra_decrefs_epoch: int,
    measured_epochs: int,
    warmup_epochs: int,
    verify_mode: int,
    initial_rings: int,
    nodes_per_ring: int,
    plat: str,
    env: Mapping[str, str],
    timeout_sec: float,
    expect_counters: bool,
    round_log_path: Optional[Path] = None,
    win_cpu_mask: Optional[int] = None,
    linux_cpu_id: Optional[int] = None,
    linux_rss_wrapper: Optional[Path] = None,
) -> Dict[str, object]:
    args = [
        str(exe),
        str(workload_seed),
        str(y_target_pct),
        str(extra_decrefs_epoch),
        str(measured_epochs),
        str(variant.explicit_epoch_gc),
        str(warmup_epochs),
        str(verify_mode),
        str(initial_rings),
        str(nodes_per_ring),
    ]
    if not expect_counters:
        spci.assert_uninstrumented_cmd(args, label=f"RQ7 timed run {variant.code}")

    proc_env = dict(env)
    for k, v in variant.env_overrides:
        proc_env[k] = v
    if round_log_path is not None:
        if round_log_path.exists():
            round_log_path.unlink()
        proc_env["TALQOR_GC_ROUND_LOG"] = str(round_log_path)
    else:
        proc_env.pop("TALQOR_GC_ROUND_LOG", None)

    peak_rss_kb: Optional[int] = None
    rss_source = "unavailable"
    affinity_verified = True
    t0 = time.perf_counter()

    try:
        if plat == "windows" and _win_proc is not None and not expect_counters:
            res = _win_proc.run_process(
                args,
                cwd=RQ7_DIR,
                env=proc_env,
                timeout_sec=timeout_sec,
                label=f"rq7_{variant.code}",
                cpu_affinity_mask=win_cpu_mask,
                measure_job_rss=False,
            )
            os_wall_ms = round(res.elapsed_sec * 1000.0, 6)
            rc = res.returncode
            stdout, stderr = res.stdout, res.stderr
            if res.peak_rss_bytes is not None:
                peak_rss_kb = int(round(res.peak_rss_bytes / 1024.0))
                rss_source = "win32_peak_working_set"
            affinity_verified = bool(res.affinity_verified)
        elif plat == "linux" and linux_rss_wrapper is not None and not expect_counters:
            with tempfile.TemporaryDirectory(prefix="talqor_rq7_rss_") as td:
                meta_path = Path(td) / "meta.json"
                wcmd = [str(linux_rss_wrapper), "--meta-file", str(meta_path)]
                if linux_cpu_id is not None:
                    wcmd.extend(["--core", str(linux_cpu_id)])
                wcmd.extend(["--", *args])
                cp = subprocess.run(
                    wcmd,
                    cwd=str(RQ7_DIR),
                    env=proc_env,
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                    timeout=timeout_sec,
                    check=False,
                )
                os_wall_ms = round((time.perf_counter() - t0) * 1000.0, 6)
                stdout, stderr = cp.stdout, cp.stderr
                if meta_path.is_file():
                    meta = json.loads(meta_path.read_text(encoding="utf-8"))
                    rc = int(meta.get("exit_code", cp.returncode))
                    peak_rss_kb = int(meta.get("ru_maxrss_kb", -1))
                    rss_source = "measure_rss_exec"
                else:
                    rc = cp.returncode
        else:
            run_cmd = (
                ["taskset", "-c", str(linux_cpu_id), *args]
                if (plat == "linux" and linux_cpu_id is not None and shutil.which("taskset") and not expect_counters)
                else args
            )
            cp = subprocess.run(
                run_cmd,
                cwd=str(RQ7_DIR),
                env=proc_env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=timeout_sec,
                check=False,
            )
            os_wall_ms = round((time.perf_counter() - t0) * 1000.0, 6)
            rc = cp.returncode
            stdout, stderr = cp.stdout, cp.stderr
    except subprocess.TimeoutExpired:
        return {
            "status": "timeout",
            "failure_reason": f"Timeout after {timeout_sec}s",
            "os_wall_ms": round((time.perf_counter() - t0) * 1000.0, 6),
            "peak_rss_kb": None,
            "rss_source": rss_source,
            "affinity_verified": False,
        }

    if rc != 0:
        return {
            "status": "error",
            "failure_reason": f"exit_code={rc}: {stderr.strip()[:400]}",
            "os_wall_ms": os_wall_ms,
            "peak_rss_kb": peak_rss_kb,
            "rss_source": rss_source,
            "affinity_verified": affinity_verified,
        }

    try:
        parsed = parse_rq7_stdout(stdout)
    except Exception as exc:
        return {
            "status": "error",
            "failure_reason": f"parse_error: {exc}",
            "os_wall_ms": os_wall_ms,
            "peak_rss_kb": peak_rss_kb,
            "rss_source": rss_source,
            "affinity_verified": affinity_verified,
        }

    counters_json = extract_runtime_counters_json(stdout, stderr) if expect_counters else None
    if expect_counters and counters_json is None:
        return {
            "status": "error",
            "failure_reason": "Missing RUNTIME_COUNTERS_JSON in instrumented run",
            "os_wall_ms": os_wall_ms,
            "peak_rss_kb": peak_rss_kb,
            "rss_source": rss_source,
            "affinity_verified": affinity_verified,
        }
    rounds = parse_gc_round_log(round_log_path) if round_log_path is not None else []
    return {
        "status": "ok",
        "failure_reason": None,
        "os_wall_ms": os_wall_ms,
        "peak_rss_kb": peak_rss_kb,
        "rss_source": rss_source,
        "affinity_verified": affinity_verified,
        **parsed,
        "counters": counters_json,
        "gc_rounds": rounds,
    }


# ---------------------------------------------------------------------------
# Pass 1: Counter-only Pre-Calibration (`x = D_nz / S` within +-5%)
# ---------------------------------------------------------------------------

def calibrate_grid(
    *,
    source_tq: Path,
    configs: Sequence[GridConfig],
    seeds: Sequence[int],
    plat: str,
    talqor_bin: Path,
    build_dir: Path,
    out_path: Path,
    env: Mapping[str, str],
    backend: str,
    llvm_opt: str,
    use_thinlto: bool,
    warmup_epochs: int,
    timeout_sec: float,
    cell_filter: Optional[Sequence[str]] = None,
    epochs_override: Optional[int] = None,
    workers: int = 1,
) -> Dict[str, object]:
    """Run counter-only pre-calibration on `UF` (force_all) to measure (D_0, S) and solve extra_decrefs."""
    uf_spec = VARIANT_SPECS["UF"]
    uf_exe, uf_cmd, thinlto_used = build_variant_binary(
        source_tq,
        uf_spec,
        plat=plat,
        build_dir=build_dir,
        talqor_bin=talqor_bin,
        env=env,
        backend=backend,
        llvm_opt=llvm_opt,
        use_thinlto=use_thinlto,
        counters=True,
    )

    # Deduplicate unique cells from experiment-grid.csv
    cells_by_id: Dict[str, GridConfig] = {}
    for cfg in configs:
        if cfg.cell_id not in cells_by_id:
            cells_by_id[cfg.cell_id] = cfg
    cell_ids = sorted(cells_by_id.keys())
    if cell_filter:
        allow = set(cell_filter)
        cell_ids = [c for c in cell_ids if c in allow]

    # Step 1: measure base (D_0, S_base) once per unique (y_target_pct, seed, geometry)
    unique_base_keys = sorted(
        {
            (
                cells_by_id[cid].y_target_pct,
                seed,
                epochs_override if epochs_override is not None else cells_by_id[cid].measured_epochs,
                cells_by_id[cid].initial_rings,
                cells_by_id[cid].nodes_per_ring,
            )
            for cid in cell_ids
            for seed in seeds
        }
    )

    def _measure_base(bkey: Tuple[int, int, int, int, int]) -> Tuple[Tuple[int, int, int, int, int], Dict[str, object]]:
        y_pct, seed, epochs, init_rings, npr = bkey
        r0 = run_rq7_process(
            uf_exe,
            uf_spec,
            workload_seed=seed,
            y_target_pct=y_pct,
            extra_decrefs_epoch=0,
            measured_epochs=0,
            warmup_epochs=warmup_epochs,
            verify_mode=0,
            initial_rings=init_rings,
            nodes_per_ring=npr,
            plat=plat,
            env=env,
            timeout_sec=timeout_sec,
            expect_counters=True,
        )
        rM = run_rq7_process(
            uf_exe,
            uf_spec,
            workload_seed=seed,
            y_target_pct=y_pct,
            extra_decrefs_epoch=0,
            measured_epochs=epochs,
            warmup_epochs=warmup_epochs,
            verify_mode=0,
            initial_rings=init_rings,
            nodes_per_ring=npr,
            plat=plat,
            env=env,
            timeout_sec=timeout_sec,
            expect_counters=True,
        )
        if r0["status"] != "ok" or rM["status"] != "ok":
            raise RuntimeError(
                f"Base calibration failed for y={y_pct} seed={seed}: "
                f"r0={r0.get('failure_reason')}, rM={rM.get('failure_reason')}"
            )
        d0, s_base = compute_measured_window_ds(rM["counters"], r0["counters"])
        return bkey, {
            "d_base": d0,
            "s_base": s_base,
            "base_x": d0 / s_base if s_base > 0 else float("nan"),
            "cnt_zero": r0["counters"],
        }

    base_cache: Dict[Tuple[int, int, int, int, int], Dict[str, object]] = {}
    max_w = max(1, int(workers))
    if max_w > 1 and len(unique_base_keys) > 1:
        with ThreadPoolExecutor(max_workers=max_w) as pool:
            for bk, bval in pool.map(_measure_base, unique_base_keys):
                base_cache[bk] = bval
    else:
        for bk in unique_base_keys:
            _, bval = _measure_base(bk)
            base_cache[bk] = bval

    def _calibrate_one(job: Tuple[str, int]) -> Tuple[str, Dict[str, object]]:
        cell_id, seed = job
        cfg = cells_by_id[cell_id]
        epochs = epochs_override if epochs_override is not None else cfg.measured_epochs
        bkey = (cfg.y_target_pct, seed, epochs, cfg.initial_rings, cfg.nodes_per_ring)
        base = base_cache[bkey]
        d_base = int(base["d_base"])
        s_base = int(base["s_base"])
        cnt_zero = base["cnt_zero"]

        extra_ep, reachable, _ = solve_extra_decrefs_per_epoch(
            float(cfg.x_target), d_base, s_base, epochs
        )
        d_meas = d_base
        s_meas = s_base
        x_meas = d_meas / s_meas if s_meas > 0 else float("nan")
        rel_err = abs(x_meas - cfg.x_target) / cfg.x_target if cfg.x_target > 0 else 1.0

        # Verify and iteratively refine (at most 2 refinement passes) so |x_meas - x_target|/x_target <= 5%
        for _attempt in range(3):
            if not reachable:
                break
            r_chk = run_rq7_process(
                uf_exe,
                uf_spec,
                workload_seed=seed,
                y_target_pct=cfg.y_target_pct,
                extra_decrefs_epoch=extra_ep,
                measured_epochs=epochs,
                warmup_epochs=warmup_epochs,
                verify_mode=0,
                initial_rings=cfg.initial_rings,
                nodes_per_ring=cfg.nodes_per_ring,
                plat=plat,
                env=env,
                timeout_sec=timeout_sec,
                expect_counters=True,
            )
            if r_chk["status"] != "ok":
                raise RuntimeError(
                    f"Calibration verification run failed for {cell_id}/seed={seed}: "
                    f"{r_chk.get('failure_reason')}"
                )
            d_meas, s_meas = compute_measured_window_ds(r_chk["counters"], cnt_zero)
            x_meas = d_meas / s_meas if s_meas > 0 else float("nan")
            rel_err = abs(x_meas - cfg.x_target) / cfg.x_target
            if rel_err <= MAX_CALIBRATION_REL_ERR:
                break
            gain = (d_meas - d_base) / (extra_ep * epochs) if extra_ep > 0 else 1.0
            if gain <= 0.0:
                reachable = False
                break
            needed = max(0.0, cfg.x_target * s_meas - d_base)
            extra_ep = max(0, int(round(needed / (epochs * gain))))

        passed = bool(reachable and rel_err <= MAX_CALIBRATION_REL_ERR)
        key = f"{cell_id}__seed{seed}"
        return key, {
            "cell_id": cell_id,
            "workload_seed": seed,
            "x_target": cfg.x_target,
            "y_target_pct": cfg.y_target_pct,
            "measured_epochs": epochs,
            "d_base": d_base,
            "s_base": s_base,
            "extra_decrefs_epoch": extra_ep,
            "d_meas": d_meas,
            "s_meas": s_meas,
            "x_meas": round(x_meas, 6) if math.isfinite(x_meas) else None,
            "rel_err_pct": round(rel_err * 100.0, 4) if math.isfinite(rel_err) else None,
            "reachable": reachable,
            "calibration_pass": passed,
        }

    jobs = [(cid, seed) for cid in cell_ids for seed in seeds]
    entries: Dict[str, Dict[str, object]] = {}
    if max_w > 1 and len(jobs) > 1:
        with ThreadPoolExecutor(max_workers=max_w) as pool:
            for k, val in pool.map(_calibrate_one, jobs):
                entries[k] = val
    else:
        for job in jobs:
            k, val = _calibrate_one(job)
            entries[k] = val

    payload = {
        "schema_version": SCHEMA_VERSION,
        "kind": "rq7_pre_calibration",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "platform": plat,
        "hostname": socket.gethostname(),
        "git_commit": git_commit_sha(),
        "talqor_version": query_talqor_version(talqor_bin, env),
        "workload_source": str(source_tq.relative_to(REPO_ROOT)),
        "workload_sha256": sha256_file(source_tq),
        "backend": backend,
        "llvm_opt": llvm_opt,
        "thinlto_used": thinlto_used,
        "uf_build_cmd": uf_cmd,
        "warmup_epochs": warmup_epochs,
        "max_rel_err_threshold_pct": MAX_CALIBRATION_REL_ERR * 100.0,
        "total_entries": len(entries),
        "passed_entries": sum(1 for e in entries.values() if e["calibration_pass"]),
        "unreachable_entries": sum(1 for e in entries.values() if not e["reachable"]),
        "entries": entries,
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    return payload


# ---------------------------------------------------------------------------
# Pass 2: Separate Instrumentation & Correctness Verification Pass
# ---------------------------------------------------------------------------

def verify_grid(
    *,
    source_tq: Path,
    configs: Sequence[GridConfig],
    calibration: Mapping[str, object],
    seeds: Sequence[int],
    plat: str,
    talqor_bin: Path,
    build_dir: Path,
    out_jsonl: Path,
    summary_json: Path,
    env: Mapping[str, str],
    backend: str,
    llvm_opt: str,
    use_thinlto: bool,
    warmup_epochs: int,
    timeout_sec: float,
    cell_filter: Optional[Sequence[str]] = None,
    epochs_override: Optional[int] = None,
    workers: int = 1,
) -> Dict[str, object]:
    """Run separate instrumentation pass across all 6 variants + logical-ID y verification."""
    cal_entries: Mapping[str, Mapping[str, object]] = calibration["entries"]  # type: ignore[assignment]
    max_w = max(1, int(workers))

    def _build_one(code: str) -> Tuple[str, Path]:
        exe, _, _ = build_variant_binary(
            source_tq,
            VARIANT_SPECS[code],
            plat=plat,
            build_dir=build_dir,
            talqor_bin=talqor_bin,
            env=env,
            backend=backend,
            llvm_opt=llvm_opt,
            use_thinlto=use_thinlto,
            counters=True,
        )
        return code, exe

    cnt_bins: Dict[str, Path] = {}
    if max_w > 1:
        with ThreadPoolExecutor(max_workers=min(max_w, len(VARIANT_CODES))) as pool:
            for code, exe in pool.map(_build_one, VARIANT_CODES):
                cnt_bins[code] = exe
    else:
        for code in VARIANT_CODES:
            _, exe = _build_one(code)
            cnt_bins[code] = exe

    cells_by_id: Dict[str, GridConfig] = {}
    for cfg in configs:
        if cfg.cell_id not in cells_by_id:
            cells_by_id[cfg.cell_id] = cfg
    cell_ids = sorted(cells_by_id.keys())
    if cell_filter:
        allow = set(cell_filter)
        cell_ids = [c for c in cell_ids if c in allow]

    out_jsonl.parent.mkdir(parents=True, exist_ok=True)
    all_records: List[Dict[str, object]] = []
    failures: List[str] = []

    with tempfile.TemporaryDirectory(prefix="rq7_round_logs_") as rl_dir:
        rl_root = Path(rl_dir)

        def _verify_one(job: Tuple[str, int]) -> Tuple[Dict[str, object], List[str]]:
            cell_id, seed = job
            cfg = cells_by_id[cell_id]
            epochs = epochs_override if epochs_override is not None else cfg.measured_epochs
            expected_live_nodes = cfg.initial_rings * cfg.nodes_per_ring
            expected_explicit_recl = epochs * expected_live_nodes
            local_failures: List[str] = []

            ckey = f"{cell_id}__seed{seed}"
            if ckey not in cal_entries:
                raise KeyError(f"Missing calibration entry for {ckey}")
            cal = cal_entries[ckey]
            extra_ep = int(cal["extra_decrefs_epoch"])
            reachable = bool(cal["reachable"])

            # Pass 2b: logical-ID root-array audit (`verify_mode=1`) on UC
            ver_res = run_rq7_process(
                cnt_bins["UC"],
                VARIANT_SPECS["UC"],
                workload_seed=seed,
                y_target_pct=cfg.y_target_pct,
                extra_decrefs_epoch=min(extra_ep, 256),
                measured_epochs=epochs,
                warmup_epochs=warmup_epochs,
                verify_mode=1,
                initial_rings=cfg.initial_rings,
                nodes_per_ring=cfg.nodes_per_ring,
                plat=plat,
                env=env,
                timeout_sec=timeout_sec,
                expect_counters=True,
            )
            y_epochs = ver_res.get("epoch_verifies", []) if ver_res["status"] == "ok" else []
            y_meas_values = [float(e["y_meas_pct"]) for e in y_epochs]
            y_all_exact = (
                ver_res["status"] == "ok"
                and len(y_meas_values) == epochs
                and all(abs(v - cfg.y_target_pct) < 1e-9 for v in y_meas_values)
            )
            y_meas_pct = y_meas_values[-1] if y_meas_values else None
            if not y_all_exact:
                local_failures.append(f"{ckey}: logical-ID y verification failed ({ver_res.get('failure_reason')})")

            # Pass 2a: full counters + TALQOR_GC_ROUND_LOG (`verify_mode=0`) across all 6 variants
            rounds_by_variant: Dict[str, List[Dict[str, object]]] = {}
            checksums_by_variant: Dict[str, int] = {}
            variant_rows: Dict[str, Dict[str, object]] = {}

            for code in VARIANT_CODES:
                vspec = VARIANT_SPECS[code]
                rl_path = rl_root / f"{ckey}_{code}.jsonl"
                res = run_rq7_process(
                    cnt_bins[code],
                    vspec,
                    workload_seed=seed,
                    y_target_pct=cfg.y_target_pct,
                    extra_decrefs_epoch=extra_ep,
                    measured_epochs=epochs,
                    warmup_epochs=warmup_epochs,
                    verify_mode=0,
                    initial_rings=cfg.initial_rings,
                    nodes_per_ring=cfg.nodes_per_ring,
                    plat=plat,
                    env=env,
                    timeout_sec=timeout_sec,
                    expect_counters=True,
                    round_log_path=rl_path,
                )
                if res["status"] != "ok":
                    local_failures.append(f"{ckey}/{code}: {res.get('failure_reason')}")
                    variant_rows[code] = {"status": res["status"], "failure_reason": res.get("failure_reason")}
                    continue

                cnt = res["counters"]
                summ = res["summary"]
                rounds = res["gc_rounds"]
                rounds_by_variant[code] = rounds
                checksums_by_variant[code] = int(res["checksum"])

                static_residual = int(cnt.get("allocation_count", 0)) - int(cnt.get("arc_deallocations", 0))
                is_acyclic_ctrl = "acyclic_tree" in source_tq.stem
                if is_acyclic_ctrl:
                    zero_leaks = (
                        static_residual == 0
                        and int(summ["exit_reclaimed"]) == 0
                        and int(summ["total_explicit_reclaimed"]) == 0
                    )
                elif vspec.schedule == "common_per_epoch":
                    zero_leaks = (
                        static_residual == 0
                        and int(summ["exit_reclaimed"]) == expected_live_nodes
                        and int(summ["total_explicit_reclaimed"]) == expected_explicit_recl
                    )
                else:
                    # Adaptive schedule (`br-adaptive` / `sscc` anti-inversion) may trigger auto GC
                    # mid-run OR mid-exit-root-drop loop, or defer dead rings until final gc_collect().
                    # Exact zero-leak invariant: `static_residual == 0` AND total reclaimed cyclic
                    # nodes across all rounds (`gc_cycles_reclaimed`) covers all measured + live rings.
                    tot_recl = int(cnt.get("gc_cycles_reclaimed", 0))
                    zero_leaks = (
                        static_residual == 0
                        and tot_recl >= (expected_live_nodes + expected_explicit_recl)
                    )
                if not zero_leaks:
                    local_failures.append(
                        f"{ckey}/{code}: leak/reclaim check failed "
                        f"(static_res={static_residual}, explicit_recl={summ['total_explicit_reclaimed']}, "
                        f"exit_recl={summ['exit_reclaimed']})"
                    )

                per_epoch_rounds = [
                    {
                        "gc_seq": int(r.get("gc_seq", 0)),
                        "kind": r.get("kind"),
                        "trigger": r.get("trigger"),
                        "alloc_idx": int(r.get("alloc_idx", 0)),
                        "nodes_visited": int(r.get("nodes_visited", 0)),
                        "edges_visited": int(r.get("edges_visited", 0)),
                        "repeated_node_visits": int(r.get("repeated_node_visits", 0)),
                        "reclaimed_nodes": int(r.get("reclaimed_nodes", 0)),
                        "reclaimed_bytes": int(r.get("reclaimed_bytes", 0)),
                        "pause_ns": int(r.get("pause_ns", 0)),
                    }
                    for r in rounds
                ]

                variant_rows[code] = {
                    "status": "ok",
                    "checksum": int(res["checksum"]),
                    "static_residual": static_residual,
                    "zero_leaks": zero_leaks,
                    "distinct_pool_touched": int(summ["distinct_pool_touched"]),
                    "total_explicit_reclaimed": int(summ["total_explicit_reclaimed"]),
                    "exit_reclaimed": int(summ["exit_reclaimed"]),
                    "decref_nonzero_cycle_capable": int(cnt.get("decref_nonzero_cycle_capable", 0)),
                    "purple_enqueued": int(cnt.get("purple_enqueued", 0)),
                    "purple_already_buffered": int(cnt.get("purple_already_buffered", 0)),
                    "sscc_dyn_barriers_executed": int(cnt.get("sscc_dyn_barriers_executed", 0)),
                    "sscc_witnesses_inserted": int(cnt.get("sscc_witnesses_inserted", 0)),
                    "sscc_witness_maint_ops": int(cnt.get("sscc_witness_maint_ops", 0)),
                    "total_nodes_visited": int(cnt.get("total_nodes_visited", 0)),
                    "total_edges_visited": int(cnt.get("total_edges_visited", 0)),
                    "repeated_node_visits": int(cnt.get("repeated_node_visits", 0)),
                    "gc_collects": int(cnt.get("gc_collects", 0)),
                    "sscc_minor_collects": int(cnt.get("sscc_minor_collects", 0)),
                    "sscc_major_collects": int(cnt.get("sscc_major_collects", 0)),
                    "gc_reclaimed_bytes": int(cnt.get("gc_reclaimed_bytes", 0)),
                    "gc_midrun_reclaimed_bytes": int(cnt.get("gc_midrun_reclaimed_bytes", 0)),
                    "gc_exit_cleanup_reclaimed_bytes": int(cnt.get("gc_exit_cleanup_reclaimed_bytes", 0)),
                    "gc_pause_p50_ns": int(cnt.get("gc_pause_p50_ns", 0)),
                    "gc_pause_p95_ns": int(cnt.get("gc_pause_p95_ns", 0)),
                    "gc_pause_p99_ns": int(cnt.get("gc_pause_p99_ns", 0)),
                    "gc_max_pause_ns": int(cnt.get("gc_max_pause_ns", 0)),
                    "rounds": per_epoch_rounds,
                }

            is_acyclic_ctrl = "acyclic_tree" in source_tq.stem
            alloc_parity = check_alloc_idx_parity(rounds_by_variant)
            if is_acyclic_ctrl:
                uc_wits = int(variant_rows.get("UC", {}).get("sscc_witnesses_inserted", -1))
                if uc_wits != 0:
                    local_failures.append(f"{ckey}: acyclic_tree control expected 0 UC witnesses, got {uc_wits}")
            elif not alloc_parity.get("aligned", False):
                local_failures.append(f"{ckey}: U-schedule alloc_idx parity failed")
            unique_chks = set(checksums_by_variant.values())
            checksum_parity = len(unique_chks) == 1 and len(checksums_by_variant) == 6
            if not checksum_parity:
                local_failures.append(f"{ckey}: checksum parity mismatch {checksums_by_variant}")

            rec = {
                "schema_version": SCHEMA_VERSION,
                "cell_id": cell_id,
                "workload_seed": seed,
                "x_target": cfg.x_target,
                "y_target_pct": cfg.y_target_pct,
                "extra_decrefs_epoch": extra_ep,
                "x_meas": cal["x_meas"],
                "reachable": reachable,
                "y_meas_pct": y_meas_pct,
                "y_logical_id_exact": y_all_exact,
                "alloc_idx_parity_U": alloc_parity,
                "checksum_parity": checksum_parity,
                "variants": variant_rows,
            }
            return rec, local_failures

        jobs = [(cid, seed) for cid in cell_ids for seed in seeds]
        with out_jsonl.open("w", encoding="utf-8", newline="\n") as jfh:
            if max_w > 1 and len(jobs) > 1:
                with ThreadPoolExecutor(max_workers=max_w) as pool:
                    for rec, lf in pool.map(_verify_one, jobs):
                        all_records.append(rec)
                        failures.extend(lf)
                        jfh.write(json.dumps(rec) + "\n")
                        jfh.flush()
            else:
                for job in jobs:
                    rec, lf = _verify_one(job)
                    all_records.append(rec)
                    failures.extend(lf)
                    jfh.write(json.dumps(rec) + "\n")
                    jfh.flush()

    summary = {
        "schema_version": SCHEMA_VERSION,
        "kind": "rq7_verification_summary",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "platform": plat,
        "git_commit": git_commit_sha(),
        "records_verified": len(all_records),
        "all_passed": len(failures) == 0,
        "failure_count": len(failures),
        "failures": failures,
    }
    summary_json.parent.mkdir(parents=True, exist_ok=True)
    summary_json.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return summary


# ---------------------------------------------------------------------------
# Pass 3: Exact `run-order.csv` Uninstrumented Formal Timing Runner
# ---------------------------------------------------------------------------

def load_completed_orders(jsonl_path: Path) -> Dict[int, Dict[str, object]]:
    completed: Dict[int, Dict[str, object]] = {}
    if not jsonl_path.is_file():
        return completed
    for raw in jsonl_path.read_text(encoding="utf-8", errors="replace").splitlines():
        s = raw.strip()
        if not s:
            continue
        obj = json.loads(s)
        idx = int(obj["order_index"])
        completed[idx] = obj
    return completed


def run_formal_grid(
    *,
    source_tq: Path,
    grid_by_id: Mapping[str, GridConfig],
    order_rows: Sequence[RunOrderRow],
    calibration: Mapping[str, object],
    verification_map: Mapping[str, Mapping[str, object]],
    plat: str,
    talqor_bin: Path,
    build_dir: Path,
    out_jsonl: Path,
    env: Mapping[str, str],
    backend: str,
    llvm_opt: str,
    use_thinlto: bool,
    warmup_epochs: int,
    timeout_sec: float,
    cpu_id: Optional[int],
    pilot: bool = False,
    start_order: Optional[int] = None,
    end_order: Optional[int] = None,
    max_runs: Optional[int] = None,
    epochs_override: Optional[int] = None,
) -> Dict[str, object]:
    """Execute uninstrumented timing runs in exact `run-order.csv` order with resumable JSONL."""
    cal_entries: Mapping[str, Mapping[str, object]] = calibration["entries"]  # type: ignore[assignment]

    # Build 6 uninstrumented timed binaries (strictly guarded by assert_uninstrumented_cmd)
    timed_bins: Dict[str, Path] = {}
    build_cmds: Dict[str, List[str]] = {}
    thinlto_flags: Dict[str, bool] = {}
    for code in VARIANT_CODES:
        exe, cmd, tlto = build_variant_binary(
            source_tq,
            VARIANT_SPECS[code],
            plat=plat,
            build_dir=build_dir,
            talqor_bin=talqor_bin,
            env=env,
            backend=backend,
            llvm_opt=llvm_opt,
            use_thinlto=use_thinlto,
            counters=False,
        )
        timed_bins[code] = exe
        build_cmds[code] = cmd
        thinlto_flags[code] = tlto

    linux_wrapper = build_linux_rss_wrapper(build_dir, env) if plat == "linux" else None
    win_mask = (1 << cpu_id) if (plat == "windows" and cpu_id is not None) else None
    commit_sha = git_commit_sha()
    tq_ver = query_talqor_version(talqor_bin, env)
    src_sha = sha256_file(source_tq)
    host = socket.gethostname()

    selected = list(order_rows)
    if pilot:
        # Pilot mode: 1 seed (1201) x 1 repeat (1) across all 49 cells x 6 variants = 294 runs
        selected = [r for r in selected if r.workload_seed == EXPECTED_SEEDS[0] and r.repeat_index == 1]
    if start_order is not None:
        selected = [r for r in selected if r.order_index >= start_order]
    if end_order is not None:
        selected = [r for r in selected if r.order_index <= end_order]
    if max_runs is not None:
        selected = selected[:max_runs]

    completed = load_completed_orders(out_jsonl)
    out_jsonl.parent.mkdir(parents=True, exist_ok=True)
    executed_now = 0
    skipped_resume = 0
    status_counts: Counter = Counter()

    with out_jsonl.open("a", encoding="utf-8", newline="\n") as jfh:
        for row in selected:
            if row.order_index in completed:
                skipped_resume += 1
                status_counts[str(completed[row.order_index].get("status", "unknown"))] += 1
                continue

            cfg = grid_by_id[row.config_id]
            vspec = VARIANT_SPECS[row.variant_code]
            epochs = epochs_override if epochs_override is not None else cfg.measured_epochs
            ckey = f"{row.cell_id}__seed{row.workload_seed}"
            if ckey not in cal_entries:
                raise KeyError(
                    f"Missing pre-calibration entry for {ckey}; run `calibrate` before `run`."
                )
            cal = cal_entries[ckey]
            ver = verification_map.get(ckey, {})
            ver_v = (ver.get("variants") or {}).get(row.variant_code, {}) if isinstance(ver, Mapping) else {}

            base_record: Dict[str, object] = {
                "schema_version": SCHEMA_VERSION,
                "timestamp_utc": datetime.now(timezone.utc).isoformat(),
                "platform": plat,
                "hostname": host,
                "pinned_cpu": cpu_id,
                "git_commit": commit_sha,
                "talqor_version": tq_ver,
                "workload_source": str(source_tq.relative_to(REPO_ROOT)),
                "workload_sha256": src_sha,
                "backend": backend,
                "llvm_opt": llvm_opt,
                "thinlto_used": thinlto_flags[row.variant_code],
                "build_flags": list(vspec.build_flags),
                "order_index": row.order_index,
                "block_id": row.block_id,
                "position": row.position,
                "cell_id": row.cell_id,
                "config_id": row.config_id,
                "variant_code": row.variant_code,
                "collector": cfg.collector,
                "store_barrier": cfg.store_barrier,
                "schedule": cfg.schedule,
                "workload_seed": row.workload_seed,
                "repeat_index": row.repeat_index,
                "x_target": cfg.x_target,
                "y_target_pct": cfg.y_target_pct,
                "measured_epochs": epochs,
                "extra_decrefs_epoch": int(cal["extra_decrefs_epoch"]),
                "x_meas": cal["x_meas"],
                "y_meas": ver.get("y_meas_pct") if isinstance(ver, Mapping) else None,
                "instrumented": False,
                # Separate diagnostic pause quantiles (from Pass 2, clearly tagged as diagnostic)
                "diag_gc_pause_p50_ns": ver_v.get("gc_pause_p50_ns"),
                "diag_gc_pause_p95_ns": ver_v.get("gc_pause_p95_ns"),
                "diag_gc_pause_p99_ns": ver_v.get("gc_pause_p99_ns"),
                "diag_gc_max_pause_ns": ver_v.get("gc_max_pause_ns"),
            }

            if not bool(cal.get("reachable", False)):
                rec = {
                    **base_record,
                    "status": "unreachable",
                    "failure_reason": f"x_target={cfg.x_target} below base_x={cal.get('x_meas')}",
                    "checksum": None,
                    "mid_run_ns": None,
                    "exit_cleanup_ns": None,
                    "total_ns": None,
                    "mid_run_ms": None,
                    "exit_cleanup_ms": None,
                    "total_ms": None,
                    "os_wall_ms": None,
                    "peak_rss_kb": None,
                    "rss_source": None,
                    "affinity_verified": None,
                }
            else:
                res = run_rq7_process(
                    timed_bins[row.variant_code],
                    vspec,
                    workload_seed=row.workload_seed,
                    y_target_pct=cfg.y_target_pct,
                    extra_decrefs_epoch=int(cal["extra_decrefs_epoch"]),
                    measured_epochs=epochs,
                    warmup_epochs=warmup_epochs,
                    verify_mode=0,
                    initial_rings=cfg.initial_rings,
                    nodes_per_ring=cfg.nodes_per_ring,
                    plat=plat,
                    env=env,
                    timeout_sec=timeout_sec,
                    expect_counters=False,
                    win_cpu_mask=win_mask,
                    linux_cpu_id=cpu_id,
                    linux_rss_wrapper=linux_wrapper,
                )
                rec = {
                    **base_record,
                    "status": res["status"],
                    "failure_reason": res.get("failure_reason"),
                    "checksum": res.get("checksum"),
                    "mid_run_ns": res.get("mid_run_ns"),
                    "exit_cleanup_ns": res.get("exit_cleanup_ns"),
                    "total_ns": res.get("total_ns"),
                    "mid_run_ms": res.get("mid_run_ms"),
                    "exit_cleanup_ms": res.get("exit_cleanup_ms"),
                    "total_ms": res.get("total_ms"),
                    "os_wall_ms": res.get("os_wall_ms"),
                    "peak_rss_kb": res.get("peak_rss_kb"),
                    "rss_source": res.get("rss_source"),
                    "affinity_verified": res.get("affinity_verified"),
                }

            jfh.write(json.dumps(rec) + "\n")
            jfh.flush()
            os.fsync(jfh.fileno())
            executed_now += 1
            status_counts[str(rec["status"])] += 1

    return {
        "schema_version": SCHEMA_VERSION,
        "output_jsonl": str(out_jsonl),
        "selected_runs": len(selected),
        "executed_now": executed_now,
        "skipped_resume": skipped_resume,
        "status_counts": dict(status_counts),
    }


# ---------------------------------------------------------------------------
# Pure-Python Self-Test (zero benchmarks launched, zero CPU load)
# ---------------------------------------------------------------------------

def run_self_test() -> int:
    configs, grid_by_id = load_experiment_grid(DEFAULT_GRID_CSV)
    order_rows = load_run_order(DEFAULT_ORDER_CSV, grid_by_id)
    plan_meta = validate_kit_plan(configs, order_rows)
    assert plan_meta["configs"] == 294
    assert plan_meta["cells"] == 49
    assert plan_meta["order_rows"] == 8820
    assert plan_meta["blocks"] == 1470

    # 1. Verify instrumentation separation guard catches forbidden flags
    for code, vspec in VARIANT_SPECS.items():
        cmd = ["talqor", "build", "rq7_grid_workload.tq", *vspec.build_flags, "-o", f"out_{code}"]
        spci.assert_uninstrumented_cmd(cmd, label=f"self_test_{code}")
        bad_cmd = [*cmd, "--runtime-counters-json"]
        caught = False
        try:
            spci.assert_uninstrumented_cmd(bad_cmd, label=f"self_test_bad_{code}")
        except ValueError:
            caught = True
        assert caught, f"Guard failed to reject --runtime-counters-json on {code}"

    # 2. Verify calibration solver (exact reachability + unreachable preservation)
    extra, reach, pred_x = solve_extra_decrefs_per_epoch(16.0, 336_000, 324_000, 32)
    assert reach is True
    assert extra == 151_500
    assert abs(pred_x - 16.0) / 16.0 < 1e-6

    extra_u, reach_u, pred_u = solve_extra_decrefs_per_epoch(2.0, 900_000, 300_000, 32)
    assert reach_u is False
    assert extra_u == 0
    assert abs(pred_u - 3.0) < 1e-9

    # 3. Verify delta (D_nz, S) subtraction excludes warmup/exit cleanly
    cnt0 = {"decref_nonzero_cycle_capable": 5000, "sscc_dyn_barriers_executed": 12000, "sscc_witness_acyclic_skipped": 500}
    cntM = {"decref_nonzero_cycle_capable": 329000, "sscc_dyn_barriers_executed": 324000, "sscc_witness_acyclic_skipped": 500}
    dm, sm = compute_measured_window_ds(cntM, cnt0)
    assert dm == 324_000 and sm == 312_000

    # 4. Verify stdout parser + non-additive rejection
    sample_stdout = (
        "EPOCH_VERIFY 1 10000 7500 375 75.0\n"
        "RQ7_TIMING 12000000 3000000 15000000\n"
        "RQ7_SUMMARY 1201 75 151500 32 1 2048 2048 320000 10000\n"
        "CHECKSUM 123456789\n"
        "RESULT 1201 75 32 verified=true\n"
    )
    parsed = parse_rq7_stdout(sample_stdout)
    assert parsed["mid_run_ns"] == 12_000_000
    assert parsed["exit_cleanup_ns"] == 3_000_000
    assert parsed["total_ns"] == 15_000_000
    assert parsed["checksum"] == 123456789
    assert len(parsed["epoch_verifies"]) == 1

    # 5. Verify alloc_idx parity checker
    r_ok = [{"alloc_idx": 22050, "reclaimed_nodes": 10000}, {"alloc_idx": 32050, "reclaimed_nodes": 10000}]
    r_bad = [{"alloc_idx": 22050, "reclaimed_nodes": 10000}, {"alloc_idx": 32051, "reclaimed_nodes": 10000}]
    assert check_alloc_idx_parity({"UB": r_ok, "UF": r_ok, "UC": r_ok})["aligned"] is True
    assert check_alloc_idx_parity({"UB": r_ok, "UF": r_bad, "UC": r_ok})["aligned"] is False

    # 6. Verify resumable JSONL loader
    with tempfile.TemporaryDirectory(prefix="rq7_selftest_") as td:
        p = Path(td) / "ckpt.jsonl"
        p.write_text(
            json.dumps({"order_index": 1, "status": "ok"}) + "\n"
            + json.dumps({"order_index": 2, "status": "timeout"}) + "\n",
            encoding="utf-8",
        )
        done = load_completed_orders(p)
        assert set(done.keys()) == {1, 2}
        assert done[2]["status"] == "timeout"

    # 7. Verify all 3 Talqor workload files exist
    for tq in (DEFAULT_WORKLOAD_TQ, DEFAULT_TREE_CONTROL_TQ, DEFAULT_INRING_CONTROL_TQ):
        assert tq.is_file(), f"Missing workload file: {tq}"

    print("RQ7_RUNNER_SELF_TEST PASS", json.dumps(plan_meta))
    return 0


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------

def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="Phase 7D RQ7 Pre-Calibrator, Verifier & Runner")
    ap.add_argument("--self-test", action="store_true", help="Run pure-Python self-tests and exit")
    ap.add_argument(
        "mode",
        nargs="?",
        choices=("calibrate", "verify", "run", "controls", "self-test"),
        default=None,
        help="Execution phase",
    )
    ap.add_argument("--platform", choices=("auto", "windows", "linux"), default="auto")
    ap.add_argument("--talqor-bin", type=Path, default=None)
    ap.add_argument("--grid-csv", type=Path, default=DEFAULT_GRID_CSV)
    ap.add_argument("--order-csv", type=Path, default=DEFAULT_ORDER_CSV)
    ap.add_argument("--workload-tq", type=Path, default=DEFAULT_WORKLOAD_TQ)
    ap.add_argument(
        "--control-kind",
        choices=("acyclic_tree", "inring_decref", "both"),
        default="both",
        help="Which supplementary control(s) to run under `controls` mode",
    )
    ap.add_argument("--results-dir", type=Path, default=DEFAULT_RESULTS_DIR)
    ap.add_argument("--build-dir", type=Path, default=DEFAULT_BUILD_DIR)
    ap.add_argument("--calibration-json", type=Path, default=None)
    ap.add_argument("--verification-jsonl", type=Path, default=None)
    ap.add_argument("--backend", choices=("llvm", "cranelift"), default="llvm")
    ap.add_argument("--llvm-opt", choices=("O2", "O3"), default="O2")
    ap.add_argument("--no-thinlto", action="store_true")
    ap.add_argument("--warmup-epochs", type=int, default=1)
    ap.add_argument("--epochs-override", type=int, default=None, help="Tiny smoke-test override only")
    ap.add_argument("--timeout-sec", type=float, default=120.0)
    ap.add_argument("--cpu", type=int, default=None)
    ap.add_argument("--pilot", action="store_true", help="49-cell 1-seed x 1-repeat (294 runs) pilot")
    ap.add_argument("--cells", nargs="*", default=None, help="Filter cell IDs (e.g. X016Y075)")
    ap.add_argument("--seeds", nargs="*", type=int, default=None, help="Filter seeds (default 1201..1206)")
    ap.add_argument("--start-order", type=int, default=None)
    ap.add_argument("--end-order", type=int, default=None)
    ap.add_argument("--max-runs", type=int, default=None)
    ap.add_argument(
        "--workers",
        type=int,
        default=1,
        help="Parallel worker threads for deterministic counter-only calibrate/verify passes (never used for timed run)",
    )
    ap.add_argument("--vcvars", type=Path, default=DEFAULT_WINDOWS_VCVARS)
    ap.add_argument("--llvm-bin", type=Path, default=DEFAULT_WINDOWS_LLVM_BIN)
    return ap


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = build_arg_parser()
    args = ap.parse_args(argv)
    if args.self_test or args.mode == "self-test":
        return run_self_test()
    if args.mode is None:
        ap.print_help()
        return 2

    plat = resolve_platform(args.platform)
    args.workload_tq = args.workload_tq.resolve()
    talqor_bin = args.talqor_bin or default_talqor_bin(plat)
    if not talqor_bin.is_file():
        raise FileNotFoundError(f"Talqor compiler binary not found: {talqor_bin}")

    env = load_platform_env(plat, args.vcvars, args.llvm_bin)
    cpu_id = args.cpu if args.cpu is not None else (DEFAULT_WINDOWS_CPU if plat == "windows" else DEFAULT_LINUX_CPU)
    configs, grid_by_id = load_experiment_grid(args.grid_csv)
    order_rows = load_run_order(args.order_csv, grid_by_id)
    validate_kit_plan(configs, order_rows)

    seeds = list(args.seeds) if args.seeds else ([EXPECTED_SEEDS[0]] if args.pilot else list(EXPECTED_SEEDS))
    cal_path = args.calibration_json or (args.results_dir / f"calibration_{plat}.json")
    ver_jsonl = args.verification_jsonl or (args.results_dir / f"verification_{plat}.jsonl")
    ver_sum = args.results_dir / f"verification_summary_{plat}.json"
    runs_jsonl = args.results_dir / (f"runs_{plat}_pilot.jsonl" if args.pilot else f"runs_{plat}.jsonl")

    if args.mode == "calibrate":
        res = calibrate_grid(
            source_tq=args.workload_tq,
            configs=configs,
            seeds=seeds,
            plat=plat,
            talqor_bin=talqor_bin,
            build_dir=args.build_dir,
            out_path=cal_path,
            env=env,
            backend=args.backend,
            llvm_opt=args.llvm_opt,
            use_thinlto=not args.no_thinlto,
            warmup_epochs=args.warmup_epochs,
            timeout_sec=args.timeout_sec,
            cell_filter=args.cells,
            epochs_override=args.epochs_override,
            workers=args.workers,
        )
        print(json.dumps({k: v for k, v in res.items() if k != "entries"}, indent=2))
        return 0

    if args.mode == "verify":
        cal = json.loads(cal_path.read_text(encoding="utf-8"))
        res = verify_grid(
            source_tq=args.workload_tq,
            configs=configs,
            calibration=cal,
            seeds=seeds,
            plat=plat,
            talqor_bin=talqor_bin,
            build_dir=args.build_dir,
            out_jsonl=ver_jsonl,
            summary_json=ver_sum,
            env=env,
            backend=args.backend,
            llvm_opt=args.llvm_opt,
            use_thinlto=not args.no_thinlto,
            warmup_epochs=args.warmup_epochs,
            timeout_sec=args.timeout_sec,
            cell_filter=args.cells,
            epochs_override=args.epochs_override,
            workers=args.workers,
        )
        print(json.dumps(res, indent=2))
        return 0 if res["all_passed"] else 1

    if args.mode == "run":
        cal = json.loads(cal_path.read_text(encoding="utf-8"))
        ver_map: Dict[str, Dict[str, object]] = {}
        if ver_jsonl.is_file():
            for raw in ver_jsonl.read_text(encoding="utf-8", errors="replace").splitlines():
                if raw.strip():
                    rec = json.loads(raw)
                    ver_map[f"{rec['cell_id']}__seed{rec['workload_seed']}"] = rec
        if args.cells:
            allow = set(args.cells)
            order_rows = [r for r in order_rows if r.cell_id in allow]
        if args.seeds:
            allow_s = set(args.seeds)
            order_rows = [r for r in order_rows if r.workload_seed in allow_s]
        res = run_formal_grid(
            source_tq=args.workload_tq,
            grid_by_id=grid_by_id,
            order_rows=order_rows,
            calibration=cal,
            verification_map=ver_map,
            plat=plat,
            talqor_bin=talqor_bin,
            build_dir=args.build_dir,
            out_jsonl=runs_jsonl,
            env=env,
            backend=args.backend,
            llvm_opt=args.llvm_opt,
            use_thinlto=not args.no_thinlto,
            warmup_epochs=args.warmup_epochs,
            timeout_sec=args.timeout_sec,
            cpu_id=cpu_id,
            pilot=args.pilot,
            start_order=args.start_order,
            end_order=args.end_order,
            max_runs=args.max_runs,
            epochs_override=args.epochs_override,
        )
        print(json.dumps(res, indent=2))
        return 0

    if args.mode == "controls":
        ctrl_specs = []
        if args.control_kind in ("acyclic_tree", "both"):
            ctrl_specs.append(("acyclic_tree", DEFAULT_TREE_CONTROL_TQ))
        if args.control_kind in ("inring_decref", "both"):
            ctrl_specs.append(("inring_decref", DEFAULT_INRING_CONTROL_TQ))

        # Default control cells cover the 4 corners + midpoint unless overridden by --cells
        ctrl_cells = args.cells or ["X002Y000", "X002Y100", "X016Y050", "X128Y000", "X128Y100"]
        ctrl_order = [
            r for r in order_rows if r.cell_id in set(ctrl_cells) and r.workload_seed in set(seeds)
        ]
        if args.pilot:
            ctrl_order = [r for r in ctrl_order if r.repeat_index == 1]

        out_summary = {}
        for cname, ctq in ctrl_specs:
            c_cal_path = args.results_dir / f"calibration_control_{cname}_{plat}.json"
            c_ver_jsonl = args.results_dir / f"verification_control_{cname}_{plat}.jsonl"
            c_ver_sum = args.results_dir / f"verification_control_{cname}_summary_{plat}.json"
            c_runs_jsonl = args.results_dir / f"runs_control_{cname}_{plat}.jsonl"

            c_cal = calibrate_grid(
                source_tq=ctq,
                configs=configs,
                seeds=seeds,
                plat=plat,
                talqor_bin=talqor_bin,
                build_dir=args.build_dir,
                out_path=c_cal_path,
                env=env,
                backend=args.backend,
                llvm_opt=args.llvm_opt,
                use_thinlto=not args.no_thinlto,
                warmup_epochs=args.warmup_epochs,
                timeout_sec=args.timeout_sec,
                cell_filter=ctrl_cells,
                epochs_override=args.epochs_override,
            )
            c_ver = verify_grid(
                source_tq=ctq,
                configs=configs,
                calibration=c_cal,
                seeds=seeds,
                plat=plat,
                talqor_bin=talqor_bin,
                build_dir=args.build_dir,
                out_jsonl=c_ver_jsonl,
                summary_json=c_ver_sum,
                env=env,
                backend=args.backend,
                llvm_opt=args.llvm_opt,
                use_thinlto=not args.no_thinlto,
                warmup_epochs=args.warmup_epochs,
                timeout_sec=args.timeout_sec,
                cell_filter=ctrl_cells,
                epochs_override=args.epochs_override,
            )
            ver_map = {}
            for raw in c_ver_jsonl.read_text(encoding="utf-8", errors="replace").splitlines():
                if raw.strip():
                    rec = json.loads(raw)
                    ver_map[f"{rec['cell_id']}__seed{rec['workload_seed']}"] = rec
            c_run = run_formal_grid(
                source_tq=ctq,
                grid_by_id=grid_by_id,
                order_rows=ctrl_order,
                calibration=c_cal,
                verification_map=ver_map,
                plat=plat,
                talqor_bin=talqor_bin,
                build_dir=args.build_dir,
                out_jsonl=c_runs_jsonl,
                env=env,
                backend=args.backend,
                llvm_opt=args.llvm_opt,
                use_thinlto=not args.no_thinlto,
                warmup_epochs=args.warmup_epochs,
                timeout_sec=args.timeout_sec,
                cpu_id=cpu_id,
                pilot=False,
                max_runs=args.max_runs,
                epochs_override=args.epochs_override,
            )
            out_summary[cname] = {"calibration": c_cal["passed_entries"], "verify_ok": c_ver["all_passed"], "run": c_run}
        print(json.dumps(out_summary, indent=2))
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
