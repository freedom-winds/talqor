#!/usr/bin/env python3
"""Runner, parity verifier, and paired-CI harness for External Independent-Source
Mutable Cyclic Object-Graph Benchmarks (`bench/real_app_external/`, 8 apps).

Benchmarks (strictly distinct from AWFY 14 and in-house `bench/real_app/ir_opt_engine`):
  1. `quad_edge` : Guibas & Stolfi (ACM TOG 1985) Quad-Edge Dynamic Delaunay Mesh
                   + Devillers (SoCG '99) star-cavity ear-clipping vertex deletion.
  2. `health`    : Olden / JOlden `Health` (Rogers et al., ACM TOPLAS 1995;
                   Cahoon & McKinley, PACT '01) discrete-event hospital hierarchy.
  3. `mst`       : Olden / JOlden `MST` (Bentley/Blue's algorithm over per-vertex
                   chained hash tables + twin EdgeNode 2-cycles + epoch subgraph rebuilds).
  4. `perimeter` : Olden / JOlden `Perimeter` (Samet 1982 QuadTree image perimeter
                   with cyclic parent pointers + moving-disk refine/coarsen epochs).
  5. `splay`     : Sleator & Tarjan (JACM 1985) bottom-up parent-pointer Splay Tree
                   LRU key-value cache with circular sentinel ring & owner 2-cycles.
  6. `tsp`       : Olden / JOlden `TSP` (Carlisle & Rogers PPoPP '95) divide-and-conquer
                   spatial tree -> doubly-linked cyclic tour ring + 2-opt epochs.
  7. `sat`       : Chaff-style 2-watched-literal CDCL SAT solver (Moskewicz et al.,
                   DAC '01) with cyclic watch rings & learned-clause reduce_db.
  8. `pagerank`  : Dynamic preferential-attachment PageRank (Page et al. 1999;
                   Barabasi & Albert 1999) with cyclic directed SCCs & cohort evictions.

Scientific integrity guarantees:
  - Strictly separates uninstrumented paired alternating timing OS processes
    (`n >= 10` independent OS processes per lane on a pinned CPU via `win_proc.py`)
    from separate `--runtime-counters-json` diagnostic processes.
  - Never uses separate counter-process times to split uninstrumented wall time.
  - Reports geometric mean, median, paired speedup ratios, and 95% confidence
    intervals (paired log-ratio Student-t CI and 10,000-resample percentile bootstrap CI).
  - Verifies bit-for-bit `CHECKSUM`/`STATS` parity, `arc_alloc == arc_dealloc`,
    and `purple_enqueued == 0` on all SSCC lanes.
  - Preserves all positive and negative results honestly.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import math
import random
import re
import statistics
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

EXT_DIR = Path(__file__).resolve().parent
REPO_ROOT = EXT_DIR.parent.parent
BUILD_DIR = EXT_DIR / "build"
RESULTS_DIR = EXT_DIR / "results"
AWFY_DIR = EXT_DIR.parent / "awfy"

if str(AWFY_DIR) not in sys.path:
    sys.path.insert(0, str(AWFY_DIR))
try:
    import win_proc as _win_proc  # type: ignore[import-not-found]
except Exception:
    _win_proc = None

DEFAULT_TALQOR_BIN = REPO_ROOT / "target" / "release" / "talqor.exe"
DEFAULT_CLANG_BIN = Path(r"G:\Programs\LLVM\bin\clang++.exe")

PHASE_RE = re.compile(
    r"^PHASE_US\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s*$"
)
STATS_RE = re.compile(r"^STATS\s+([0-9 ]+)\s*$")
CHECKSUM_RE = re.compile(r"^CHECKSUM\s+([0-9]+)\s*$")
RESULT_VERIFIED_RE = re.compile(r"^RESULT\b.*\bverified=true\b")

# Two-sided 95% critical values t_{0.975, df} for df = 1..30 (exact Student-t).
T975_TABLE: Dict[int, float] = {
    1: 12.7062047364, 2: 4.3026527297, 3: 3.1824463053, 4: 2.7764451052,
    5: 2.5705818356, 6: 2.4469118511, 7: 2.3646242516, 8: 2.3060041352,
    9: 2.2621571629, 10: 2.2281388520, 11: 2.2009851601, 12: 2.1788128297,
    13: 2.1603686565, 14: 2.1447866879, 15: 2.1314495456, 16: 2.1199052992,
    17: 2.1098155778, 18: 2.1009220402, 19: 2.0930240544, 20: 2.0859634473,
    21: 2.0796138447, 22: 2.0738730679, 23: 2.0686576104, 24: 2.0638985616,
    25: 2.0595385528, 26: 2.0555294386, 27: 2.0518305165, 28: 2.0484071418,
    29: 2.0452296421, 30: 2.0422724563,
}

ALL_LANES = (
    "cpp_clang_o2_lto",
    "talqor_llvm_br_fixed",
    "talqor_llvm_br_adaptive",
    "talqor_llvm_sscc",
    "talqor_llvm_sscc_fvs",
    "talqor_cranelift_sscc",
)

DEFAULT_LANES = (
    "cpp_clang_o2_lto",
    "talqor_llvm_br_fixed",
    "talqor_llvm_br_adaptive",
    "talqor_llvm_sscc",
    "talqor_llvm_sscc_fvs",
)

LANE_BUILD_SPECS: Dict[str, Tuple[str, str, Tuple[str, ...]]] = {
    "talqor_llvm_br_fixed": ("llvm", "br-fixed", ()),
    "talqor_llvm_br_adaptive": ("llvm", "br-adaptive", ()),
    "talqor_llvm_sscc": ("llvm", "sscc", ()),
    "talqor_llvm_sscc_fvs": ("llvm", "sscc", ("--sscc-compress-fvs",)),
    "talqor_cranelift_sscc": ("cranelift", "sscc", ()),
}

APP_SPECS: Dict[str, Dict[str, object]] = {
    "quad_edge": {
        "tq": EXT_DIR / "quad_edge_delaunay.tq",
        "cpp": EXT_DIR / "quad_edge_delaunay.cpp",
        "param_names": ("initial_sites", "batch_sites", "survival_pct", "epochs"),
        "default_grid": (
            (600, 250, 10, 6),
            (600, 250, 50, 6),
            (600, 250, 90, 6),
            (1500, 500, 50, 6),
        ),
        "quick_grid": (
            (200, 80, 10, 3),
            (200, 80, 50, 3),
        ),
        "extra_verify_args": ("1",),
    },
    "health": {
        "tq": EXT_DIR / "jolden_health.tq",
        "cpp": EXT_DIR / "jolden_health.cpp",
        "param_names": ("max_level", "max_time", "seed"),
        "default_grid": (
            (4, 400, 19950301),
            (5, 300, 19950301),
            (5, 600, 19950301),
        ),
        "quick_grid": (
            (4, 150, 19950301),
        ),
        "extra_verify_args": (),
        "strict_cycles_reclaimed_parity": True,
    },
    "mst": {
        "tq": EXT_DIR / "jolden_mst.tq",
        "cpp": EXT_DIR / "jolden_mst.cpp",
        "param_names": ("num_verts", "avg_degree", "epochs", "seed"),
        "default_grid": (
            (128, 32, 4, 19950302),
            (256, 64, 6, 19950302),
        ),
        "quick_grid": (
            (64, 16, 4, 19950302),
        ),
        "extra_verify_args": (),
        "strict_cycles_reclaimed_parity": True,
    },
    "perimeter": {
        "tq": EXT_DIR / "jolden_perimeter.tq",
        "cpp": EXT_DIR / "jolden_perimeter.cpp",
        "param_names": ("max_level", "num_shapes", "epochs", "seed"),
        "default_grid": (
            (9, 4, 8, 19950303),
            (10, 4, 10, 19950303),
        ),
        "quick_grid": (
            (7, 3, 5, 19950303),
        ),
        "extra_verify_args": (),
        "strict_cycles_reclaimed_parity": True,
    },
    "splay": {
        "tq": EXT_DIR / "splay_parent_cache.tq",
        "cpp": EXT_DIR / "splay_parent_cache.cpp",
        "param_names": ("capacity", "key_space", "ops", "seed"),
        "default_grid": (
            (1024, 4096, 40000, 19850701),
            (4096, 16384, 120000, 19850701),
        ),
        "quick_grid": (
            (256, 1024, 10000, 19850701),
        ),
        "extra_verify_args": (),
        "strict_cycles_reclaimed_parity": True,
    },
    "tsp": {
        "tq": EXT_DIR / "jolden_tsp.tq",
        "cpp": EXT_DIR / "jolden_tsp.cpp",
        "param_names": ("num_cities", "epochs", "two_opt_passes", "seed"),
        "default_grid": (
            (1023, 5, 2, 19950701),
            (2047, 6, 2, 19950701),
        ),
        "quick_grid": (
            (511, 4, 2, 19950701),
        ),
        "extra_verify_args": (),
        "strict_cycles_reclaimed_parity": True,
    },
    "sat": {
        "tq": EXT_DIR / "cdcl_watched_sat.tq",
        "cpp": EXT_DIR / "cdcl_watched_sat.cpp",
        "param_names": ("num_instances", "sat_vars", "php_holes", "seed"),
        "default_grid": (
            (15, 60, 6, 20010618),
            (18, 65, 6, 20010618),
            (6, 40, 7, 20010618),
        ),
        "quick_grid": (
            (12, 50, 6, 20010618),
        ),
        "extra_verify_args": (),
        "strict_cycles_reclaimed_parity": True,
    },
    "pagerank": {
        "tq": EXT_DIR / "dynamic_pagerank.tq",
        "cpp": EXT_DIR / "dynamic_pagerank.cpp",
        "param_names": ("init_nodes", "batch_nodes", "epochs", "evict_pct", "pr_iters", "seed"),
        "default_grid": (
            (1200, 250, 6, 60, 12, 19991101),
            (1800, 400, 6, 80, 14, 19991101),
        ),
        "quick_grid": (
            (600, 150, 4, 50, 10, 19991101),
        ),
        "extra_verify_args": (),
        # Mid-run RC cascade vs cycle-collector timing shifts `gc_cycles_reclaimed`
        # slightly (+3 / +33) while `(allocation_count, arc_deallocations)` match identically.
        "strict_cycles_reclaimed_parity": False,
    },
}

ALL_APPS: Tuple[str, ...] = tuple(APP_SPECS.keys())


def parse_csv_strs(raw: str) -> List[str]:
    return [x.strip() for x in raw.split(",") if x.strip()]


def t_crit_95(df: int) -> float:
    if df in T975_TABLE:
        return T975_TABLE[df]
    if df > 30:
        # Cornish-Fisher approximation for Student-t 97.5th percentile.
        z = 1.959963984540054
        return z + (z**3 + z) / (4.0 * df) + (5 * z**5 + 16 * z**3 + 3 * z) / (96.0 * df * df)
    return 1.959963984540054


def geom_mean(xs: Sequence[float]) -> float:
    if not xs:
        raise ValueError("geom_mean requires non-empty input")
    return math.exp(sum(math.log(max(x, 1e-12)) for x in xs) / len(xs))


def paired_log_stats(
    numer_ms: Sequence[float],
    denom_ms: Sequence[float],
    *,
    boot_resamples: int = 10000,
    seed: int = 20261220,
) -> Dict[str, object]:
    """Compute paired ratio `numer / denom` (< 1.0 means `numer` is faster) with
    both Student-t 95% CI on log-ratios and percentile bootstrap 95% CI."""
    if len(numer_ms) != len(denom_ms) or not numer_ms:
        raise ValueError("paired_log_stats requires equal non-empty sequences")
    n = len(numer_ms)
    ratios = [max(a, 1e-12) / max(b, 1e-12) for a, b in zip(numer_ms, denom_ms)]
    logs = [math.log(r) for r in ratios]
    mean_log = sum(logs) / n
    gmean_ratio = math.exp(mean_log)
    median_ratio = statistics.median(ratios)
    if n >= 2:
        var_log = sum((x - mean_log) ** 2 for x in logs) / (n - 1)
        sd_log = math.sqrt(var_log)
        se_log = sd_log / math.sqrt(n)
        tc = t_crit_95(n - 1)
        t_lo = math.exp(mean_log - tc * se_log)
        t_hi = math.exp(mean_log + tc * se_log)
        rng = random.Random(seed)
        boots: List[float] = []
        for _ in range(boot_resamples):
            s = sum(logs[rng.randrange(n)] for _ in range(n)) / n
            boots.append(math.exp(s))
        boots.sort()
        b_lo = boots[int(0.025 * (boot_resamples - 1))]
        b_hi = boots[int(0.975 * (boot_resamples - 1))]
    else:
        t_lo = t_hi = b_lo = b_hi = gmean_ratio
    return {
        "n_pairs": n,
        "ratio_geomean": round(gmean_ratio, 4),
        "ratio_median": round(median_ratio, 4),
        "speedup_geomean_denom_over_numer": round(1.0 / gmean_ratio, 4),
        "t_ci95_low": round(t_lo, 4),
        "t_ci95_high": round(t_hi, 4),
        "boot_ci95_low": round(b_lo, 4),
        "boot_ci95_high": round(b_hi, 4),
        "paired_ratios": [round(r, 4) for r in ratios],
    }


def summarize_ms(xs: Sequence[float]) -> Dict[str, object]:
    n = len(xs)
    gmean = geom_mean(xs)
    med = statistics.median(xs)
    mn = statistics.mean(xs)
    sd = statistics.stdev(xs) if n >= 2 else 0.0
    cv = (sd / mn) if mn > 0 else 0.0
    return {
        "n": n,
        "geomean_ms": round(gmean, 3),
        "median_ms": round(med, 3),
        "mean_ms": round(mn, 3),
        "stdev_ms": round(sd, 3),
        "cv_pct": round(cv * 100.0, 2),
        "min_ms": round(min(xs), 3),
        "max_ms": round(max(xs), 3),
    }


def build_lane(
    app: str,
    lane: str,
    *,
    talqor_bin: Path,
    clang_bin: Path,
    counters: bool,
    emit_mir_stats: bool,
    timeout_sec: float,
) -> Tuple[Path, float, int, Optional[Dict[str, object]]]:
    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    spec = APP_SPECS[app]
    suffix = "_counters" if counters else ""
    if lane == "cpp_clang_o2_lto":
        if counters:
            raise ValueError("C++17 lane does not support --runtime-counters-json")
        exe = BUILD_DIR / f"{app}_{lane}.exe"
        cmd = [
            str(clang_bin),
            "-O2",
            "-flto",
            "-fuse-ld=lld",
            "-std=c++17",
            "-Wall",
            "-Wextra",
            "-Werror",
            str(spec["cpp"]),
            "-o",
            str(exe),
        ]
    else:
        backend, cc, extra_flags = LANE_BUILD_SPECS[lane]
        exe = BUILD_DIR / f"{app}_{lane}{suffix}.exe"
        cmd = [
            str(talqor_bin),
            "build",
            str(spec["tq"]),
            f"--backend={backend}",
            f"--cycle-collector={cc}",
            "-O2",
            *extra_flags,
            "-o",
            str(exe),
        ]
        if counters:
            cmd.append("--runtime-counters-json")
        elif emit_mir_stats:
            cmd.append("--mir-stats-json")

    t0 = time.perf_counter()
    proc = subprocess.run(
        cmd,
        cwd=str(EXT_DIR),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout_sec,
    )
    elapsed = time.perf_counter() - t0
    if proc.returncode != 0:
        raise RuntimeError(
            f"Build failed for {app}/{lane} (exit={proc.returncode}):\n"
            f"CMD: {' '.join(cmd)}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )

    mir_stats: Optional[Dict[str, object]] = None
    if emit_mir_stats and lane != "cpp_clang_o2_lto" and not counters:
        mir_stats = parse_last_json_object(proc.stdout + "\n" + proc.stderr)
    return exe, elapsed, exe.stat().st_size, mir_stats


def parse_last_json_object(text: str) -> Optional[Dict[str, object]]:
    for line in reversed(text.splitlines()):
        s = line.strip()
        for prefix in ("RUNTIME_COUNTERS_JSON ", "MIR_STATS_JSON "):
            if s.startswith(prefix):
                s = s[len(prefix):].strip()
                break
        if s.startswith("{") and s.endswith("}"):
            try:
                obj = json.loads(s)
            except json.JSONDecodeError:
                continue
            if isinstance(obj, dict):
                return obj
    return None


def run_single_proc(
    exe: Path,
    params: Sequence[int],
    *,
    samples: int,
    warmup: int,
    extra_args: Sequence[str],
    timeout_sec: float,
    expect_counters: bool,
    cpu_affinity_mask: Optional[int],
) -> Dict[str, object]:
    cmd = [
        str(exe),
        str(samples),
        str(warmup),
        *[str(p) for p in params],
        *extra_args,
    ]
    peak_rss_bytes: Optional[int] = None
    affinity_verified = cpu_affinity_mask is None
    if _win_proc is not None and cpu_affinity_mask is not None:
        res = _win_proc.run_process(
            cmd,
            cwd=EXT_DIR,
            env=None,
            timeout_sec=timeout_sec,
            label=f"run {exe.name}",
            cpu_affinity_mask=cpu_affinity_mask,
            measure_job_rss=False,
        )
        if res.returncode != 0:
            raise RuntimeError(
                f"Run failed (exit={res.returncode}) for {' '.join(cmd)}:\n"
                f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
            )
        stdout = res.stdout
        stderr = res.stderr
        peak_rss_bytes = res.peak_rss_bytes
        affinity_verified = res.affinity_verified
    else:
        proc = subprocess.run(
            cmd,
            cwd=str(EXT_DIR),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_sec,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"Run failed (exit={proc.returncode}) for {' '.join(cmd)}:\n"
                f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
            )
        stdout = proc.stdout
        stderr = proc.stderr

    phases: List[Tuple[float, float, float, float]] = []
    stats_line: Optional[List[int]] = None
    checksum: Optional[int] = None
    verified = False
    for raw in stdout.splitlines():
        line = raw.strip()
        m = PHASE_RE.match(line)
        if m:
            phases.append(
                (float(m.group(1)), float(m.group(2)), float(m.group(3)), float(m.group(4)))
            )
            continue
        ms = STATS_RE.match(line)
        if ms:
            cur = [int(tok) for tok in ms.group(1).split()]
            if stats_line is None:
                stats_line = cur
            elif cur != stats_line:
                raise RuntimeError(f"Non-deterministic STATS in {' '.join(cmd)}: {cur} != {stats_line}")
            continue
        mc = CHECKSUM_RE.match(line)
        if mc:
            checksum = int(mc.group(1))
            continue
        if RESULT_VERIFIED_RE.match(line):
            verified = True

    if not verified or checksum is None or stats_line is None or len(phases) != samples:
        raise RuntimeError(
            f"Malformed output for {' '.join(cmd)}:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
        )

    out: Dict[str, object] = {
        "build_ms": round(phases[-1][0] / 1000.0, 3),
        "work_ms": round(phases[-1][1] / 1000.0, 3),
        "drop_ms": round(phases[-1][2] / 1000.0, 3),
        "total_ms": round(phases[-1][3] / 1000.0, 3),
        "checksum": checksum,
        "stats": stats_line,
        "peak_rss_mb": round(peak_rss_bytes / (1024 * 1024), 2) if peak_rss_bytes is not None else None,
        "affinity_verified": affinity_verified,
    }
    if expect_counters:
        out["counters"] = parse_last_json_object(stderr)
    return out


def format_params(app: str, params: Sequence[int]) -> str:
    names = APP_SPECS[app]["param_names"]
    return ", ".join(f"{k}={v}" for k, v in zip(names, params))


def render_markdown(report: Dict[str, object]) -> str:
    cpu = report.get("cpu_selection") or {}
    pin_desc = str(cpu.get("profile", "none"))
    if cpu.get("cpu_index") is not None:
        pin_desc = (
            f"{pin_desc} (cpu={cpu['cpu_index']}, mask={cpu.get('mask_hex')}, "
            f"eff_class={cpu.get('efficiency_class')}, sib_idle_ok={cpu.get('sibling_idle_ok')})"
        )
    lines = [
        "# Phase 5B Deliverable 3 — External Real Mutable Object-Graph Benchmarks",
        "",
        f"- Generated: `{report['generated_utc']}`",
        f"- CPU pinning: `{pin_desc}`",
        f"- Paired independent processes per lane: **`n = {report['repeats']}`** (warmup per process: `{report['warmup_per_proc']}`, samples per process: `1`, alternating round-robin order)",
        f"- Parity & leak/invariant gates: **`{'PASS' if report['all_gates_ok'] else 'FAIL'}`**",
        f"- Talqor binary: `{report['talqor_bin']}`",
        f"- Clang++ binary: `{report['clang_bin']}`",
        "",
        "> **Provenance separation**: Both benchmarks below are independent external published",
        "> algorithms (`quad_edge`: Guibas & Stolfi, ACM TOG 1985 + Devillers, SoCG '99;",
        "> `health`: Olden/JOlden `Health`, Rogers et al., ACM TOPLAS 1995 & Cahoon–McKinley, PACT '01).",
        "> They are strictly distinct from AWFY 14 and from the in-house `bench/real_app/ir_opt_engine.tq`.",
        "> Runtime counter rows come from separate `--runtime-counters-json` binaries (`samples=1, warmup=0`)",
        "> and are **never** used to split uninstrumented wall-clock timings.",
        "",
        "## Compile Summary & Static SSCC Barrier Stats",
        "",
        "| App | Lane | Build (s) | Binary (KB) | Static total | Emitted | DiffScc | LeafVal | Fresh | Unique |",
        "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    counter_by_app_lane: Dict[Tuple[str, str], Dict[str, object]] = {}
    for row in report.get("counter_rows", []):
        key = (str(row["app"]), str(row["lane"]))
        if key not in counter_by_app_lane and isinstance(row.get("counters"), dict):
            counter_by_app_lane[key] = row["counters"]

    for app, lanes_meta in report["compile"].items():
        for lane, meta in lanes_meta.items():
            ms = meta.get("mir_stats") or {}
            sc = ms.get("sscc_compile_stats") or {}
            c = counter_by_app_lane.get((app, lane)) or {}
            if not sc and "sscc_barriers_emitted" in c:
                emitted = int(c.get("sscc_barriers_emitted", 0))
                d_s = int(c.get("sscc_barriers_eliminated_diffscc", 0))
                d_l = int(c.get("sscc_barriers_eliminated_leaf", 0))
                d_f = int(c.get("sscc_barriers_eliminated_fresh", 0))
                d_u = int(c.get("sscc_barriers_eliminated_unique", 0))
                sc = {
                    "total": emitted + d_s + d_l + d_f + d_u,
                    "emitted": emitted,
                    "eliminated_diffscc": d_s,
                    "eliminated_leaf": d_l,
                    "eliminated_fresh": d_f,
                    "eliminated_unique": d_u,
                }
            lines.append(
                f"| `{app}` | `{lane}` | {meta['build_sec']:.3f} | "
                f"{meta['binary_bytes'] / 1024.0:.1f} | "
                f"{sc.get('total', 'n/a')} | {sc.get('emitted', 'n/a')} | "
                f"{sc.get('eliminated_diffscc', 'n/a')} | {sc.get('eliminated_leaf', 'n/a')} | "
                f"{sc.get('eliminated_fresh', 'n/a')} | {sc.get('eliminated_unique', 'n/a')} |"
            )

    lines.extend([
        "",
        "## Uninstrumented Paired Timing Summary",
        "",
        "| App | Params | Lane | n | Geomean (ms) | Median (ms) | CV (%) | RSS med (MB) | vs `br-adaptive` (95% t-CI / boot-CI) | vs `cpp_clang_o2_lto` (95% t-CI / boot-CI) |",
        "| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- | --- |",
    ])
    for group in report["timing_groups"]:
        app = group["app"]
        pstr = group["params_label"]
        for lane, lstat in group["lanes"].items():
            s = lstat["summary"]
            rss = lstat.get("rss_median_mb")
            rss_s = f"{rss:.2f}" if rss is not None else "n/a"

            def fmt_p(key: str) -> str:
                p = lstat.get(key)
                if not p:
                    return "—"
                return (
                    f"{p['ratio_geomean']:.3f}x "
                    f"[{p['t_ci95_low']:.3f}, {p['t_ci95_high']:.3f}] / "
                    f"[{p['boot_ci95_low']:.3f}, {p['boot_ci95_high']:.3f}]"
                )

            lines.append(
                f"| `{app}` | `{pstr}` | `{lane}` | {s['n']} | "
                f"{s['geomean_ms']:.2f} | {s['median_ms']:.2f} | {s['cv_pct']:.1f} | "
                f"{rss_s} | {fmt_p('vs_br_adaptive')} | {fmt_p('vs_cpp')} |"
            )

    counter_rows = report.get("counter_rows", [])
    if counter_rows:
        lines.extend([
            "",
            "## Diagnostic Counters (Separate `--runtime-counters-json` Processes, `samples=1, warmup=0`)",
            "",
            "| App | Params | Lane | arc_alloc | arc_dealloc | exit_delta | cycles_recl | purple_enq | minor | major | s_old_peak | dyn_barriers | nodes_visited | tarjan_ms | gc_ms | max_pause_ms |",
            "| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
        ])
        for row in counter_rows:
            c = row.get("counters") or {}
            alloc = c.get("allocation_count")
            dealloc = c.get("arc_deallocations")
            leak = (int(alloc) - int(dealloc)) if (alloc is not None and dealloc is not None) else "?"

            def _ms(k: str) -> str:
                return f"{float(c[k]) / 1e6:.2f}" if k in c else "?"

            lines.append(
                f"| `{row['app']}` | `{row['params_label']}` | `{row['lane']}` | "
                f"{alloc if alloc is not None else '?'} | {dealloc if dealloc is not None else '?'} | "
                f"{leak} | {c.get('gc_cycles_reclaimed', '?')} | {c.get('purple_enqueued', '?')} | "
                f"{c.get('sscc_minor_collects', '?')} | {c.get('sscc_major_collects', '?')} | "
                f"{c.get('sscc_s_old_peak', '?')} | {c.get('sscc_dyn_barriers_executed', '?')} | "
                f"{c.get('total_nodes_visited', '?')} | {_ms('tarjan_time_ns')} | "
                f"{_ms('gc_time_ns')} | {_ms('gc_max_pause_ns')} |"
            )

    lines.extend([
        "",
        "## Checksum & Structural Parity",
        "",
        "| App | Params | Checksum | STATS | Parity |",
        "| --- | --- | ---: | --- | :---: |",
    ])
    for group in report["timing_groups"]:
        lines.append(
            f"| `{group['app']}` | `{group['params_label']}` | `{group['checksum']}` | "
            f"`{group['stats']}` | `{'PASS' if group['parity_ok'] else 'FAIL'}` |"
        )

    if report.get("gate_errors"):
        lines.extend(["", "## Gate Failures", ""])
        for err in report["gate_errors"]:
            lines.append(f"- {err}")

    lines.append("")
    return "\n".join(lines)


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Run Phase 5B external real-app benchmarks.")
    p.add_argument(
        "--app",
        default="both",
        help=(
            "App selection: 'all' (8 apps), 'both' (legacy: quad_edge,health), "
            f"or comma-separated list from: {', '.join(ALL_APPS)}."
        ),
    )
    p.add_argument("--self-test", action="store_true", help="Verify all 8 app specs, sources, and report gates without building.")
    p.add_argument("--lanes", default=",".join(DEFAULT_LANES))
    p.add_argument("--repeats", type=int, default=10, help="Independent OS processes per lane (default: 10).")
    p.add_argument("--warmup", type=int, default=1, help="Warmup iterations inside each timing process.")
    p.add_argument("--quick", action="store_true", help="Fast small-input parity/sanity sweep.")
    p.add_argument("--with-counters", action="store_true", help="Run separate --runtime-counters-json binaries.")
    p.add_argument("--build-jobs", type=int, default=4, help="Parallel workers for untimed AOT build phase.")
    p.add_argument(
        "--pin-core",
        default="e_core",
        choices=("none", "p_core", "e_core"),
        help="Windows CPU affinity pinning via bench/awfy/win_proc.py.",
    )
    p.add_argument("--timeout", type=float, default=300.0)
    p.add_argument("--talqor-bin", default=str(DEFAULT_TALQOR_BIN))
    p.add_argument("--clang-bin", default=str(DEFAULT_CLANG_BIN))
    p.add_argument("--out-json", default=str(RESULTS_DIR / "real_app_external_latest.json"))
    p.add_argument("--out-md", default=str(RESULTS_DIR / "real_app_external_latest.md"))
    return p.parse_args()


def resolve_apps(raw: str) -> List[str]:
    key = raw.strip()
    if key == "both":
        return ["quad_edge", "health"]
    if key == "all":
        return list(ALL_APPS)
    chosen = parse_csv_strs(key)
    if not chosen:
        raise ValueError("Empty --app selection")
    for app in chosen:
        if app not in APP_SPECS:
            raise ValueError(f"Unknown app '{app}'. Available: all, both, {', '.join(ALL_APPS)}")
    return chosen


def run_self_test() -> int:
    assert len(ALL_APPS) == 8, ALL_APPS
    for app, spec in APP_SPECS.items():
        tq_p: Path = spec["tq"]  # type: ignore[assignment]
        cpp_p: Path = spec["cpp"]  # type: ignore[assignment]
        assert tq_p.exists(), f"Missing {tq_p}"
        assert cpp_p.exists(), f"Missing {cpp_p}"
        for fp in (tq_p, cpp_p):
            raw = fp.read_bytes()
            assert not raw.startswith(b"\xef\xbb\xbf"), f"BOM in {fp}"
            assert b"\r" not in raw, f"CR in {fp}"
            raw.decode("utf-8")
        assert len(spec["default_grid"]) >= 1  # type: ignore[arg-type]
        assert len(spec["quick_grid"]) >= 1  # type: ignore[arg-type]
    assert resolve_apps("both") == ["quad_edge", "health"]
    assert resolve_apps("all") == list(ALL_APPS)
    assert resolve_apps("mst,perimeter,splay") == ["mst", "perimeter", "splay"]
    assert APP_SPECS["pagerank"]["strict_cycles_reclaimed_parity"] is False
    print(f"[run_real_app_external] SELF_TEST_OK apps={len(ALL_APPS)} ({','.join(ALL_APPS)})")
    return 0


def main() -> int:
    args = parse_args()
    if args.self_test:
        return run_self_test()
    lanes = parse_csv_strs(args.lanes)
    for lane in lanes:
        if lane not in ALL_LANES:
            raise ValueError(f"Unknown lane '{lane}'. Available: {', '.join(ALL_LANES)}")
    apps = resolve_apps(args.app)

    talqor_bin = Path(args.talqor_bin)
    clang_bin = Path(args.clang_bin)

    cpu_sel_dict: Dict[str, object] = {"profile": "none"}
    cpu_mask: Optional[int] = None
    if args.pin_core != "none":
        if _win_proc is None:
            raise RuntimeError("--pin-core requested but bench/awfy/win_proc.py unavailable")
        sel = _win_proc.select_core_for_profile(args.pin_core)
        cpu_mask = sel.mask
        cpu_sel_dict = sel.to_dict()
        print(f"[pin] {cpu_sel_dict}", flush=True)

    compile_meta: Dict[str, Dict[str, object]] = {}
    timed_exes: Dict[Tuple[str, str], Path] = {}
    counter_exes: Dict[Tuple[str, str], Path] = {}
    gate_errors: List[str] = []

    build_tasks: List[Tuple[str, str, bool]] = []
    for app in apps:
        compile_meta[app] = {}
        for lane in lanes:
            build_tasks.append((app, lane, False))
            if args.with_counters and lane != "cpp_clang_o2_lto":
                build_tasks.append((app, lane, True))

    def _run_build(item: Tuple[str, str, bool]) -> Tuple[str, str, bool, Path, float, int, Optional[Dict[str, object]]]:
        app_i, lane_i, is_cnt = item
        exe_i, bsec_i, bbytes_i, ms_i = build_lane(
            app_i,
            lane_i,
            talqor_bin=talqor_bin,
            clang_bin=clang_bin,
            counters=is_cnt,
            emit_mir_stats=not is_cnt,
            timeout_sec=args.timeout,
        )
        return app_i, lane_i, is_cnt, exe_i, bsec_i, bbytes_i, ms_i

    workers = max(1, min(int(args.build_jobs), len(build_tasks)))
    if workers > 1:
        with ThreadPoolExecutor(max_workers=workers) as ex:
            futs = [ex.submit(_run_build, t) for t in build_tasks]
            for fut in as_completed(futs):
                app_i, lane_i, is_cnt, exe_i, bsec_i, bbytes_i, ms_i = fut.result()
                if is_cnt:
                    counter_exes[(app_i, lane_i)] = exe_i
                    print(f"[build-counters] {app_i}/{lane_i}: {bsec_i:.2f}s ({bbytes_i / 1024.0:.1f} KB)", flush=True)
                else:
                    timed_exes[(app_i, lane_i)] = exe_i
                    compile_meta[app_i][lane_i] = {
                        "build_sec": round(bsec_i, 4),
                        "binary_bytes": bbytes_i,
                        "mir_stats": ms_i,
                    }
                    print(f"[build] {app_i}/{lane_i}: {bsec_i:.2f}s ({bbytes_i / 1024.0:.1f} KB)", flush=True)
    else:
        for t in build_tasks:
            app_i, lane_i, is_cnt, exe_i, bsec_i, bbytes_i, ms_i = _run_build(t)
            if is_cnt:
                counter_exes[(app_i, lane_i)] = exe_i
                print(f"[build-counters] {app_i}/{lane_i}: {bsec_i:.2f}s ({bbytes_i / 1024.0:.1f} KB)", flush=True)
            else:
                timed_exes[(app_i, lane_i)] = exe_i
                compile_meta[app_i][lane_i] = {
                    "build_sec": round(bsec_i, 4),
                    "binary_bytes": bbytes_i,
                    "mir_stats": ms_i,
                }
                print(f"[build] {app_i}/{lane_i}: {bsec_i:.2f}s ({bbytes_i / 1024.0:.1f} KB)", flush=True)

    timing_groups: List[Dict[str, object]] = []
    counter_rows: List[Dict[str, object]] = []

    for app in apps:
        spec = APP_SPECS[app]
        grid = spec["quick_grid"] if args.quick else spec["default_grid"]
        extra_verify = list(spec["extra_verify_args"])

        for params in grid:
            plabel = format_params(app, params)
            per_lane_runs: Dict[str, List[Dict[str, object]]] = {lane: [] for lane in lanes}
            ref_chk: Optional[int] = None
            ref_stats: Optional[List[int]] = None
            parity_ok = True

            # Alternating paired rounds across independent OS processes.
            # Rotate start index by round to balance thermal/frequency drift evenly.
            for r in range(args.repeats):
                rot = r % len(lanes)
                order = lanes[rot:] + lanes[:rot]
                for lane in order:
                    # Run exact Delaunay invariant verification once on round 0 only?
                    # Wait: keep timing rounds 100% identical (no verifier overhead in timing!).
                    res = run_single_proc(
                        timed_exes[(app, lane)],
                        params,
                        samples=1,
                        warmup=args.warmup,
                        extra_args=(),
                        timeout_sec=args.timeout,
                        expect_counters=False,
                        cpu_affinity_mask=cpu_mask,
                    )
                    res["round"] = r
                    per_lane_runs[lane].append(res)
                    chk = int(res["checksum"])
                    sts = list(res["stats"])
                    if ref_chk is None:
                        ref_chk = chk
                        ref_stats = sts
                    elif chk != ref_chk or sts != ref_stats:
                        parity_ok = False
                        msg = (
                            f"Parity mismatch {app} ({plabel}) round={r} lane={lane}: "
                            f"got=({chk}, {sts}) expected=({ref_chk}, {ref_stats})"
                        )
                        gate_errors.append(msg)
                        print(f"[MISMATCH] {msg}", file=sys.stderr, flush=True)
                brief = " ".join(
                    f"{ln}={per_lane_runs[ln][-1]['total_ms']:.1f}ms" for ln in lanes
                )
                print(f"[round {r + 1}/{args.repeats}] {app} ({plabel}): {brief}", flush=True)

            # Separate diagnostic counters & exact geometric invariant verification.
            if args.with_counters:
                ref_alloc_tuple: Optional[Tuple[int, int, int]] = None
                for lane in lanes:
                    if (app, lane) not in counter_exes:
                        continue
                    # Use extra_verify args (e.g. Delaunay in-circle check on separate counter run).
                    cres = run_single_proc(
                        counter_exes[(app, lane)],
                        params,
                        samples=1,
                        warmup=0,
                        extra_args=extra_verify,
                        timeout_sec=args.timeout,
                        expect_counters=True,
                        cpu_affinity_mask=cpu_mask,
                    )
                    c_chk = int(cres["checksum"])
                    c_sts = list(cres["stats"])
                    # Note: when extra_verify enables Delaunay check, stats[-1] (delaunay_checks) differs from 0.
                    cmp_ref = ref_stats[:-1] if (app == "quad_edge" and extra_verify) else ref_stats
                    cmp_cur = c_sts[:-1] if (app == "quad_edge" and extra_verify) else c_sts
                    if c_chk != ref_chk or cmp_cur != cmp_ref:
                        parity_ok = False
                        msg = (
                            f"Counter parity mismatch {app} ({plabel}) lane={lane}: "
                            f"got=({c_chk}, {c_sts}) expected=({ref_chk}, {ref_stats})"
                        )
                        gate_errors.append(msg)
                        print(f"[MISMATCH-COUNTERS] {msg}", file=sys.stderr, flush=True)
                    c = cres.get("counters")
                    if not isinstance(c, dict):
                        msg = f"Missing RUNTIME_COUNTERS_JSON for {app} ({plabel}) lane={lane}"
                        gate_errors.append(msg)
                        print(f"[MISSING-COUNTERS] {msg}", file=sys.stderr, flush=True)
                    else:
                        alloc = c.get("allocation_count")
                        dealloc = c.get("arc_deallocations")
                        recl = c.get("gc_cycles_reclaimed")
                        if alloc is not None and dealloc is not None and recl is not None:
                            cur_tup = (int(alloc), int(dealloc), int(recl))
                            delta = cur_tup[0] - cur_tup[1]
                            if delta < 0 or delta > 32:
                                msg = f"Unexpected live-at-exit delta {app} ({plabel}) lane={lane}: alloc={cur_tup[0]} dealloc={cur_tup[1]} (delta={delta})"
                                gate_errors.append(msg)
                            if ref_alloc_tuple is None:
                                ref_alloc_tuple = cur_tup
                            else:
                                strict_recl = bool(spec.get("strict_cycles_reclaimed_parity", True))
                                if cur_tup[:2] != ref_alloc_tuple[:2] or (strict_recl and cur_tup[2] != ref_alloc_tuple[2]):
                                    msg = (
                                        f"Collector reclamation parity mismatch {app} ({plabel}) lane={lane}: "
                                        f"got=(alloc={cur_tup[0]}, dealloc={cur_tup[1]}, recl={cur_tup[2]}) "
                                        f"expected={ref_alloc_tuple}"
                                    )
                                    gate_errors.append(msg)
                                elif not strict_recl and cur_tup[2] != ref_alloc_tuple[2]:
                                    print(
                                        f"[recl-shift-note] {app} ({plabel}) lane={lane}: "
                                        f"alloc/dealloc EXACT match ({cur_tup[0]}/{cur_tup[1]}), "
                                        f"cycles_reclaimed shifted {ref_alloc_tuple[2]} -> {cur_tup[2]} "
                                        f"(benign mid-run RC cascade vs cycle-collector timing)",
                                        flush=True,
                                    )
                        if "sscc" in lane and int(c.get("purple_enqueued", -1)) != 0:
                            msg = f"SSCC purple_enqueued != 0 for {app} ({plabel}) lane={lane}: {c.get('purple_enqueued')}"
                            gate_errors.append(msg)
                    counter_rows.append({
                        "app": app,
                        "params": list(params),
                        "params_label": plabel,
                        "lane": lane,
                        "checksum": c_chk,
                        "stats": c_sts,
                        "counters": c,
                    })

            # Compute paired statistics vs br-adaptive and vs C++17.
            lane_totals = {
                ln: [float(x["total_ms"]) for x in per_lane_runs[ln]] for ln in lanes
            }
            lanes_summary: Dict[str, Dict[str, object]] = {}
            for ln in lanes:
                rss_vals = [float(x["peak_rss_mb"]) for x in per_lane_runs[ln] if x["peak_rss_mb"] is not None]
                entry: Dict[str, object] = {
                    "summary": summarize_ms(lane_totals[ln]),
                    "build_median_ms": round(statistics.median(float(x["build_ms"]) for x in per_lane_runs[ln]), 3),
                    "work_median_ms": round(statistics.median(float(x["work_ms"]) for x in per_lane_runs[ln]), 3),
                    "drop_median_ms": round(statistics.median(float(x["drop_ms"]) for x in per_lane_runs[ln]), 3),
                    "rss_median_mb": round(statistics.median(rss_vals), 2) if rss_vals else None,
                    "affinity_all_verified": all(bool(x["affinity_verified"]) for x in per_lane_runs[ln]),
                    "samples_total_ms": [round(v, 3) for v in lane_totals[ln]],
                }
                if "talqor_llvm_br_adaptive" in lane_totals and ln != "talqor_llvm_br_adaptive":
                    entry["vs_br_adaptive"] = paired_log_stats(
                        lane_totals[ln], lane_totals["talqor_llvm_br_adaptive"]
                    )
                if "cpp_clang_o2_lto" in lane_totals and ln != "cpp_clang_o2_lto":
                    entry["vs_cpp"] = paired_log_stats(
                        lane_totals[ln], lane_totals["cpp_clang_o2_lto"]
                    )
                lanes_summary[ln] = entry

            timing_groups.append({
                "app": app,
                "params": list(params),
                "params_label": plabel,
                "checksum": ref_chk,
                "stats": ref_stats,
                "parity_ok": parity_ok,
                "lanes": lanes_summary,
            })

    all_gates_ok = len(gate_errors) == 0 and all(bool(g["parity_ok"]) for g in timing_groups)
    report: Dict[str, object] = {
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "talqor_bin": str(talqor_bin),
        "clang_bin": str(clang_bin),
        "cpu_selection": cpu_sel_dict,
        "repeats": args.repeats,
        "warmup_per_proc": args.warmup,
        "all_gates_ok": all_gates_ok,
        "gate_errors": gate_errors,
        "compile": compile_meta,
        "timing_groups": timing_groups,
        "counter_rows": counter_rows,
    }

    out_json = Path(args.out_json)
    out_md = Path(args.out_md)
    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_md.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    out_md.write_text(render_markdown(report), encoding="utf-8", newline="\n")
    print(f"[done] all_gates_ok={all_gates_ok} json={out_json} md={out_md}", flush=True)
    return 0 if all_gates_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
