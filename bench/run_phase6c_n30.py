#!/usr/bin/env python3
"""Phase 6C Dual-Microarchitecture n=30 Paired Benchmark Orchestrator.

Standardized, pure-stdlib paired multi-process benchmark runner supporting:
  - Windows Raptor Lake (Intel i7-13700H): non-HT E-core pinning (default CPU 18)
    or explicit P-core pinning with HT-sibling idle verification & kernel
    `PeakWorkingSetSize` via `bench/awfy/win_proc.py`.
  - Native Linux Sapphire Rapids (Intel Xeon Platinum 8470Q): physical core
    pinning (default core 206) with exact child peak RSS via the low-footprint
    C99 `bench/linux_nim_orc/measure_rss_exec.c` wrapper (eliminating Python's
    ~20 MB `fork()` `mm->hiwater_rss` floor).

Covers all four Phase 6C/6D benchmark families:
  1. `scale`    : Scale 6 (`AcyclicBTree`, `AcyclicLList`, `AcyclicRBTree`,
                  `CyclicMixedGraph`, `CyclicFigure8Split`, `AdversarialStoreHeavy`)
  2. `ir_opt`   : In-house `bench/real_app/ir_opt_engine.{tq,cpp}`
  3. `external` : All 8 external independent applications in `bench/real_app_external/`
                  (`quad_edge`, `health`, `mst`, `perimeter`, `splay`, `tsp`,
                  `sat`, `pagerank`)
  4. `awfy`     : Key ARC / cycle-collector AWFY benchmarks (`list`, `storage`,
                  `towers`, `havlak`, `deltablue`, `richards`, `cd`, `json`)

Scientific integrity guarantees:
  - Strictly separates uninstrumented alternating paired timing binaries/processes
    (`n=30` independent OS processes by default, counterbalanced/Latin-rotated)
    from separate `--runtime-counters-json` diagnostic processes.
  - Hard-rejects any timing command carrying instrumentation flags via
    `stats_paired_ci.assert_uninstrumented_cmd`.
  - Reports consistent geometric mean & median wall/episode times, 10,000-resample
    BCa + percentile bootstrap 95% CIs, exact Student-t 95% CIs on log-ratios,
    per-sample raw archival, and full Phase 6A.7 cost-model + mid-run/exit-cleanup
    counter vectors (`D_nz`, `P_enq`, `S`, `(1-e)S`, `I_W`, `W`, `M_W`, `W_scan`,
    `F_minor`/`F_major`, pause quantiles, mid-run vs. exit-cleanup split).

Run `--self-test` to validate registries, scheduling, statistics, counter
conservation checks, and report rendering without launching benchmarks.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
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
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

BENCH_DIR = Path(__file__).resolve().parent
REPO_ROOT = BENCH_DIR.parent
AWFY_DIR = BENCH_DIR / "awfy"
SCALE_DIR = BENCH_DIR / "scale"
REAL_APP_DIR = BENCH_DIR / "real_app"
EXT_APP_DIR = BENCH_DIR / "real_app_external"
LINUX_ORC_DIR = BENCH_DIR / "linux_nim_orc"
DEFAULT_RESULTS_DIR = BENCH_DIR / "results_6c_n30"
DEFAULT_BUILD_DIR = BENCH_DIR / "build_6c_n30"

for _p in (str(BENCH_DIR), str(AWFY_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import stats_paired_ci as spci  # noqa: E402

try:
    import win_proc as _win_proc  # type: ignore[import-not-found]
except Exception:
    _win_proc = None

SCHEMA_VERSION = "phase6c-n30-v1"
DEFAULT_REPEATS = 30
DEFAULT_BOOTSTRAP_RESAMPLES = 10_000
DEFAULT_BOOTSTRAP_SEED = 20261220
DEFAULT_WINDOWS_CPU = 18  # Intel i7-13700H non-HT E-core (zero HT sibling contention)
DEFAULT_LINUX_CPU = 206   # Intel Xeon Platinum 8470Q isolated physical core

DEFAULT_WINDOWS_CLANG = Path(r"G:\Programs\LLVM\bin\clang++.exe")
DEFAULT_WINDOWS_VCVARS = Path(
    r"C:\Program Files\Microsoft Visual Studio\2022\Enterprise\VC\Auxiliary\Build\vcvars64.bat"
)
RSS_WRAPPER_SRC = LINUX_ORC_DIR / "measure_rss_exec.c"
RSS_WRAPPER_MAX_FLOOR_KB = 2560

COUNTERS_PREFIX = "RUNTIME_COUNTERS_JSON "
MIR_STATS_PREFIX = "MIR_STATS_JSON "

PHASE_RE = re.compile(
    r"^PHASE_US\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s*$"
)
SAMPLE_RE = re.compile(r"^SAMPLE_US=?\s+([0-9eE+\-.]+)\s*$")
STATS_RE = re.compile(r"^STATS\s+([0-9 ]+)\s*$")
CHECKSUM_RE = re.compile(r"^CHECKSUM\s+([0-9]+)\s*$")
RESULT_VERIFIED_RE = re.compile(r"^RESULT\b.*\bverified=true\b")

# Complete Phase 6A.7 scalar counter keys required for Phase 6C (mid-run vs exit split)
# and Phase 6D (analytical cost model T_BR / T_SSCC).
PHASE6A7_SCALAR_COUNTER_KEYS: Tuple[str, ...] = (
    # Core ARC & allocation
    "allocation_count",
    "allocation_bytes",
    "arc_retain_calls",
    "arc_release_calls",
    "arc_deallocations",
    # D_nz: non-zero reference decrements
    "arc_decref_nonzero",
    "decref_nonzero_cycle_capable",
    "decref_nonzero_acyclic",
    # P_enq: purple buffer ops
    "purple_enqueued",
    "purple_already_buffered",
    "purple_unbuffered_on_free",
    # S, (1-e)S, I_W: static & dynamic store barriers / witnesses
    "sscc_barriers_emitted",
    "sscc_barriers_eliminated_diffscc",
    "sscc_barriers_eliminated_fresh",
    "sscc_barriers_eliminated_unique",
    "sscc_barriers_eliminated_leaf",
    "sscc_barriers_eliminated_total",
    "sscc_barriers_total",
    "sscc_dyn_barriers_executed",
    "sscc_witnesses_inserted",
    "sscc_witness_inserted",
    "sscc_witness_already_set",
    "sscc_witness_acyclic_skipped",
    "witness_checks",
    "witness_insertions",
    "witness_retained",
    # W & M_W: witness set sizes & maintenance ops
    "sscc_s_new_peak",
    "sscc_s_old_peak",
    "live_cycle_capable_peak",
    "sscc_s_new_entry_sum",
    "sscc_s_old_entry_sum",
    "sscc_s_new_exit_sum",
    "sscc_s_old_exit_sum",
    "sscc_witness_promotions",
    "sscc_witness_acyclic_discards",
    "sscc_witness_compressed_discards",
    "sscc_witness_removed_from_old",
    "sscc_fvs_sccs_replaced",
    "sscc_fvs_witnesses_saved",
    "sscc_witness_unbuffered_on_arc_free",
    "sscc_witness_unbuffered_on_white_free",
    "sscc_witness_maint_ops",
    "sscc_minor_backoff_doublings",
    "sscc_minor_threshold_peak",
    # V_scan & E_scan (W_scan): total & per-phase breakdown + timings
    "total_nodes_visited",
    "total_edges_visited",
    "repeated_node_visits",
    "max_scan_nodes",
    "phase1_nodes_visited",
    "phase1_edges_visited",
    "phase2_nodes_visited",
    "phase2_edges_visited",
    "phase2b_nodes_visited",
    "phase2b_edges_visited",
    "phase3_white_nodes",
    "phase3_external_releases",
    "gc_temp_allocations",
    "gc_temp_bytes",
    "trial_time_ns",
    "rescue_time_ns",
    "tarjan_time_ns",
    "cascade_free_time_ns",
    # F_minor, F_major & pause quantiles
    "gc_collects",
    "sscc_minor_collects",
    "sscc_major_collects",
    "gc_cycles_reclaimed",
    "gc_reclaimed_bytes",
    "gc_time_ns",
    "gc_max_pause_ns",
    "gc_pause_p50_ns",
    "gc_pause_p95_ns",
    "gc_pause_p99_ns",
    "gc_midrun_pause_p50_ns",
    "gc_midrun_pause_p95_ns",
    "gc_midrun_pause_p99_ns",
    "gc_exit_cleanup_pause_p50_ns",
    "gc_exit_cleanup_pause_p95_ns",
    "gc_exit_cleanup_pause_p99_ns",
    # Mid-run vs. final exit-cleanup split (BR & SSCC)
    "gc_midrun_collects",
    "gc_midrun_minor_collects",
    "gc_midrun_major_collects",
    "gc_midrun_time_ns",
    "gc_midrun_max_pause_ns",
    "gc_midrun_nodes_visited",
    "gc_midrun_edges_visited",
    "gc_midrun_cycles_reclaimed",
    "gc_midrun_reclaimed_bytes",
    "gc_exit_cleanup_collects",
    "gc_exit_cleanup_minor_collects",
    "gc_exit_cleanup_major_collects",
    "gc_exit_cleanup_time_ns",
    "gc_exit_cleanup_max_pause_ns",
    "gc_exit_cleanup_nodes_visited",
    "gc_exit_cleanup_edges_visited",
    "gc_exit_cleanup_cycles_reclaimed",
    "gc_exit_cleanup_reclaimed_bytes",
)

PHASE6A7_ARRAY_COUNTER_KEYS: Tuple[str, ...] = (
    "gc_pause_ns_samples",
    "gc_midrun_pause_ns_samples",
    "gc_exit_cleanup_pause_ns_samples",
)


# ---------------------------------------------------------------------------
# Lane & workload specifications
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class LaneSpec:
    lane_id: str
    label: str
    lang: str  # "talqor" | "cpp"
    backend: str  # "llvm" | "cranelift" | "clang"
    cycle_collector: str  # "br-fixed" | "br-adaptive" | "sscc" | "none"
    extra_build_flags: Tuple[str, ...] = ()
    is_sscc: bool = False


ALL_LANES: Dict[str, LaneSpec] = {
    "cpp_clang_o2_lto": LaneSpec(
        lane_id="cpp_clang_o2_lto",
        label="C++17 Clang -O2 LTO",
        lang="cpp",
        backend="clang",
        cycle_collector="none",
    ),
    "br_fixed": LaneSpec(
        lane_id="br_fixed",
        label="Talqor LLVM -O2 BR-Fixed",
        lang="talqor",
        backend="llvm",
        cycle_collector="br-fixed",
    ),
    "br_adaptive": LaneSpec(
        lane_id="br_adaptive",
        label="Talqor LLVM -O2 BR-Adaptive",
        lang="talqor",
        backend="llvm",
        cycle_collector="br-adaptive",
    ),
    "sscc": LaneSpec(
        lane_id="sscc",
        label="Talqor LLVM -O2 SSCC Base",
        lang="talqor",
        backend="llvm",
        cycle_collector="sscc",
        is_sscc=True,
    ),
    "sscc_fvs": LaneSpec(
        lane_id="sscc_fvs",
        label="Talqor LLVM -O2 SSCC DFS-FVS",
        lang="talqor",
        backend="llvm",
        cycle_collector="sscc",
        extra_build_flags=("--sscc-compress-fvs",),
        is_sscc=True,
    ),
    "sscc_backoff": LaneSpec(
        lane_id="sscc_backoff",
        label="Talqor LLVM -O2 SSCC Minor-Backoff",
        lang="talqor",
        backend="llvm",
        cycle_collector="sscc",
        extra_build_flags=("--sscc-minor-backoff",),
        is_sscc=True,
    ),
    "sscc_decoupled": LaneSpec(
        lane_id="sscc_decoupled",
        label="Talqor LLVM -O2 SSCC Decoupled",
        lang="talqor",
        backend="llvm",
        cycle_collector="sscc",
        extra_build_flags=("--sscc-major-budget=decoupled",),
        is_sscc=True,
    ),
    "sscc_no_elision": LaneSpec(
        lane_id="sscc_no_elision",
        label="Talqor LLVM -O2 SSCC No-Elision",
        lang="talqor",
        backend="llvm",
        cycle_collector="sscc",
        extra_build_flags=("--sscc-elision=none",),
        is_sscc=True,
    ),
    "clif_sscc": LaneSpec(
        lane_id="clif_sscc",
        label="Talqor Cranelift -O2 SSCC Base",
        lang="talqor",
        backend="cranelift",
        cycle_collector="sscc",
        is_sscc=True,
    ),
}

DEFAULT_LANES_BY_FAMILY: Dict[str, Tuple[str, ...]] = {
    "scale": ("br_fixed", "br_adaptive", "sscc", "sscc_fvs"),
    "ir_opt": ("cpp_clang_o2_lto", "br_fixed", "br_adaptive", "sscc", "sscc_fvs"),
    "external": ("cpp_clang_o2_lto", "br_fixed", "br_adaptive", "sscc", "sscc_fvs"),
    "awfy": ("br_fixed", "br_adaptive", "sscc"),
}

ALL_FAMILIES: Tuple[str, ...] = ("scale", "ir_opt", "external", "awfy")
AWFY_KEY_ARC_SLUGS: Tuple[str, ...] = (
    "list",
    "storage",
    "towers",
    "havlak",
    "deltablue",
    "richards",
    "cd",
    "json",
)


@dataclass(frozen=True)
class WorkloadCase:
    family: str  # "scale" | "ir_opt" | "external" | "awfy"
    app_id: str
    case_id: str
    label: str
    tq_source: Path
    cpp_source: Optional[Path]
    cwd: Path
    output_kind: str  # "phase_us" | "sample_us"
    run_args_timed: Tuple[str, ...]      # args AFTER <exe> <samples> <warmup>
    run_args_counters: Tuple[str, ...]   # args AFTER <exe> 1 0
    timed_samples_per_proc: int = 1
    timed_warmup_per_proc: int = 0
    strict_cycles_reclaimed_parity: bool = True
    max_static_residual: int = 32
    param_meta: Tuple[Tuple[str, object], ...] = ()


def _load_python_module(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load module {name} from {path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def build_workload_registry(*, quick: bool = False) -> Dict[str, List[WorkloadCase]]:
    """Load canonical workload cases for all 4 families without duplicating registries."""
    reg: Dict[str, List[WorkloadCase]] = {fam: [] for fam in ALL_FAMILIES}

    # 1. Scale 6 (`bench/scale/suite.py`)
    scale_mod = _load_python_module("_phase6c_scale_suite", SCALE_DIR / "suite.py")
    scale_flagship_n: Dict[str, int] = {
        "acyclic_btree": 65535,
        "acyclic_llist": 100000,
        "acyclic_rbtree": 50000,
        "cyclic_mixed_graph": 50000,
        "cyclic_figure8_split": 50000,
        "adversarial_store_heavy": 50000,
    }
    scale_quick_n: Dict[str, int] = {
        "acyclic_btree": 4095,
        "acyclic_llist": 10000,
        "acyclic_rbtree": 10000,
        "cyclic_mixed_graph": 10000,
        "cyclic_figure8_split": 10000,
        "adversarial_store_heavy": 10000,
    }
    for spec in scale_mod.SCALE_BENCHMARKS:
        tq_src = scale_mod.source_path("talqor", spec.slug)
        if not tq_src.is_file():
            continue
        cpp_cand = scale_mod.source_path("cpp", spec.slug)
        cpp_src = cpp_cand if cpp_cand.is_file() else None
        n_val = (scale_quick_n if quick else scale_flagship_n).get(spec.slug, spec.quick_ns[0])
        extra = int(spec.default_extra)
        args = (str(n_val), str(extra))
        reg["scale"].append(
            WorkloadCase(
                family="scale",
                app_id=spec.slug,
                case_id=f"scale:{spec.slug}:N={n_val}:extra={extra}",
                label=f"{spec.name}(N={n_val}, extra={extra})",
                tq_source=tq_src,
                cpp_source=cpp_src,
                cwd=SCALE_DIR,
                output_kind="phase_us",
                run_args_timed=args,
                run_args_counters=args,
                timed_samples_per_proc=1,
                timed_warmup_per_proc=1 if not quick else 0,
                strict_cycles_reclaimed_parity=True,
                param_meta=(("N", n_val), ("extra", extra), ("category", spec.category)),
            )
        )

    # 2. In-house `ir_opt_engine` (`bench/real_app/`)
    ir_tq = REAL_APP_DIR / "ir_opt_engine.tq"
    ir_cpp = REAL_APP_DIR / "ir_opt_engine.cpp"
    if ir_tq.is_file():
        ir_grid = (
            ((5000, 50, 50, 2),)
            if quick
            else ((20000, 50, 50, 4), (50000, 50, 50, 6))
        )
        for n_val, rho, surv, epochs in ir_grid:
            args = (str(n_val), str(rho), str(surv), str(epochs))
            reg["ir_opt"].append(
                WorkloadCase(
                    family="ir_opt",
                    app_id="ir_opt_engine",
                    case_id=f"ir_opt:N={n_val}:rho={rho}:surv={surv}:e={epochs}",
                    label=f"ir_opt_engine(N={n_val}, rho={rho}, surv={surv}, e={epochs})",
                    tq_source=ir_tq,
                    cpp_source=ir_cpp if ir_cpp.is_file() else None,
                    cwd=REAL_APP_DIR,
                    output_kind="phase_us",
                    run_args_timed=args,
                    run_args_counters=args,
                    timed_samples_per_proc=1,
                    timed_warmup_per_proc=0,
                    strict_cycles_reclaimed_parity=True,
                    param_meta=(
                        ("N", n_val),
                        ("rho", rho),
                        ("survival_pct", surv),
                        ("epochs", epochs),
                    ),
                )
            )

    # 3. All 8 external independent applications (`bench/real_app_external/run_real_app_external.py`)
    ext_runner = EXT_APP_DIR / "run_real_app_external.py"
    if ext_runner.is_file():
        ext_mod = _load_python_module("_phase6c_ext_runner", ext_runner)
        for app_id, spec in ext_mod.APP_SPECS.items():
            tq_src = Path(spec["tq"])
            if not tq_src.is_file():
                continue
            cpp_cand = Path(spec["cpp"])
            cpp_src = cpp_cand if cpp_cand.is_file() else None
            grid = spec["quick_grid"] if quick else spec["default_grid"]
            param_names = tuple(spec["param_names"])
            extra_verify = tuple(str(x) for x in spec.get("extra_verify_args", ()))
            strict_recl = bool(spec.get("strict_cycles_reclaimed_parity", True))
            for params in grid:
                p_tuple = tuple(int(p) for p in params)
                p_tag = "_".join(str(p) for p in p_tuple)
                p_args = tuple(str(p) for p in p_tuple)
                reg["external"].append(
                    WorkloadCase(
                        family="external",
                        app_id=app_id,
                        case_id=f"ext:{app_id}:{p_tag}",
                        label=f"{app_id}({', '.join(f'{k}={v}' for k, v in zip(param_names, p_tuple))})",
                        tq_source=tq_src,
                        cpp_source=cpp_src,
                        cwd=EXT_APP_DIR,
                        output_kind="phase_us",
                        run_args_timed=p_args,
                        run_args_counters=p_args + extra_verify,
                        timed_samples_per_proc=1,
                        timed_warmup_per_proc=0,
                        strict_cycles_reclaimed_parity=strict_recl,
                        param_meta=tuple(zip(param_names, p_tuple)),
                    )
                )

    # 4. Key AWFY ARC/collector benchmarks (`bench/awfy/suite.py`)
    awfy_suite_path = AWFY_DIR / "suite.py"
    if awfy_suite_path.is_file():
        awfy_mod = _load_python_module("_phase6c_awfy_suite", awfy_suite_path)
        by_slug = {s.slug: s for s in awfy_mod.ALL_BENCHMARKS}
        for slug in AWFY_KEY_ARC_SLUGS:
            spec = by_slug.get(slug)
            if spec is None:
                continue
            tq_src = AWFY_DIR / "talqor" / f"{slug}.tq"
            if not tq_src.is_file():
                continue
            cpp_cand = AWFY_DIR / "cpp" / f"{slug}.cpp"
            cpp_src = cpp_cand if cpp_cand.is_file() else None
            batch = max(1, spec.default_batch // 5) if quick else spec.default_batch
            cnt_batch = 1 if spec.tier == "macro" else min(batch, 10)
            reg["awfy"].append(
                WorkloadCase(
                    family="awfy",
                    app_id=slug,
                    case_id=f"awfy:{slug}:b={batch}:p={spec.inner_param}",
                    label=f"AWFY/{spec.name}(batch={batch}, param={spec.inner_param})",
                    tq_source=tq_src,
                    cpp_source=cpp_src,
                    cwd=AWFY_DIR / "talqor",
                    output_kind="sample_us",
                    run_args_timed=(str(batch), str(spec.inner_param)),
                    run_args_counters=(str(cnt_batch), str(spec.inner_param)),
                    timed_samples_per_proc=3 if quick else 5,
                    timed_warmup_per_proc=1,
                    strict_cycles_reclaimed_parity=False,
                    param_meta=(
                        ("tier", spec.tier),
                        ("batch", batch),
                        ("inner_param", spec.inner_param),
                    ),
                )
            )

    return reg


# ---------------------------------------------------------------------------
# Platform environment, CPU pinning, and Linux measure_rss_exec wrapper
# ---------------------------------------------------------------------------

def resolve_platform(requested: str) -> str:
    if requested in ("windows", "linux"):
        return requested
    return "windows" if sys.platform == "win32" else "linux"


def default_talqor_bin(plat: str) -> Path:
    name = "talqor.exe" if plat == "windows" else "talqor"
    return REPO_ROOT / "target" / "release" / name


def default_clang_bin(plat: str) -> Path:
    if plat == "windows":
        if DEFAULT_WINDOWS_CLANG.is_file():
            return DEFAULT_WINDOWS_CLANG
        found = shutil.which("clang++")
        return Path(found) if found else DEFAULT_WINDOWS_CLANG
    for cand in ("clang++-18", "clang++"):
        found = shutil.which(cand)
        if found:
            return Path(found)
    return Path("clang++")


def load_windows_msvc_llvm_env(
    vcvars_path: Path, llvm_bin_dir: Path
) -> Dict[str, str]:
    env = dict(os.environ)
    if sys.platform != "win32":
        return env
    if vcvars_path.is_file():
        cmd = f'call "{vcvars_path}" >nul && set'
        cp = subprocess.run(
            ["cmd", "/c", cmd],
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


def build_linux_rss_wrapper(
    build_dir: Path,
    env: Mapping[str, str],
    *,
    prebuilt_bin: Optional[Path] = None,
) -> Tuple[Path, Dict[str, object]]:
    """Compile (or reuse) and self-test `bench/linux_nim_orc/measure_rss_exec.c`."""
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
            cmd = [
                cc, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
                "-o", str(wrapper), str(RSS_WRAPPER_SRC),
            ]
            cp = subprocess.run(
                cmd, env=dict(env), capture_output=True, text=True, check=False
            )
            if cp.returncode != 0:
                raise RuntimeError(
                    f"Failed to compile measure_rss_exec.c:\n{cp.stdout}\n{cp.stderr}"
                )
    cp = subprocess.run(
        [str(wrapper), "--self-test"],
        env=dict(env),
        capture_output=True,
        text=True,
        check=False,
    )
    if cp.returncode != 0:
        raise RuntimeError(f"measure_rss_exec --self-test failed:\n{cp.stdout}\n{cp.stderr}")
    last = cp.stdout.strip().splitlines()[-1]
    meta = json.loads(last)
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
        "processor": platform.processor(),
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


# ---------------------------------------------------------------------------
# Phase 6A.7 runtime counter parsing & conservation validator
# ---------------------------------------------------------------------------

def extract_runtime_counters_json(stdout: str, stderr: str) -> Optional[Dict[str, object]]:
    """Extract the `RUNTIME_COUNTERS_JSON {...}` payload from stderr or stdout."""
    for stream in (stderr, stdout):
        for raw in reversed(stream.splitlines()):
            s = raw.strip()
            if s.startswith(COUNTERS_PREFIX):
                return json.loads(s[len(COUNTERS_PREFIX):].strip())
    return None


def extract_mir_stats_json(stdout: str, stderr: str) -> Optional[Dict[str, object]]:
    for stream in (stderr, stdout):
        for raw in reversed(stream.splitlines()):
            s = raw.strip()
            if s.startswith(MIR_STATS_PREFIX):
                return json.loads(s[len(MIR_STATS_PREFIX):].strip())
    return None


def normalize_phase6a7_counters(raw: Mapping[str, object]) -> Dict[str, object]:
    """Normalize and retain the complete Phase 6A.7 counter vector (scalars + pause arrays)."""
    out: Dict[str, object] = {}
    for k in PHASE6A7_SCALAR_COUNTER_KEYS:
        val = raw.get(k, 0)
        out[k] = int(val) if isinstance(val, (int, float)) else 0
    for k in PHASE6A7_ARRAY_COUNTER_KEYS:
        val = raw.get(k, [])
        if isinstance(val, list):
            out[k] = [int(x) for x in val if isinstance(x, (int, float))]
        else:
            out[k] = []

    # Derived helper metrics for Phase 6D cost model & Phase 6C analysis
    alloc = int(out["allocation_count"])
    dealloc = int(out["arc_deallocations"])
    gc_n = int(out["gc_collects"])
    out["static_residual"] = alloc - dealloc
    out["sscc_s_new_entry_mean"] = (
        round(int(out["sscc_s_new_entry_sum"]) / gc_n, 3) if gc_n > 0 else 0.0
    )
    out["sscc_s_old_entry_mean"] = (
        round(int(out["sscc_s_old_entry_sum"]) / gc_n, 3) if gc_n > 0 else 0.0
    )
    out["sscc_s_new_exit_mean"] = (
        round(int(out["sscc_s_new_exit_sum"]) / gc_n, 3) if gc_n > 0 else 0.0
    )
    out["sscc_s_old_exit_mean"] = (
        round(int(out["sscc_s_old_exit_sum"]) / gc_n, 3) if gc_n > 0 else 0.0
    )
    bar_tot = int(out["sscc_barriers_total"])
    bar_elim = int(out["sscc_barriers_eliminated_total"])
    out["sscc_static_elision_ratio"] = round(bar_elim / bar_tot, 6) if bar_tot > 0 else 0.0
    return out


def validate_phase6a7_counter_invariants(
    counters: Mapping[str, object],
    *,
    is_sscc: bool,
    max_static_residual: int = 32,
) -> List[str]:
    """Check mathematical conservation identities guaranteed by Phase 6A.7 runtime.rs."""
    errs: List[str] = []

    def _i(key: str) -> int:
        return int(counters.get(key, 0))

    # 1. D_nz split
    if _i("arc_decref_nonzero") != _i("decref_nonzero_cycle_capable") + _i("decref_nonzero_acyclic"):
        errs.append("D_nz mismatch: arc_decref_nonzero != cycle_capable + acyclic")

    # 2. SSCC zero-purple invariant vs BR exact purple accounting
    if is_sscc:
        if _i("purple_enqueued") != 0 or _i("purple_already_buffered") != 0:
            errs.append(
                f"SSCC purple invariant violated: enq={_i('purple_enqueued')}, "
                f"already={_i('purple_already_buffered')}"
            )
    else:
        if _i("decref_nonzero_cycle_capable") != _i("purple_enqueued") + _i("purple_already_buffered"):
            errs.append("BR P_enq mismatch: decref_nonzero_cycle_capable != purple_enqueued + already_buffered")
        if _i("phase2b_nodes_visited") != 0 or _i("phase2b_edges_visited") != 0:
            errs.append("BR phase2b must be 0")

    # 3. Per-phase W_scan conservation
    if _i("total_nodes_visited") != (
        _i("phase1_nodes_visited") + _i("phase2_nodes_visited") + _i("phase2b_nodes_visited")
    ):
        errs.append("V_scan mismatch: total_nodes_visited != phase1 + phase2 + phase2b")
    if _i("total_edges_visited") != (
        _i("phase1_edges_visited") + _i("phase2_edges_visited") + _i("phase2b_edges_visited")
    ):
        errs.append("E_scan mismatch: total_edges_visited != phase1 + phase2 + phase2b")
    if _i("gc_cycles_reclaimed") != _i("phase3_white_nodes"):
        errs.append("Phase 3 mismatch: gc_cycles_reclaimed != phase3_white_nodes")

    # 4. Mid-run vs. exit-cleanup conservation
    for total_k, mid_k, exit_k in (
        ("gc_collects", "gc_midrun_collects", "gc_exit_cleanup_collects"),
        ("sscc_minor_collects", "gc_midrun_minor_collects", "gc_exit_cleanup_minor_collects"),
        ("sscc_major_collects", "gc_midrun_major_collects", "gc_exit_cleanup_major_collects"),
        ("gc_time_ns", "gc_midrun_time_ns", "gc_exit_cleanup_time_ns"),
        ("total_nodes_visited", "gc_midrun_nodes_visited", "gc_exit_cleanup_nodes_visited"),
        ("total_edges_visited", "gc_midrun_edges_visited", "gc_exit_cleanup_edges_visited"),
        ("gc_cycles_reclaimed", "gc_midrun_cycles_reclaimed", "gc_exit_cleanup_cycles_reclaimed"),
        ("gc_reclaimed_bytes", "gc_midrun_reclaimed_bytes", "gc_exit_cleanup_reclaimed_bytes"),
    ):
        if _i(total_k) != _i(mid_k) + _i(exit_k):
            errs.append(f"Mid-run/exit split mismatch for {total_k}: {_i(total_k)} != {_i(mid_k)} + {_i(exit_k)}")

    if _i("gc_max_pause_ns") != max(_i("gc_midrun_max_pause_ns"), _i("gc_exit_cleanup_max_pause_ns")):
        errs.append("gc_max_pause_ns != max(midrun_max, exit_max)")

    # 5. Pause sample array lengths & quantile monotonicity
    all_p = counters.get("gc_pause_ns_samples", [])
    mid_p = counters.get("gc_midrun_pause_ns_samples", [])
    ext_p = counters.get("gc_exit_cleanup_pause_ns_samples", [])
    if isinstance(all_p, list) and len(all_p) != _i("gc_collects"):
        errs.append(f"gc_pause_ns_samples len {len(all_p)} != gc_collects {_i('gc_collects')}")
    if isinstance(mid_p, list) and len(mid_p) != _i("gc_midrun_collects"):
        errs.append("gc_midrun_pause_ns_samples len != gc_midrun_collects")
    if isinstance(ext_p, list) and len(ext_p) != _i("gc_exit_cleanup_collects"):
        errs.append("gc_exit_cleanup_pause_ns_samples len != gc_exit_cleanup_collects")

    if not (
        _i("gc_pause_p50_ns") <= _i("gc_pause_p95_ns") <= _i("gc_pause_p99_ns") <= _i("gc_max_pause_ns")
    ):
        errs.append("Non-monotonic pause quantiles")

    # 6. Allocation conservation bound
    residual = _i("allocation_count") - _i("arc_deallocations")
    if residual < 0 or residual > max_static_residual:
        errs.append(f"static_residual={residual} out of [0, {max_static_residual}]")

    return errs


# ---------------------------------------------------------------------------
# Building & running single processes (Windows & Linux)
# ---------------------------------------------------------------------------

def detect_thinlto_runtime(talqor_bin: Path) -> Tuple[bool, Optional[Path]]:
    """Detect ThinLTO runtime bitcode/archive matching run_awfy.py / run_calibration.py."""
    explicit = os.environ.get("TALQOR_RT_THINLTO", "")
    if explicit:
        p = Path(explicit)
        manifest = p.with_name(f"{p.stem}.manifest.json")
        if p.is_file() and (manifest.is_file() or p.suffix == ".bc"):
            return True, p.resolve()

    exe_dir = talqor_bin.parent
    manifest_candidates = (
        exe_dir / "talqor_rt_thinlto.lib",
        exe_dir / "libtalqor_rt_thinlto.a",
        exe_dir.parent / "lib" / "talqor_rt_thinlto.lib",
        exe_dir.parent / "lib" / "libtalqor_rt_thinlto.a",
    )
    for cand in manifest_candidates:
        manifest = cand.with_name(f"{cand.stem}.manifest.json")
        if cand.is_file() and manifest.is_file():
            return True, cand.resolve()

    bc_candidates = (
        exe_dir / "talqor_rt.bc",
        exe_dir / "libtalqor_rt.bc",
        exe_dir.parent / "lib" / "talqor_rt.bc",
        exe_dir.parent / "lib" / "libtalqor_rt.bc",
    )
    for cand in bc_candidates:
        if cand.is_file():
            return True, cand.resolve()
    return False, None


BuildCacheKey = Tuple[str, str, str, bool]  # (family, app_id, lane_id, counters)
BuildCacheEntry = Tuple[Path, float, int, Optional[Dict[str, object]], bool]


def plan_unique_builds(
    work_items: Sequence[Tuple[WorkloadCase, Sequence[LaneSpec]]],
    *,
    with_counters: bool,
) -> Tuple[List[Tuple[BuildCacheKey, WorkloadCase, LaneSpec, bool]], int]:
    """Deduplicate all required (family, app_id, lane_id, counters) builds upfront.

    Returns (unique_jobs, redundant_builds_eliminated).
    """
    seen: Dict[BuildCacheKey, Tuple[WorkloadCase, LaneSpec, bool]] = {}
    ordered: List[Tuple[BuildCacheKey, WorkloadCase, LaneSpec, bool]] = []
    total_requested = 0
    for case, lanes in work_items:
        active = [ln for ln in lanes if not (ln.lang == "cpp" and case.cpp_source is None)]
        for ln in active:
            k_timed: BuildCacheKey = (case.family, case.app_id, ln.lane_id, False)
            total_requested += 1
            if k_timed not in seen:
                seen[k_timed] = (case, ln, False)
                ordered.append((k_timed, case, ln, False))
            if with_counters and ln.lang == "talqor":
                k_cnt: BuildCacheKey = (case.family, case.app_id, ln.lane_id, True)
                total_requested += 1
                if k_cnt not in seen:
                    seen[k_cnt] = (case, ln, True)
                    ordered.append((k_cnt, case, ln, True))
    return ordered, total_requested - len(ordered)


def build_benchmark_binary(
    case: WorkloadCase,
    lane: LaneSpec,
    *,
    plat: str,
    build_dir: Path,
    talqor_bin: Path,
    clang_bin: Path,
    env: Mapping[str, str],
    counters: bool,
    timeout_sec: float,
    llvm_opt: str = "O2",
    use_thinlto: bool = True,
    warm_build: bool = False,
) -> BuildCacheEntry:
    build_dir.mkdir(parents=True, exist_ok=True)
    ext = ".exe" if plat == "windows" else ""
    suffix = "_counters" if counters else ""
    safe_app = re.sub(r"[^A-Za-z0-9_]+", "_", f"{case.family}_{case.app_id}")
    exe = build_dir / f"{safe_app}_{lane.lane_id}{suffix}{ext}"

    if warm_build and exe.is_file() and exe.stat().st_size > 0:
        return exe, 0.0, int(exe.stat().st_size), None, bool(use_thinlto and lane.lang == "talqor" and lane.backend == "llvm")

    thinlto_used = False
    if lane.lang == "cpp":
        if counters:
            raise ValueError("C++17 lane does not support --runtime-counters-json")
        if case.cpp_source is None or not case.cpp_source.is_file():
            raise RuntimeError(f"No C++17 source available for {case.case_id}")
        cmd = [
            str(clang_bin),
            "-O2",
            "-flto",
            "-fuse-ld=lld",
            "-std=c++17",
            "-Wall",
            "-Wextra",
            "-Werror",
            str(case.cpp_source),
            "-o",
            str(exe),
        ]
        t0 = time.perf_counter()
        cp = subprocess.run(
            cmd,
            cwd=str(case.cwd),
            env=dict(env),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_sec,
            check=False,
        )
        elapsed = time.perf_counter() - t0
    else:
        def _make_talqor_cmd(thinlto: bool) -> List[str]:
            c = [
                str(talqor_bin),
                "build",
                str(case.tq_source),
                f"--backend={lane.backend}",
                f"--cycle-collector={lane.cycle_collector}",
                "-O2",
            ]
            if lane.backend == "llvm":
                c.append(f"--llvm-opt={llvm_opt}")
                if thinlto:
                    c.append("--thinlto")
            c.extend([*lane.extra_build_flags, "-o", str(exe)])
            if counters:
                c.append("--runtime-counters-json")
            else:
                # Strict timing binary guard: never pass counter/mir-stats flags into timed builds!
                spci.assert_uninstrumented_cmd(c, label=f"timed build {case.case_id}/{lane.lane_id}")
            return c

        want_thinlto = bool(use_thinlto and lane.backend == "llvm")
        cmd = _make_talqor_cmd(want_thinlto)
        t0 = time.perf_counter()
        cp = subprocess.run(
            cmd,
            cwd=str(case.cwd),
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
            # Clean fallback matching run_calibration.py / run_scale.py when ThinLTO bitcode is absent.
            fallback_cmd = _make_talqor_cmd(False)
            cp2 = subprocess.run(
                fallback_cmd,
                cwd=str(case.cwd),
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
                cmd = fallback_cmd
                thinlto_used = False
        elapsed = time.perf_counter() - t0

    if cp.returncode != 0:
        raise RuntimeError(
            f"Build failed for {case.case_id}/{lane.lane_id} (rc={cp.returncode}):\n"
            f"CMD: {' '.join(cmd)}\nSTDOUT:\n{cp.stdout}\nSTDERR:\n{cp.stderr}"
        )
    mir_stats = extract_mir_stats_json(cp.stdout, cp.stderr) if not counters else None
    return exe, round(elapsed, 4), int(exe.stat().st_size), mir_stats, thinlto_used


def parse_workload_stdout(
    case: WorkloadCase, stdout: str, expected_samples: int
) -> Dict[str, object]:
    """Parse `PHASE_US` or `SAMPLE_US`, `CHECKSUM`, `STATS`, and `RESULT verified=true`."""
    verified = False
    checksum: Optional[int] = None
    stats_line: Optional[List[int]] = None
    phases: List[Tuple[float, float, float, float]] = []
    sample_us_list: List[float] = []

    for raw in stdout.splitlines():
        line = raw.strip()
        if not line:
            continue
        m_p = PHASE_RE.match(line)
        if m_p:
            phases.append(
                (float(m_p.group(1)), float(m_p.group(2)), float(m_p.group(3)), float(m_p.group(4)))
            )
            continue
        m_s = SAMPLE_RE.match(line)
        if m_s:
            sample_us_list.append(float(m_s.group(1)))
            continue
        m_st = STATS_RE.match(line)
        if m_st:
            stats_line = [int(tok) for tok in m_st.group(1).split()]
            continue
        m_chk = CHECKSUM_RE.match(line)
        if m_chk:
            checksum = int(m_chk.group(1))
            continue
        if RESULT_VERIFIED_RE.match(line):
            verified = True

    if not verified:
        raise RuntimeError(f"{case.case_id} did not emit RESULT verified=true:\n{stdout}")

    if case.output_kind == "phase_us":
        if len(phases) < expected_samples:
            raise RuntimeError(
                f"{case.case_id} emitted {len(phases)} PHASE_US rows, expected >= {expected_samples}:\n{stdout}"
            )
        # Take the last `expected_samples` measured rows (matches benchmark convention).
        measured = phases[-expected_samples:]
        totals_ms = [p[3] / 1000.0 for p in measured]
        total_ms = float(statistics.median(totals_ms))
        return {
            "total_ms": total_ms,
            "build_us": float(statistics.median([p[0] for p in measured])),
            "work_us": float(statistics.median([p[1] for p in measured])),
            "drop_us": float(statistics.median([p[2] for p in measured])),
            "total_us": float(statistics.median([p[3] for p in measured])),
            "checksum": checksum,
            "stats": stats_line,
        }

    if len(sample_us_list) < expected_samples:
        raise RuntimeError(
            f"{case.case_id} emitted {len(sample_us_list)} SAMPLE_US rows, expected >= {expected_samples}:\n{stdout}"
        )
    measured_us = sample_us_list[-expected_samples:]
    med_us = float(statistics.median(measured_us))
    return {
        "total_ms": med_us / 1000.0,
        "build_us": 0.0,
        "work_us": med_us,
        "drop_us": 0.0,
        "total_us": med_us,
        "checksum": checksum,
        "stats": stats_line,
    }


def run_single_pinned_process(
    exe: Path,
    case: WorkloadCase,
    *,
    plat: str,
    samples: int,
    warmup: int,
    extra_args: Sequence[str],
    env: Mapping[str, str],
    timeout_sec: float,
    expect_counters: bool,
    win_cpu_mask: Optional[int],
    linux_cpu_id: Optional[int],
    linux_rss_wrapper: Optional[Path],
) -> Dict[str, object]:
    target_cmd = [str(exe), str(samples), str(warmup), *extra_args]
    if not expect_counters:
        spci.assert_uninstrumented_cmd(target_cmd, label=f"timed run {case.case_id}/{exe.name}")

    peak_rss_kb: Optional[int] = None
    rss_source = "unavailable"
    at_wrapper_floor = False
    wrapper_vmhwm_kb = -1
    affinity_verified = True

    if plat == "windows" and _win_proc is not None:
        res = _win_proc.run_process(
            target_cmd,
            cwd=case.cwd,
            env=env,
            timeout_sec=timeout_sec,
            label=f"run {exe.name}",
            cpu_affinity_mask=win_cpu_mask,
            measure_job_rss=False,
        )
        if res.returncode != 0:
            raise RuntimeError(
                f"Run failed (rc={res.returncode}) for {' '.join(target_cmd)}:\n"
                f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
            )
        stdout, stderr = res.stdout, res.stderr
        if res.peak_rss_bytes is not None:
            peak_rss_kb = int(round(res.peak_rss_bytes / 1024.0))
            rss_source = "win32_peak_working_set"
        affinity_verified = bool(res.affinity_verified)
    elif plat == "linux" and linux_rss_wrapper is not None:
        with tempfile.TemporaryDirectory(prefix="talqor_6c_rss_") as meta_dir:
            meta_path = Path(meta_dir) / "meta.json"
            cmd = [str(linux_rss_wrapper), "--meta-file", str(meta_path)]
            if linux_cpu_id is not None:
                cmd.extend(["--core", str(linux_cpu_id)])
            cmd.extend(["--", *target_cmd])
            cp = subprocess.run(
                cmd,
                cwd=str(case.cwd),
                env=dict(env),
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=timeout_sec,
                check=False,
            )
            if not meta_path.is_file():
                raise RuntimeError(
                    f"measure_rss_exec produced no metadata for {exe.name} (rc={cp.returncode}):\n{cp.stderr}"
                )
            rss_meta = json.loads(meta_path.read_text(encoding="utf-8"))
            rc = int(rss_meta.get("exit_code", cp.returncode))
            if rc != 0:
                raise RuntimeError(
                    f"Run failed (rc={rc}) for {' '.join(target_cmd)}:\n"
                    f"STDOUT:\n{cp.stdout}\nSTDERR:\n{cp.stderr}"
                )
            stdout, stderr = cp.stdout, cp.stderr
            peak_rss_kb = int(rss_meta.get("ru_maxrss_kb", -1))
            at_wrapper_floor = bool(rss_meta.get("at_wrapper_floor", False))
            wrapper_vmhwm_kb = int(rss_meta.get("wrapper_vmhwm_kb", -1))
            rss_source = "measure_rss_exec"
    else:
        cmd = (
            ["taskset", "-c", str(linux_cpu_id), *target_cmd]
            if (plat == "linux" and linux_cpu_id is not None and shutil.which("taskset"))
            else target_cmd
        )
        cp = subprocess.run(
            cmd,
            cwd=str(case.cwd),
            env=dict(env),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_sec,
            check=False,
        )
        if cp.returncode != 0:
            raise RuntimeError(
                f"Run failed (rc={cp.returncode}) for {' '.join(cmd)}:\n"
                f"STDOUT:\n{cp.stdout}\nSTDERR:\n{cp.stderr}"
            )
        stdout, stderr = cp.stdout, cp.stderr
        rss_source = "none"

    parsed = parse_workload_stdout(case, stdout, samples)
    counters_norm: Optional[Dict[str, object]] = None
    if expect_counters:
        raw_cnt = extract_runtime_counters_json(stdout, stderr)
        if raw_cnt is None:
            raise RuntimeError(
                f"Expected RUNTIME_COUNTERS_JSON from {exe.name}:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
            )
        counters_norm = normalize_phase6a7_counters(raw_cnt)

    return {
        **parsed,
        "peak_rss_kb": peak_rss_kb,
        "rss_source": rss_source,
        "at_wrapper_floor": at_wrapper_floor,
        "wrapper_vmhwm_kb": wrapper_vmhwm_kb,
        "affinity_verified": affinity_verified,
        "counters": counters_norm,
    }


# ---------------------------------------------------------------------------
# Case execution: alternating paired n=30 timing + separate counters
# ---------------------------------------------------------------------------

def run_workload_case_n30(
    case: WorkloadCase,
    lanes: Sequence[LaneSpec],
    *,
    plat: str,
    repeats: int,
    allow_underpowered: bool,
    bootstrap_resamples: int,
    bootstrap_seed: int,
    with_counters: bool,
    build_dir: Path,
    talqor_bin: Path,
    clang_bin: Path,
    env: Mapping[str, str],
    timeout_sec: float,
    win_cpu_mask: Optional[int],
    linux_cpu_id: Optional[int],
    linux_rss_wrapper: Optional[Path],
    binary_cache: Optional[Mapping[BuildCacheKey, BuildCacheEntry]] = None,
    llvm_opt: str = "O2",
    use_thinlto: bool = True,
) -> Dict[str, object]:
    active_lanes = [
        ln for ln in lanes if not (ln.lang == "cpp" and case.cpp_source is None)
    ]
    if len(active_lanes) < 2:
        raise RuntimeError(f"{case.case_id}: need >= 2 active lanes for paired execution")

    # 1. Resolve pre-built uninstrumented timing binaries (zero redundant rebuilds across grid cases).
    timed_bins: Dict[str, Tuple[Path, float, int]] = {}
    for ln in active_lanes:
        ckey: BuildCacheKey = (case.family, case.app_id, ln.lane_id, False)
        if binary_cache is not None and ckey in binary_cache:
            exe, bsec, bsize, _, _ = binary_cache[ckey]
        else:
            exe, bsec, bsize, _, _ = build_benchmark_binary(
                case,
                ln,
                plat=plat,
                build_dir=build_dir,
                talqor_bin=talqor_bin,
                clang_bin=clang_bin,
                env=env,
                counters=False,
                timeout_sec=timeout_sec,
                llvm_opt=llvm_opt,
                use_thinlto=use_thinlto,
            )
        timed_bins[ln.lane_id] = (exe, bsec, bsize)

    # 2. Execute deterministic counterbalanced alternating paired schedule (n independent OS processes).
    lane_ids = [ln.lane_id for ln in active_lanes]
    schedule = spci.build_paired_schedule(
        lane_ids,
        repeats,
        order="counterbalanced",
        min_pairs=DEFAULT_REPEATS,
        allow_underpowered=allow_underpowered,
    )

    raw_ms: Dict[str, List[float]] = {lid: [] for lid in lane_ids}
    raw_phases: Dict[str, List[Dict[str, float]]] = {lid: [] for lid in lane_ids}
    raw_rss_kb: Dict[str, List[int]] = {lid: [] for lid in lane_ids}
    floor_hits: Dict[str, int] = {lid: 0 for lid in lane_ids}
    affinity_ok: Dict[str, bool] = {lid: True for lid in lane_ids}
    ref_checksum: Optional[int] = None
    ref_stats: Optional[List[int]] = None
    parity_errors: List[str] = []

    for slot in schedule:
        exe, _, _ = timed_bins[slot.config_id]
        res = run_single_pinned_process(
            exe,
            case,
            plat=plat,
            samples=case.timed_samples_per_proc,
            warmup=case.timed_warmup_per_proc,
            extra_args=case.run_args_timed,
            env=env,
            timeout_sec=timeout_sec,
            expect_counters=False,
            win_cpu_mask=win_cpu_mask,
            linux_cpu_id=linux_cpu_id,
            linux_rss_wrapper=linux_rss_wrapper,
        )
        raw_ms[slot.config_id].append(float(res["total_ms"]))
        raw_phases[slot.config_id].append(
            {
                "build_us": round(float(res["build_us"]), 3),
                "work_us": round(float(res["work_us"]), 3),
                "drop_us": round(float(res["drop_us"]), 3),
                "total_us": round(float(res["total_us"]), 3),
            }
        )
        if res["peak_rss_kb"] is not None and int(res["peak_rss_kb"]) > 0:
            raw_rss_kb[slot.config_id].append(int(res["peak_rss_kb"]))
        if res["at_wrapper_floor"]:
            floor_hits[slot.config_id] += 1
        affinity_ok[slot.config_id] = affinity_ok[slot.config_id] and bool(res["affinity_verified"])

        chk = res["checksum"]
        if chk is not None:
            if ref_checksum is None:
                ref_checksum = int(chk)
            elif int(chk) != ref_checksum:
                parity_errors.append(
                    f"CHECKSUM mismatch on {slot.config_id} pair={slot.pair_index}: {chk} != {ref_checksum}"
                )
        st = res["stats"]
        if st is not None:
            if ref_stats is None:
                ref_stats = list(st)
            elif list(st) != ref_stats:
                parity_errors.append(
                    f"STATS mismatch on {slot.config_id} pair={slot.pair_index}: {st} != {ref_stats}"
                )

    # 3. Summarize per-lane distributions and pairwise comparisons (10k BCa + exact log-t 95% CI).
    lane_summaries: Dict[str, Dict[str, object]] = {}
    for lid in lane_ids:
        desc = spci.describe_samples(raw_ms[lid])
        mean_v = float(desc["mean"])
        sd_v = float(desc["stdev"])
        rss_vals = raw_rss_kb[lid]
        _, bsec, bsize = timed_bins[lid]
        lane_summaries[lid] = {
            "n": desc["n"],
            "geomean_ms": desc["geomean"],
            "median_ms": desc["median"],
            "mean_ms": desc["mean"],
            "stdev_ms": desc["stdev"],
            "cv_pct": round((100.0 * sd_v / mean_v) if mean_v > 0 else 0.0, 2),
            "min_ms": desc["min"],
            "max_ms": desc["max"],
            "iqr_ms": desc["iqr"],
            "samples_ms": desc["samples"],
            "phase_samples_us": raw_phases[lid],
            "peak_rss_kb_median": int(statistics.median(rss_vals)) if rss_vals else None,
            "peak_rss_kb_max": max(rss_vals) if rss_vals else None,
            "peak_rss_kb_samples": rss_vals,
            "rss_at_wrapper_floor_count": floor_hits[lid],
            "affinity_verified": affinity_ok[lid],
            "build_sec": bsec,
            "binary_bytes": bsize,
        }

    # Deterministic per-case bootstrap seed derived from base seed + case_id.
    case_seed = (
        bootstrap_seed
        + int(hashlib.sha256(case.case_id.encode("utf-8")).hexdigest()[:8], 16)
    ) & 0x7FFF_FFFF

    paired_comparisons: Dict[str, Dict[str, object]] = {}
    baseline_candidates = [b for b in ("br_adaptive", "br_fixed", "cpp_clang_o2_lto") if b in lane_ids]
    for base_id in baseline_candidates:
        for cand_id in lane_ids:
            if cand_id == base_id:
                continue
            key = f"{cand_id}_over_{base_id}"
            paired_comparisons[key] = spci.summarize_paired_comparison(
                raw_ms[base_id],
                raw_ms[cand_id],
                baseline_name=base_id,
                candidate_name=cand_id,
                unit="ms",
                resamples=bootstrap_resamples,
                seed=case_seed,
                min_pairs=DEFAULT_REPEATS,
                allow_underpowered=allow_underpowered,
                instrumented_baseline=False,
                instrumented_candidate=False,
            )

    # 4. Separate unmixed `--runtime-counters-json` pass for Talqor lanes.
    counters_by_lane: Dict[str, Dict[str, object]] = {}
    counter_errors: List[str] = []
    if with_counters:
        ref_alloc_tuple: Optional[Tuple[int, int]] = None
        ref_reclaimed: Optional[int] = None
        for ln in active_lanes:
            if ln.lang != "talqor":
                continue
            ckey_cnt: BuildCacheKey = (case.family, case.app_id, ln.lane_id, True)
            if binary_cache is not None and ckey_cnt in binary_cache:
                cnt_exe, _, _, _, _ = binary_cache[ckey_cnt]
            else:
                cnt_exe, _, _, _, _ = build_benchmark_binary(
                    case,
                    ln,
                    plat=plat,
                    build_dir=build_dir,
                    talqor_bin=talqor_bin,
                    clang_bin=clang_bin,
                    env=env,
                    counters=True,
                    timeout_sec=timeout_sec,
                    llvm_opt=llvm_opt,
                    use_thinlto=use_thinlto,
                )
            cres = run_single_pinned_process(
                cnt_exe,
                case,
                plat=plat,
                samples=1,
                warmup=0,
                extra_args=case.run_args_counters,
                env=env,
                timeout_sec=timeout_sec,
                expect_counters=True,
                win_cpu_mask=win_cpu_mask,
                linux_cpu_id=linux_cpu_id,
                linux_rss_wrapper=linux_rss_wrapper,
            )
            cdict = cres["counters"]
            assert isinstance(cdict, dict)
            inv_errs = validate_phase6a7_counter_invariants(
                cdict,
                is_sscc=ln.is_sscc,
                max_static_residual=case.max_static_residual,
            )
            for err in inv_errs:
                counter_errors.append(f"{ln.lane_id}: {err}")
            cur_alloc = (int(cdict["allocation_count"]), int(cdict["arc_deallocations"]))
            cur_recl = int(cdict["gc_cycles_reclaimed"])
            if ref_alloc_tuple is None:
                ref_alloc_tuple = cur_alloc
                ref_reclaimed = cur_recl
            else:
                if cur_alloc != ref_alloc_tuple:
                    counter_errors.append(
                        f"{ln.lane_id}: alloc/dealloc mismatch {cur_alloc} != {ref_alloc_tuple}"
                    )
                if case.strict_cycles_reclaimed_parity and ref_reclaimed is not None and cur_recl != ref_reclaimed:
                    counter_errors.append(
                        f"{ln.lane_id}: gc_cycles_reclaimed mismatch {cur_recl} != {ref_reclaimed}"
                    )
            counters_by_lane[ln.lane_id] = cdict

    return {
        "family": case.family,
        "app_id": case.app_id,
        "case_id": case.case_id,
        "label": case.label,
        "params": dict(case.param_meta),
        "repeats": repeats,
        "schedule_order": "counterbalanced",
        "checksum": ref_checksum,
        "stats": ref_stats,
        "parity_ok": len(parity_errors) == 0,
        "parity_errors": parity_errors,
        "lanes": lane_summaries,
        "paired_comparisons": paired_comparisons,
        "counters": counters_by_lane,
        "counters_ok": len(counter_errors) == 0,
        "counter_errors": counter_errors,
    }


# ---------------------------------------------------------------------------
# Report rendering (Markdown summary with consistent geomean & ratio columns)
# ---------------------------------------------------------------------------

def render_markdown_report(report: Mapping[str, object]) -> str:
    host = report["host"]
    assert isinstance(host, Mapping)
    lines: List[str] = [
        f"# Phase 6C Dual-Microarchitecture Paired n={report['repeats']} Benchmark Report",
        "",
        f"- **Generated (UTC)**: `{report['generated_utc']}`",
        f"- **Schema**: `{report['schema_version']}`",
        f"- **Platform**: `{host.get('platform_mode')}` (`{host.get('cpu_model') or host.get('processor')}`, pinned CPU `{host.get('pinned_cpu')}`)",
        f"- **Repeats / CI**: `n = {report['repeats']}` independent alternating OS processes per lane; 10,000-resample BCa + exact paired log-t 95% CI; instrumentation strictly separated.",
        "",
        "## Paired Timing Summary (Geometric Mean ms & Paired Geometric Mean Ratio `SSCC / BR-Adaptive`)",
        "",
        "| Family | Workload | BR-Adaptive GM (ms) | SSCC GM (ms) | Ratio `SSCC/BR-Ad` (GM) | 95% BCa CI | 95% Log-t CI | BR-Ad RSS (MB) | SSCC RSS (MB) | Parity |",
        "|---|---|---:|---:|---:|---|---|---:|---:|---|",
    ]
    for row in report["cases"]:  # type: ignore[index]
        lanes = row["lanes"]
        br = lanes.get("br_adaptive")
        ss = lanes.get("sscc")
        cmp_d = row["paired_comparisons"].get("sscc_over_br_adaptive")
        br_gm = f"{float(br['geomean_ms']):.3f}" if br else "N/A"
        ss_gm = f"{float(ss['geomean_ms']):.3f}" if ss else "N/A"
        if cmp_d:
            pr = cmp_d["paired_ratio_cand_over_base"]
            rat = f"{float(pr['geomean']):.3f}x"
            bca = f"[{float(pr['ci95_bootstrap_bca'][0]):.3f}, {float(pr['ci95_bootstrap_bca'][1]):.3f}]"
            lgt = f"[{float(pr['ci95_log_t'][0]):.3f}, {float(pr['ci95_log_t'][1]):.3f}]"
        else:
            rat = bca = lgt = "N/A"
        br_rss = f"{int(br['peak_rss_kb_median']) / 1024.0:.2f}" if (br and br.get("peak_rss_kb_median")) else "N/A"
        ss_rss = f"{int(ss['peak_rss_kb_median']) / 1024.0:.2f}" if (ss and ss.get("peak_rss_kb_median")) else "N/A"
        ok = "PASS" if (row["parity_ok"] and row["counters_ok"]) else "FAIL"
        lines.append(
            f"| {row['family']} | `{row['label']}` | {br_gm} | {ss_gm} | {rat} | {bca} | {lgt} | {br_rss} | {ss_rss} | {ok} |"
        )
    lines.append("")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Built-in analytical self-test (zero compiler / CPU load)
# ---------------------------------------------------------------------------

def run_self_test() -> None:
    # 1. Verify all 4 workload registries load cleanly and cover Scale 6 + ir_opt + 8 external apps + AWFY.
    reg_full = build_workload_registry(quick=False)
    reg_quick = build_workload_registry(quick=True)
    assert len(reg_full["scale"]) == 6, f"Expected 6 scale benchmarks, got {len(reg_full['scale'])}"
    assert len(reg_full["ir_opt"]) >= 1, "Expected ir_opt_engine workload"
    assert len(reg_full["external"]) >= 8, (
        f"Expected >= 8 external workload cases across 8 apps, got {len(reg_full['external'])}"
    )
    ext_apps = {c.app_id for c in reg_full["external"]}
    expected_ext = {"quad_edge", "health", "mst", "perimeter", "splay", "tsp", "sat", "pagerank"}
    assert expected_ext.issubset(ext_apps), f"Missing external apps: {expected_ext - ext_apps}"
    # Guard against BUG 1C regression: quad_edge extra_verify_args must only appear on counter runs.
    qe_cases = [c for c in reg_full["external"] if c.app_id == "quad_edge"]
    assert qe_cases and all(len(c.run_args_timed) < len(c.run_args_counters) for c in qe_cases), (
        "quad_edge extra_verify_args leaked into run_args_timed"
    )
    assert len(reg_full["awfy"]) == len(AWFY_KEY_ARC_SLUGS), f"AWFY mismatch: {len(reg_full['awfy'])}"
    assert all(len(v) > 0 for v in reg_quick.values()), "Quick registry must cover all 4 families"

    # 1b. Verify upfront cross-case binary deduplication eliminates all 117 redundant builds.
    full_work = [
        (case, [ALL_LANES[lid] for lid in DEFAULT_LANES_BY_FAMILY[fam]])
        for fam in ALL_FAMILIES
        for case in reg_full[fam]
    ]
    unique_jobs, redundant_saved = plan_unique_builds(full_work, with_counters=True)
    assert len(unique_jobs) == 177, f"Expected 177 unique builds, got {len(unique_jobs)}"
    assert redundant_saved == 117, f"Expected 117 redundant builds eliminated, got {redundant_saved}"
    assert len({k for k, _, _, _ in unique_jobs}) == len(unique_jobs)

    # 1c. Verify ThinLTO runtime auto-detection (both .lib+.manifest.json and .bc forms).
    with tempfile.TemporaryDirectory(prefix="talqor_thinlto_test_") as td:
        td_path = Path(td)
        fake_bin = td_path / "talqor"
        fake_bin.write_text("", encoding="utf-8")
        old_env = os.environ.pop("TALQOR_RT_THINLTO", None)
        try:
            ok0, _ = detect_thinlto_runtime(fake_bin)
            assert ok0 is False
            (td_path / "libtalqor_rt.bc").write_bytes(b"BC")
            ok_bc, p_bc = detect_thinlto_runtime(fake_bin)
            assert ok_bc is True and p_bc is not None and p_bc.name == "libtalqor_rt.bc"
            (td_path / "libtalqor_rt.bc").unlink()
            (td_path / "talqor_rt_thinlto.lib").write_bytes(b"LIB")
            (td_path / "talqor_rt_thinlto.manifest.json").write_text("{}", encoding="utf-8")
            ok_lib, p_lib = detect_thinlto_runtime(fake_bin)
            assert ok_lib is True and p_lib is not None and p_lib.name == "talqor_rt_thinlto.lib"
        finally:
            if old_env is not None:
                os.environ["TALQOR_RT_THINLTO"] = old_env

    # 1d. Verify SAMPLE_RE parses both `SAMPLE_US 67.093` and AWFY `SAMPLE_US= 67.093`.
    assert SAMPLE_RE.match("SAMPLE_US 67.093") is not None
    m_awfy = SAMPLE_RE.match("SAMPLE_US= 67.093")
    assert m_awfy is not None and float(m_awfy.group(1)) == 67.093

    # 2. Verify strict uninstrumented command guard rejects counter flags.
    try:
        spci.assert_uninstrumented_cmd(["talqor", "build", "foo.tq", "--runtime-counters-json"])
        raise AssertionError("Expected ValueError for --runtime-counters-json in timed cmd")
    except ValueError:
        pass

    # 3. Verify n=30 counterbalanced paired schedule across 4 and 5 lanes.
    for lanes in (["br_adaptive", "sscc"], ["cpp_clang_o2_lto", "br_fixed", "br_adaptive", "sscc", "sscc_fvs"]):
        sched = spci.build_paired_schedule(lanes, 30, order="counterbalanced", min_pairs=30)
        assert len(sched) == 30 * len(lanes)
        counts = {lid: sum(1 for s in sched if s.config_id == lid) for lid in lanes}
        assert all(c == 30 for c in counts.values()), counts
        # Verify Latin rotation across consecutive pairs.
        first_positions = [sched[p * len(lanes)].config_id for p in range(len(lanes))]
        assert set(first_positions) == set(lanes), first_positions

    # 4. Verify 10,000-resample BCa + exact log-t 95% CI on synthetic n=30 paired dataset.
    rng = spci.random.Random(12345)
    base_30 = [100.0 * math.exp(rng.gauss(0.0, 0.04)) for _ in range(30)]
    cand_30 = [b * 0.72 * math.exp(rng.gauss(0.0, 0.02)) for b in base_30]
    cmp_res = spci.summarize_paired_comparison(
        base_30,
        cand_30,
        baseline_name="br_adaptive",
        candidate_name="sscc",
        unit="ms",
        resamples=DEFAULT_BOOTSTRAP_RESAMPLES,
        seed=DEFAULT_BOOTSTRAP_SEED,
        min_pairs=30,
    )
    pr = cmp_res["paired_ratio_cand_over_base"]
    assert isinstance(pr, dict)
    gm = float(pr["geomean"])
    t_lo, t_hi = pr["ci95_log_t"]  # type: ignore[misc]
    bca_lo, bca_hi = pr["ci95_bootstrap_bca"]  # type: ignore[misc]
    assert 0.68 < gm < 0.76, f"Unexpected geomean {gm}"
    assert t_lo < gm < t_hi, (t_lo, gm, t_hi)
    assert bca_lo < gm < bca_hi, (bca_lo, gm, bca_hi)
    assert len(cmp_res["baseline"]["samples"]) == 30  # type: ignore[index]
    assert len(cmp_res["candidate"]["samples"]) == 30  # type: ignore[index]

    # 5. Verify Phase 6A.7 counter normalization & conservation validator (valid + tampered).
    mock_sscc = {
        "allocation_count": 5000,
        "allocation_bytes": 320000,
        "arc_retain_calls": 4000,
        "arc_release_calls": 9000,
        "arc_deallocations": 5000,
        "arc_decref_nonzero": 4000,
        "decref_nonzero_cycle_capable": 3000,
        "decref_nonzero_acyclic": 1000,
        "purple_enqueued": 0,
        "purple_already_buffered": 0,
        "purple_unbuffered_on_free": 0,
        "sscc_barriers_emitted": 10,
        "sscc_barriers_eliminated_diffscc": 5,
        "sscc_barriers_eliminated_fresh": 15,
        "sscc_barriers_eliminated_unique": 10,
        "sscc_barriers_eliminated_leaf": 60,
        "sscc_barriers_eliminated_total": 90,
        "sscc_barriers_total": 100,
        "sscc_dyn_barriers_executed": 2500,
        "sscc_witnesses_inserted": 1200,
        "sscc_witness_inserted": 1200,
        "sscc_witness_already_set": 1300,
        "sscc_witness_acyclic_skipped": 0,
        "witness_checks": 2500,
        "witness_insertions": 1200,
        "witness_retained": 200,
        "sscc_s_new_peak": 1200,
        "sscc_s_old_peak": 200,
        "live_cycle_capable_peak": 2000,
        "sscc_s_new_entry_sum": 1200,
        "sscc_s_old_entry_sum": 200,
        "sscc_s_new_exit_sum": 0,
        "sscc_s_old_exit_sum": 200,
        "sscc_witness_promotions": 200,
        "sscc_witness_acyclic_discards": 100,
        "sscc_witness_compressed_discards": 0,
        "sscc_witness_removed_from_old": 0,
        "sscc_fvs_sccs_replaced": 0,
        "sscc_fvs_witnesses_saved": 0,
        "sscc_witness_unbuffered_on_arc_free": 50,
        "sscc_witness_unbuffered_on_white_free": 10,
        "sscc_witness_maint_ops": 360,
        "total_nodes_visited": 3000,
        "total_edges_visited": 6000,
        "repeated_node_visits": 200,
        "max_scan_nodes": 1000,
        "phase1_nodes_visited": 1200,
        "phase1_edges_visited": 2400,
        "phase2_nodes_visited": 900,
        "phase2_edges_visited": 1800,
        "phase2b_nodes_visited": 900,
        "phase2b_edges_visited": 1800,
        "phase3_white_nodes": 300,
        "phase3_external_releases": 40,
        "gc_collects": 2,
        "sscc_minor_collects": 1,
        "sscc_major_collects": 1,
        "gc_cycles_reclaimed": 300,
        "gc_reclaimed_bytes": 19200,
        "gc_time_ns": 1500000,
        "gc_max_pause_ns": 900000,
        "gc_pause_p50_ns": 600000,
        "gc_pause_p95_ns": 900000,
        "gc_pause_p99_ns": 900000,
        "gc_midrun_pause_p50_ns": 600000,
        "gc_midrun_pause_p95_ns": 600000,
        "gc_midrun_pause_p99_ns": 600000,
        "gc_exit_cleanup_pause_p50_ns": 900000,
        "gc_exit_cleanup_pause_p95_ns": 900000,
        "gc_exit_cleanup_pause_p99_ns": 900000,
        "gc_midrun_collects": 1,
        "gc_midrun_minor_collects": 1,
        "gc_midrun_major_collects": 0,
        "gc_midrun_time_ns": 600000,
        "gc_midrun_max_pause_ns": 600000,
        "gc_midrun_nodes_visited": 1000,
        "gc_midrun_edges_visited": 2000,
        "gc_midrun_cycles_reclaimed": 100,
        "gc_midrun_reclaimed_bytes": 6400,
        "gc_exit_cleanup_collects": 1,
        "gc_exit_cleanup_minor_collects": 0,
        "gc_exit_cleanup_major_collects": 1,
        "gc_exit_cleanup_time_ns": 900000,
        "gc_exit_cleanup_max_pause_ns": 900000,
        "gc_exit_cleanup_nodes_visited": 2000,
        "gc_exit_cleanup_edges_visited": 4000,
        "gc_exit_cleanup_cycles_reclaimed": 200,
        "gc_exit_cleanup_reclaimed_bytes": 12800,
        "gc_pause_ns_samples": [600000, 900000],
        "gc_midrun_pause_ns_samples": [600000],
        "gc_exit_cleanup_pause_ns_samples": [900000],
    }
    norm = normalize_phase6a7_counters(mock_sscc)
    errs = validate_phase6a7_counter_invariants(norm, is_sscc=True)
    assert not errs, f"Valid mock SSCC counters failed validation: {errs}"
    assert norm["sscc_static_elision_ratio"] == 0.9

    bad = dict(norm)
    bad["purple_enqueued"] = 1
    bad["gc_midrun_time_ns"] = 1
    bad_errs = validate_phase6a7_counter_invariants(bad, is_sscc=True)
    assert len(bad_errs) >= 2, f"Expected >=2 errors on tampered counters, got {bad_errs}"

    # 6. Verify Markdown rendering consistency (non-empty, non-zero ratios).
    mock_report = {
        "schema_version": SCHEMA_VERSION,
        "generated_utc": "2026-12-20T00:00:00Z",
        "repeats": 30,
        "host": probe_host_metadata(resolve_platform("auto"), DEFAULT_WINDOWS_CPU),
        "cases": [
            {
                "family": "external",
                "app_id": "health",
                "case_id": "ext:health:5_600_19950301",
                "label": "health(5,600)",
                "parity_ok": True,
                "counters_ok": True,
                "lanes": {
                    "br_adaptive": {"geomean_ms": cmp_res["baseline"]["geomean"], "peak_rss_kb_median": 12288},
                    "sscc": {"geomean_ms": cmp_res["candidate"]["geomean"], "peak_rss_kb_median": 11264},
                },
                "paired_comparisons": {"sscc_over_br_adaptive": cmp_res},
            }
        ],
    }
    md = render_markdown_report(mock_report)
    assert "Ratio `SSCC/BR-Ad` (GM)" in md and "0.000" not in md

    print(
        f"SELF_TEST_OK (families=4, scale={len(reg_full['scale'])}, "
        f"ir_opt={len(reg_full['ir_opt'])}, external_cases={len(reg_full['external'])}/"
        f"{len(ext_apps)}apps, awfy={len(reg_full['awfy'])}, n30_bca_t_ci=PASS, counters_6a7=PASS)"
    )


# ---------------------------------------------------------------------------
# CLI entrypoint
# ---------------------------------------------------------------------------

def parse_args(argv: Optional[Sequence[str]] = None) -> argparse.Namespace:
    p = argparse.ArgumentParser(
        description="Phase 6C Dual-Microarchitecture n=30 Paired Benchmark Orchestrator."
    )
    p.add_argument(
        "--platform",
        choices=("auto", "windows", "linux"),
        default="auto",
        help="Target host platform (default: auto).",
    )
    p.add_argument(
        "--families",
        default=",".join(ALL_FAMILIES),
        help=f"Comma-separated families from {','.join(ALL_FAMILIES)} (default: all 4).",
    )
    p.add_argument(
        "--apps",
        default="",
        help="Optional comma-separated filter on app_id / case_id substring.",
    )
    p.add_argument(
        "--lanes",
        default="",
        help=f"Optional comma-separated lane override from {','.join(ALL_LANES.keys())}.",
    )
    p.add_argument(
        "--repeats",
        type=int,
        default=DEFAULT_REPEATS,
        help=f"Independent paired OS processes per lane (default: {DEFAULT_REPEATS}).",
    )
    p.add_argument(
        "--quick",
        action="store_true",
        help="Use quick problem sizes (for smoke runs; combine with --repeats 3 --allow-underpowered).",
    )
    p.add_argument(
        "--allow-underpowered",
        action="store_true",
        help="Allow --repeats < 30 for quick smoke verification.",
    )
    p.add_argument(
        "--no-counters",
        action="store_true",
        help="Skip separate --runtime-counters-json diagnostic pass.",
    )
    p.add_argument(
        "--cpu",
        type=int,
        default=None,
        help=(
            f"Explicit logical CPU to pin (default: {DEFAULT_WINDOWS_CPU} on Windows Raptor Lake, "
            f"{DEFAULT_LINUX_CPU} on Linux Xeon 8470Q)."
        ),
    )
    p.add_argument(
        "--core-profile",
        choices=("explicit", "e_core", "p_core", "none"),
        default="explicit",
        help="Windows core pinning profile (default: explicit -> CPU 18).",
    )
    p.add_argument(
        "--bootstrap-resamples",
        type=int,
        default=DEFAULT_BOOTSTRAP_RESAMPLES,
        help=f"Bootstrap resamples for BCa/percentile 95%% CI (default: {DEFAULT_BOOTSTRAP_RESAMPLES}).",
    )
    p.add_argument(
        "--bootstrap-seed",
        type=int,
        default=DEFAULT_BOOTSTRAP_SEED,
        help=f"Deterministic bootstrap PRNG seed (default: {DEFAULT_BOOTSTRAP_SEED}).",
    )
    p.add_argument(
        "--talqor-bin",
        default="",
        help="Path to talqor compiler binary (default: target/release/talqor[.exe]).",
    )
    p.add_argument(
        "--clang-bin",
        default="",
        help="Path to clang++ compiler binary for C++17 reference lanes.",
    )
    p.add_argument(
        "--vcvars",
        default=str(DEFAULT_WINDOWS_VCVARS),
        help="Path to Windows MSVC vcvars64.bat.",
    )
    p.add_argument(
        "--rss-wrapper-bin",
        default="",
        help="Optional prebuilt Linux measure_rss_exec binary.",
    )
    p.add_argument(
        "--no-rss-wrapper",
        action="store_true",
        help="Disable Linux measure_rss_exec wrapper (fallback to taskset).",
    )
    p.add_argument(
        "--build-dir",
        default=str(DEFAULT_BUILD_DIR),
        help="Output directory for compiled binaries.",
    )
    p.add_argument(
        "--build-workers",
        type=int,
        default=4,
        help="Parallel workers for upfront deduplicated AOT builds (default: 4; completed before timing).",
    )
    p.add_argument(
        "--llvm-opt",
        choices=("O2", "O3"),
        default="O2",
        help="LLVM optimization level matching run_calibration.py (default: O2).",
    )
    p.add_argument(
        "--no-thinlto",
        action="store_true",
        help="Disable auto-detected --thinlto on Talqor LLVM lanes.",
    )
    p.add_argument(
        "--warm-build",
        action="store_true",
        help="Reuse existing compiled binaries in --build-dir instead of recompiling.",
    )
    p.add_argument(
        "--checkpoint-file",
        default="",
        help="Optional JSONL checkpoint file flushed after each completed case (enables resume).",
    )
    p.add_argument(
        "--out-dir",
        default=str(DEFAULT_RESULTS_DIR),
        help="Output directory for JSON and Markdown reports.",
    )
    p.add_argument(
        "--tag",
        default="latest",
        help="Output filename tag (writes phase6c_n30_<platform>_<tag>.{json,md}).",
    )
    p.add_argument(
        "--timeout",
        type=float,
        default=600.0,
        help="Per-process timeout in seconds (default: 600).",
    )
    p.add_argument(
        "--self-test",
        action="store_true",
        help="Run built-in unit self-test and exit.",
    )
    return p.parse_args(argv)


def main(argv: Optional[Sequence[str]] = None) -> int:
    args = parse_args(argv)
    if args.self_test:
        run_self_test()
        return 0

    plat = resolve_platform(args.platform)
    if args.repeats < DEFAULT_REPEATS and not args.allow_underpowered:
        raise SystemExit(
            f"Refusing --repeats={args.repeats} < {DEFAULT_REPEATS} without --allow-underpowered"
        )

    talqor_bin = Path(args.talqor_bin) if args.talqor_bin else default_talqor_bin(plat)
    if not talqor_bin.is_file():
        raise SystemExit(f"Talqor binary not found: {talqor_bin}")
    clang_bin = Path(args.clang_bin) if args.clang_bin else default_clang_bin(plat)
    build_dir = Path(args.build_dir)
    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    # Environment & CPU pinning
    if plat == "windows":
        env = load_windows_msvc_llvm_env(Path(args.vcvars), clang_bin.parent)
        cpu_id = args.cpu if args.cpu is not None else DEFAULT_WINDOWS_CPU
        if args.core_profile == "none":
            cpu_sel = spci.select_pinned_core(core_profile="none")
            win_mask = None
        else:
            cpu_sel = spci.select_pinned_core(
                core_profile=args.core_profile,
                explicit_cpu=cpu_id if args.core_profile == "explicit" else None,
            )
            win_mask = cpu_sel.get("mask")
            if cpu_sel.get("cpu_index") is not None:
                cpu_id = int(cpu_sel["cpu_index"])
        linux_cpu = None
        linux_rss_wrapper = None
        rss_self_test_meta: Dict[str, object] = {}
    else:
        env = dict(os.environ)
        cpu_id = args.cpu if args.cpu is not None else DEFAULT_LINUX_CPU
        cpu_sel = {"profile": "linux_pinned", "cpu_index": cpu_id}
        win_mask = None
        linux_cpu = cpu_id
        if args.no_rss_wrapper:
            linux_rss_wrapper = None
            rss_self_test_meta = {}
        else:
            prebuilt = Path(args.rss_wrapper_bin) if args.rss_wrapper_bin else None
            linux_rss_wrapper, rss_self_test_meta = build_linux_rss_wrapper(
                build_dir, env, prebuilt_bin=prebuilt
            )

    reg = build_workload_registry(quick=args.quick)
    selected_families = [f.strip() for f in args.families.split(",") if f.strip()]
    for fam in selected_families:
        if fam not in ALL_FAMILIES:
            raise SystemExit(f"Unknown family {fam!r}; expected subset of {ALL_FAMILIES}")
    app_filters = [x.strip().lower() for x in args.apps.split(",") if x.strip()]
    lane_override = [x.strip() for x in args.lanes.split(",") if x.strip()]
    for lid in lane_override:
        if lid not in ALL_LANES:
            raise SystemExit(f"Unknown lane {lid!r}; expected subset of {tuple(ALL_LANES.keys())}")

    thinlto_found, thinlto_path = detect_thinlto_runtime(talqor_bin)
    use_thinlto = (not args.no_thinlto) and thinlto_found

    # Collect all selected work items first so all unique binaries are built & quiesced
    # upfront in parallel BEFORE any pinned timed process executes.
    work_items: List[Tuple[str, WorkloadCase, List[LaneSpec]]] = []
    for fam in selected_families:
        lane_ids = lane_override if lane_override else list(DEFAULT_LANES_BY_FAMILY[fam])
        lanes = [ALL_LANES[lid] for lid in lane_ids]
        for case in reg[fam]:
            if app_filters and not any(
                flt in case.app_id.lower() or flt in case.case_id.lower() for flt in app_filters
            ):
                continue
            work_items.append((fam, case, lanes))

    unique_jobs, redundant_saved = plan_unique_builds(
        [(case, lanes) for _, case, lanes in work_items],
        with_counters=not args.no_counters,
    )
    build_workers = max(1, min(int(args.build_workers), len(unique_jobs) or 1))
    print(
        f"[phase6c-n30] upfront build: {len(unique_jobs)} unique binaries "
        f"({redundant_saved} redundant skipped, workers={build_workers}, "
        f"llvm_opt={args.llvm_opt}, thinlto={use_thinlto})",
        flush=True,
    )
    t_build0 = time.perf_counter()
    binary_cache: Dict[BuildCacheKey, BuildCacheEntry] = {}

    def _compile_job(job: Tuple[BuildCacheKey, WorkloadCase, LaneSpec, bool]) -> Tuple[BuildCacheKey, BuildCacheEntry]:
        ckey, case, ln, is_cnt = job
        entry = build_benchmark_binary(
            case,
            ln,
            plat=plat,
            build_dir=build_dir / case.family,
            talqor_bin=talqor_bin,
            clang_bin=clang_bin,
            env=env,
            counters=is_cnt,
            timeout_sec=args.timeout,
            llvm_opt=args.llvm_opt,
            use_thinlto=use_thinlto,
            warm_build=args.warm_build,
        )
        return ckey, entry

    if build_workers == 1:
        for job in unique_jobs:
            ckey, entry = _compile_job(job)
            binary_cache[ckey] = entry
    else:
        with ThreadPoolExecutor(max_workers=build_workers) as pool:
            for ckey, entry in pool.map(_compile_job, unique_jobs):
                binary_cache[ckey] = entry

    total_build_wall_sec = round(time.perf_counter() - t_build0, 3)
    thinlto_active_any = any(entry[4] for entry in binary_cache.values())
    print(
        f"[phase6c-n30] upfront build complete in {total_build_wall_sec:.1f}s "
        f"(thinlto_active={thinlto_active_any}); starting pinned sequential timing...",
        flush=True,
    )
    if unique_jobs:
        time.sleep(0.25)  # Quiesce compiler worker threads before pinned timing starts.

    all_case_results: List[Dict[str, object]] = []
    suite_pairs_by_family: Dict[str, Dict[str, Tuple[List[float], List[float]]]] = {}
    ckpt_path = Path(args.checkpoint_file) if args.checkpoint_file else None
    ckpt_done: Dict[str, Dict[str, object]] = {}
    if ckpt_path is not None and ckpt_path.is_file():
        for raw_ln in ckpt_path.read_text(encoding="utf-8").splitlines():
            s_ln = raw_ln.strip()
            if s_ln:
                rec = json.loads(s_ln)
                if isinstance(rec, dict) and "case_id" in rec:
                    ckpt_done[str(rec["case_id"])] = rec

    for fam, case, lanes in work_items:
        lane_ids = [ln.lane_id for ln in lanes]
        if case.case_id in ckpt_done:
            print(f"[phase6c-n30] {case.case_id} (resumed from checkpoint)", flush=True)
            row = ckpt_done[case.case_id]
        else:
            print(
                f"[phase6c-n30] {case.case_id} (n={args.repeats}, lanes={','.join(lane_ids)})",
                flush=True,
            )
            row = run_workload_case_n30(
                case,
                lanes,
                plat=plat,
                repeats=args.repeats,
                allow_underpowered=args.allow_underpowered,
                bootstrap_resamples=args.bootstrap_resamples,
                bootstrap_seed=args.bootstrap_seed,
                with_counters=not args.no_counters,
                build_dir=build_dir / fam,
                talqor_bin=talqor_bin,
                clang_bin=clang_bin,
                env=env,
                timeout_sec=args.timeout,
                win_cpu_mask=win_mask if isinstance(win_mask, int) else None,
                linux_cpu_id=linux_cpu,
                linux_rss_wrapper=linux_rss_wrapper,
                binary_cache=binary_cache,
                llvm_opt=args.llvm_opt,
                use_thinlto=use_thinlto,
            )
            if ckpt_path is not None:
                ckpt_path.parent.mkdir(parents=True, exist_ok=True)
                with ckpt_path.open("a", encoding="utf-8", newline="\n") as cf:
                    cf.write(json.dumps(row) + "\n")
        all_case_results.append(row)
        if "br_adaptive" in row["lanes"] and "sscc" in row["lanes"]:
            suite_pairs_by_family.setdefault(fam, {})[case.case_id] = (
                [float(x) for x in row["lanes"]["br_adaptive"]["samples_ms"]],
                [float(x) for x in row["lanes"]["sscc"]["samples_ms"]],
            )

    cpu_sel_final = spci.sample_post_sibling_idle(cpu_sel) if plat == "windows" else cpu_sel
    suite_geomeans: Dict[str, object] = {}
    all_pairs_flat: Dict[str, Tuple[List[float], List[float]]] = {}
    for fam, pairs in suite_pairs_by_family.items():
        if pairs:
            suite_geomeans[fam] = spci.aggregate_suite_geomean_paired(
                pairs, resamples=args.bootstrap_resamples, seed=args.bootstrap_seed
            )
            all_pairs_flat.update(pairs)
    if all_pairs_flat:
        suite_geomeans["overall_sscc_over_br_adaptive"] = spci.aggregate_suite_geomean_paired(
            all_pairs_flat, resamples=args.bootstrap_resamples, seed=args.bootstrap_seed
        )

    all_ok = all(r["parity_ok"] and r["counters_ok"] for r in all_case_results)
    report: Dict[str, object] = {
        "schema_version": SCHEMA_VERSION,
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "repeats": args.repeats,
        "quick": bool(args.quick),
        "bootstrap_resamples": args.bootstrap_resamples,
        "bootstrap_seed": args.bootstrap_seed,
        "host": probe_host_metadata(plat, cpu_id),
        "cpu_selection": cpu_sel_final,
        "rss_wrapper_self_test": rss_self_test_meta,
        "talqor_bin": str(talqor_bin),
        "clang_bin": str(clang_bin),
        "build_summary": {
            "unique_builds": len(unique_jobs),
            "redundant_builds_skipped": redundant_saved,
            "build_workers": build_workers,
            "total_build_wall_sec": total_build_wall_sec,
            "llvm_opt": args.llvm_opt,
            "thinlto_runtime_detected": thinlto_found,
            "thinlto_runtime_path": str(thinlto_path) if thinlto_path is not None else None,
            "thinlto_requested": use_thinlto,
            "thinlto_active": thinlto_active_any,
        },
        "all_ok": all_ok,
        "suite_geomeans_sscc_over_br_adaptive": suite_geomeans,
        "cases": all_case_results,
    }

    stem = f"phase6c_n30_{plat}_{args.tag}"
    json_path = out_dir / f"{stem}.json"
    md_path = out_dir / f"{stem}.md"
    json_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    md_path.write_text(render_markdown_report(report) + "\n", encoding="utf-8", newline="\n")
    print(f"[phase6c-n30] wrote {json_path} & {md_path} (cases={len(all_case_results)}, all_ok={all_ok})")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
