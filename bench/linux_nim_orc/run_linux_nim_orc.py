#!/usr/bin/env python3
"""Standalone Linux same-machine Nim ORC vs Talqor same-paradigm benchmark runner.

CRITICAL SCIENTIFIC INTEGRITY REDLINE (R12):
  - All timings are measured on the same physical CPU host inside WSL2 Linux.
  - Results are written ONLY to `bench/linux_nim_orc/results/linux_nim_orc_latest.{json,md}`
    as a standalone cross-platform same-paradigm comparison table.
  - NEVER merge or rank Linux timings alongside the Windows 15-runtime AWFY table!

Strict Semantic & Lifecycle Parity:
  - Identical object-graph topology: strong cyclic `ref object` in Nim vs `class` in Talqor.
  - Primary Nim baseline (`nim_orc_clang`, `nim_orc_gcc`) uses default `--mm:orc` WITHOUT
    manual unchecked `{.acyclic.}` pragmas.
  - Optional secondary column (`nim_orc_manual_acyclic`) applies `{.acyclic.}` ONLY to
    genuinely acyclic recursive types (`Storage`, `List`, `Towers`, `AcyclicBTree`,
    `AcyclicLList`, `AcyclicRBTree`, and the separate `ScratchNode` type in
    `CyclicMixedGraph`) to quantify unchecked programmer annotation vs Talqor's
    machine-checked automatic `LowVerifier` barrier elision.
  - Explicit reclamation endpoint parity: every timed episode invokes `GC_fullCollect()`
    in Nim ORC and `gc_collect()` in Talqor before stopping the monotonic clock.
  - Uninstrumented paired multi-process timings (`n >= 10` independent OS processes per
    lane, pinned via `taskset -c <core>`, interleaved counterbalanced rotation) are
    strictly separated from `--runtime-counters-json` diagnostic runs and Nim C-codegen
    `rememberCycle` audits.
"""
from __future__ import annotations

import argparse
import json
import math
import os
import random
import re
import shutil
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

THIS_DIR = Path(__file__).resolve().parent
REPO_ROOT = THIS_DIR.parent.parent
NIM_DIR = THIS_DIR / "nim"
TALQOR_DIR = THIS_DIR / "talqor"
RESULTS_DIR = THIS_DIR / "results"
RSS_WRAPPER_SRC = THIS_DIR / "measure_rss_exec.c"
RSS_WRAPPER_MAX_FLOOR_KB = 2560
DEFAULT_BUILD_ROOT = Path.home() / ".cache" / "talqor_linux_nim_orc_build"
DEFAULT_TALQOR_BIN = Path.home() / ".cache" / "talqor_linux_target" / "release" / "talqor"

SAMPLE_RE = re.compile(r"^SAMPLE_US=\s*([0-9eE+\-.]+)\s*$")
PHASE_RE = re.compile(
    r"^PHASE_US\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s*$"
)
RESULT_RE = re.compile(r"^RESULT\s+.*checksum=\s*(-?\d+)\s+verified=true\s*$")
RSS_RE = re.compile(r"Maximum resident set size \(kbytes\):\s*(\d+)")


@dataclass(frozen=True)
class WorkloadSpec:
    name: str
    slug: str
    category: str  # "awfy_acyclic" | "awfy_cyclic" | "scale_acyclic" | "scale_cyclic" | "scale_adversarial"
    samples: int
    warmup: int
    p1: int
    p2: int
    expected_checksum: Optional[int]
    supports_manual_acyclic: bool = False
    is_phase_bench: bool = False


WORKLOADS: Tuple[WorkloadSpec, ...] = (
    # AWFY object-graph workloads (acyclic & cyclic)
    WorkloadSpec("Storage", "storage", "awfy_acyclic", 3, 1, 50, 1, 5461, True, False),
    WorkloadSpec("List", "list", "awfy_acyclic", 3, 1, 300, 1, 10, True, False),
    WorkloadSpec("Towers", "towers", "awfy_acyclic", 3, 1, 50, 1, 8191, True, False),
    WorkloadSpec("Havlak", "havlak", "awfy_cyclic", 1, 1, 1, 1, 160505213, False, False),
    WorkloadSpec("Richards", "richards", "awfy_cyclic", 3, 1, 20, 1, 2324609297, False, False),
    WorkloadSpec("DeltaBlue", "deltablue", "awfy_cyclic", 3, 1, 5, 1200, 1, False, False),
    # Scale acyclic recursive mutable structures
    WorkloadSpec("AcyclicBTree", "acyclic_btree", "scale_acyclic", 3, 1, 65535, 4, 2147450880, True, True),
    WorkloadSpec("AcyclicLList", "acyclic_llist", "scale_acyclic", 3, 1, 100000, 4, 5000050000, True, True),
    WorkloadSpec("AcyclicRBTree", "acyclic_rbtree", "scale_acyclic", 3, 1, 50000, 2, 1250025000, True, True),
    # Scale cyclic mutable object graphs & adversarial churn
    WorkloadSpec("CyclicMixedGraph", "cyclic_mixed_graph", "scale_cyclic", 3, 1, 50000, 5, 112507500, True, True),
    WorkloadSpec("CyclicFigure8Split", "cyclic_figure8_split", "scale_cyclic", 3, 1, 10000, 3, 29997000, False, True),
    WorkloadSpec("AdversarialStoreHeavy", "adversarial_store_heavy", "scale_adversarial", 3, 1, 10000, 100, None, False, True),
)


@dataclass(frozen=True)
class LaneSpec:
    name: str
    lang: str  # "nim" | "talqor"
    label: str
    backend: str
    same_tier_llvm_clang: bool
    manual_acyclic: bool = False
    talqor_flags: Tuple[str, ...] = ()
    nim_cc: str = "gcc"
    nim_extra_flags: Tuple[str, ...] = ()


ALL_LANES: Tuple[LaneSpec, ...] = (
    LaneSpec(
        name="nim_orc_clang",
        lang="nim",
        label="Nim ORC (clang-18 -O3, no {.acyclic.})",
        backend="clang-18",
        same_tier_llvm_clang=True,
        nim_cc="clang",
    ),
    LaneSpec(
        name="nim_orc_gcc",
        lang="nim",
        label="Nim ORC (gcc -O3, no {.acyclic.})",
        backend="gcc",
        same_tier_llvm_clang=False,
        nim_cc="gcc",
    ),
    LaneSpec(
        name="nim_orc_manual_acyclic",
        lang="nim",
        label="Nim ORC (clang-18 -O3, UNCHECKED {.acyclic.})",
        backend="clang-18",
        same_tier_llvm_clang=True,
        manual_acyclic=True,
        nim_cc="clang",
        nim_extra_flags=("-d:manualAcyclic",),
    ),
    LaneSpec(
        name="talqor_llvm_sscc",
        lang="talqor",
        label="Talqor LLVM-18 -O2 SSCC (auto verified)",
        backend="llvm-18",
        same_tier_llvm_clang=True,
        talqor_flags=("--backend=llvm", "--llvm-opt=O2", "--cycle-collector=sscc"),
    ),
    LaneSpec(
        name="talqor_llvm_sscc_fvs",
        lang="talqor",
        label="Talqor LLVM-18 -O2 SSCC + DFS-FVS",
        backend="llvm-18",
        same_tier_llvm_clang=True,
        talqor_flags=("--backend=llvm", "--llvm-opt=O2", "--cycle-collector=sscc", "--sscc-compress-fvs"),
    ),
    LaneSpec(
        name="talqor_llvm_br_adaptive",
        lang="talqor",
        label="Talqor LLVM-18 -O2 br-adaptive",
        backend="llvm-18",
        same_tier_llvm_clang=True,
        talqor_flags=("--backend=llvm", "--llvm-opt=O2", "--cycle-collector=br-adaptive"),
    ),
    LaneSpec(
        name="talqor_clif_sscc",
        lang="talqor",
        label="Talqor Cranelift -O2 SSCC",
        backend="cranelift",
        same_tier_llvm_clang=False,
        talqor_flags=("--backend=cranelift", "--cycle-collector=sscc"),
    ),
)


# ---------------------------------------------------------------------------
# Pure-stdlib exact statistics (Student-t 95% CI + 10,000-resample BCa/pct CI)
# ---------------------------------------------------------------------------

def geomean(xs: Sequence[float]) -> float:
    vals = [x for x in xs if x > 0.0 and math.isfinite(x)]
    if not vals:
        return float("nan")
    return math.exp(sum(math.log(x) for x in vals) / len(vals))


def _betacf(a: float, b: float, x: float) -> float:
    max_iter = 200
    eps = 3.0e-12
    fpmin = 1.0e-30
    qab = a + b
    qap = a + 1.0
    qam = a - 1.0
    c = 1.0
    d = 1.0 - qab * x / qap
    if abs(d) < fpmin:
        d = fpmin
    d = 1.0 / d
    h = d
    for m in range(1, max_iter + 1):
        m2 = 2 * m
        aa = m * (b - m) * x / ((qam + m2) * (a + m2))
        d = 1.0 + aa * d
        if abs(d) < fpmin:
            d = fpmin
        c = 1.0 + aa / c
        if abs(c) < fpmin:
            c = fpmin
        d = 1.0 / d
        h *= d * c
        aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2))
        d = 1.0 + aa * d
        if abs(d) < fpmin:
            d = fpmin
        c = 1.0 + aa / c
        if abs(c) < fpmin:
            c = fpmin
        d = 1.0 / d
        delta = d * c
        h *= delta
        if abs(delta - 1.0) < eps:
            break
    return h


def _betainc(a: float, b: float, x: float) -> float:
    if x <= 0.0:
        return 0.0
    if x >= 1.0:
        return 1.0
    bt = math.exp(
        math.lgamma(a + b) - math.lgamma(a) - math.lgamma(b)
        + a * math.log(x) + b * math.log(1.0 - x)
    )
    if x < (a + 1.0) / (a + b + 2.0):
        return bt * _betacf(a, b, x) / a
    return 1.0 - bt * _betacf(b, a, 1.0 - x) / b


def t_crit_95(df: int) -> float:
    if df <= 0:
        return float("nan")
    lo, hi = 0.0, 20.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        x = df / (df + mid * mid)
        two_tail = _betainc(0.5 * df, 0.5, x)
        if two_tail > 0.05:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def _norm_cdf(z: float) -> float:
    return 0.5 * (1.0 + math.erf(z / math.sqrt(2.0)))


def _norm_ppf(p: float) -> float:
    # Bisection over erfinv via _norm_cdf (exact to 1e-9, zero external deps).
    p = min(max(p, 1e-12), 1.0 - 1e-12)
    lo, hi = -8.0, 8.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if _norm_cdf(mid) < p:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def summarize_samples(xs: Sequence[float]) -> Dict[str, float]:
    vals = [float(x) for x in xs if math.isfinite(x) and x > 0.0]
    n = len(vals)
    if n == 0:
        return {"n": 0, "geomean": float("nan"), "median": float("nan"), "mean": float("nan"), "cv_pct": float("nan")}
    mean_v = statistics.fmean(vals)
    sd_v = statistics.stdev(vals) if n >= 2 else 0.0
    return {
        "n": n,
        "geomean": geomean(vals),
        "median": statistics.median(vals),
        "mean": mean_v,
        "sd": sd_v,
        "min": min(vals),
        "max": max(vals),
        "cv_pct": (100.0 * sd_v / mean_v) if mean_v > 0 else 0.0,
    }


def paired_ratio_stats(
    num_vals: Sequence[float],
    den_vals: Sequence[float],
    *,
    resamples: int = 10000,
    seed: int = 20261220,
) -> Dict[str, float]:
    """Paired statistics for ratio R_i = num_i / den_i (e.g., Nim / Talqor speedup)."""
    if len(num_vals) != len(den_vals) or len(num_vals) < 2:
        raise ValueError("Need equal-length paired vectors with n >= 2")
    n = len(num_vals)
    ratios = [a / b for a, b in zip(num_vals, den_vals)]
    logs = [math.log(r) for r in ratios]
    mean_log = statistics.fmean(logs)
    sd_log = statistics.stdev(logs)
    se_log = sd_log / math.sqrt(n)
    tc = t_crit_95(n - 1)
    t_lo = math.exp(mean_log - tc * se_log)
    t_hi = math.exp(mean_log + tc * se_log)

    rng = random.Random(seed)
    boot_means = sorted(
        sum(logs[rng.randrange(n)] for _ in range(n)) / n
        for _ in range(resamples)
    )
    pct_lo = math.exp(boot_means[int(0.025 * (resamples - 1))])
    pct_hi = math.exp(boot_means[int(0.975 * (resamples - 1))])

    # BCa bias correction & jackknife acceleration
    prop_lt = sum(1 for bm in boot_means if bm < mean_log) / resamples
    z0 = _norm_ppf(prop_lt) if 0.0 < prop_lt < 1.0 else 0.0
    total_log = sum(logs)
    jack = [(total_log - logs[i]) / (n - 1) for i in range(n)]
    j_mean = sum(jack) / n
    j_num = sum((j_mean - j) ** 3 for j in jack)
    j_den = sum((j_mean - j) ** 2 for j in jack)
    acc = j_num / (6.0 * (j_den ** 1.5)) if j_den > 0.0 else 0.0

    def _bca_q(z_alpha: float) -> float:
        denom = 1.0 - acc * (z0 + z_alpha)
        if abs(denom) < 1e-12:
            return 0.5
        return _norm_cdf(z0 + (z0 + z_alpha) / denom)

    q_lo = min(max(_bca_q(-1.959963984540054), 0.0), 1.0)
    q_hi = min(max(_bca_q(1.959963984540054), 0.0), 1.0)
    bca_lo = math.exp(boot_means[int(q_lo * (resamples - 1))])
    bca_hi = math.exp(boot_means[int(q_hi * (resamples - 1))])

    return {
        "n": n,
        "geomean_ratio": math.exp(mean_log),
        "median_ratio": statistics.median(ratios),
        "t_ci95_lo": t_lo,
        "t_ci95_hi": t_hi,
        "boot_pct_ci95_lo": pct_lo,
        "boot_pct_ci95_hi": pct_hi,
        "boot_bca_ci95_lo": bca_lo,
        "boot_bca_ci95_hi": bca_hi,
    }


# ---------------------------------------------------------------------------
# Environment probing & building
# ---------------------------------------------------------------------------

def run_cmd(cmd: Sequence[str], *, env: Optional[Mapping[str, str]] = None, cwd: Optional[Path] = None) -> subprocess.CompletedProcess[str]:
    cmd_list = list(cmd)
    if cmd_list and env is not None and not os.path.isabs(cmd_list[0]):
        resolved = shutil.which(cmd_list[0], path=env.get("PATH"))
        if resolved is not None:
            cmd_list[0] = resolved
    return subprocess.run(
        cmd_list,
        env=dict(env) if env is not None else None,
        cwd=str(cwd) if cwd is not None else None,
        text=True,
        capture_output=True,
        check=False,
    )


def probe_env(talqor_bin: Path, env: Mapping[str, str]) -> Dict[str, object]:
    cpu_model = ""
    if Path("/proc/cpuinfo").is_file():
        for line in Path("/proc/cpuinfo").read_text(encoding="utf-8", errors="replace").splitlines():
            if line.startswith("model name"):
                cpu_model = line.split(":", 1)[1].strip()
                break
    os_release = ""
    if Path("/etc/os-release").is_file():
        for line in Path("/etc/os-release").read_text(encoding="utf-8", errors="replace").splitlines():
            if line.startswith("PRETTY_NAME="):
                os_release = line.split("=", 1)[1].strip().strip('"')
                break
    # Anonymized kernel string (omits hostname via -srmo for double-blind compliance).
    uname = run_cmd(["uname", "-srmo"]).stdout.strip()
    versions: Dict[str, str] = {}
    for key, cmd in (
        ("nim", ["nim", "--version"]),
        ("gcc", ["gcc", "--version"]),
        ("clang", ["clang", "--version"]),
        ("rustc", ["rustc", "--version"]),
        ("python3", ["python3", "--version"]),
        ("talqor", [str(talqor_bin), "--version"]),
    ):
        try:
            cp = run_cmd(cmd, env=env)
            versions[key] = cp.stdout.splitlines()[0].strip() if cp.returncode == 0 and cp.stdout.splitlines() else f"UNAVAILABLE ({cp.returncode})"
        except FileNotFoundError:
            versions[key] = "UNAVAILABLE (not found)"
    siblings: Dict[str, str] = {}
    for cpu_idx in range(os.cpu_count() or 0):
        sib = Path(f"/sys/devices/system/cpu/cpu{cpu_idx}/topology/thread_siblings_list")
        if sib.is_file():
            siblings[f"cpu{cpu_idx}"] = sib.read_text(encoding="utf-8").strip()
    kernel_ver = run_cmd(["uname", "-r"]).stdout.strip().lower()
    plat = "Linux-WSL2" if "microsoft" in kernel_ver or "wsl" in kernel_ver else "Native-Linux"
    return {
        "platform": plat,
        "cpu_model": cpu_model,
        "logical_cpus": os.cpu_count(),
        "thread_siblings": siblings,
        "os_release": os_release,
        "uname": uname,
        "versions": versions,
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
    }


def sample_core_idle_pct(core: int, window_s: float = 0.5) -> Dict[str, float]:
    def _read(target: int) -> Tuple[int, int]:
        key = f"cpu{target} "
        for line in Path("/proc/stat").read_text(encoding="utf-8").splitlines():
            if line.startswith(key):
                parts = [int(x) for x in line.split()[1:]]
                idle = parts[3] + (parts[4] if len(parts) > 4 else 0)
                total = sum(parts)
                return idle, total
        return 0, 0

    i0, t0 = _read(core)
    time.sleep(window_s)
    i1, t1 = _read(core)
    dt = max(1, t1 - t0)
    di = max(0, i1 - i0)
    return {"idle_pct": 100.0 * di / dt, "busy_pct": 100.0 * (dt - di) / dt}


def build_nim_binary(
    wl: WorkloadSpec,
    lane: LaneSpec,
    build_root: Path,
    env: Mapping[str, str],
) -> Tuple[Path, float, int, Dict[str, int]]:
    out_dir = build_root / lane.name
    cache_dir = build_root / "nimcache" / f"{lane.name}_{wl.slug}"
    out_dir.mkdir(parents=True, exist_ok=True)
    cache_dir.mkdir(parents=True, exist_ok=True)
    bin_path = out_dir / wl.slug
    src_path = NIM_DIR / f"{wl.slug}.nim"
    cmd = [
        "nim", "c",
        "--mm:orc",
        "-d:release",
        "--opt:speed",
        f"--cc:{lane.nim_cc}",
        f"--nimcache:{cache_dir}",
        f"--path:{NIM_DIR}",
        "--hints:off",
        *lane.nim_extra_flags,
        f"-o:{bin_path}",
        str(src_path),
    ]
    t0 = time.monotonic()
    cp = run_cmd(cmd, env=env)
    compile_s = time.monotonic() - t0
    if cp.returncode != 0:
        raise RuntimeError(f"Nim build failed for {lane.name}/{wl.slug}:\n{cp.stdout}\n{cp.stderr}")
    # Audit generated C for cyclic RC tracking (`rememberCycle` / `nimDecRefIsLastCyclic`)
    c_audit = {"remember_cycle_refs": 0, "cyclic_decref_refs": 0}
    for c_file in cache_dir.glob(f"*{wl.slug}*.c"):
        txt = c_file.read_text(encoding="utf-8", errors="replace")
        c_audit["remember_cycle_refs"] += txt.count("rememberCycle")
        c_audit["cyclic_decref_refs"] += txt.count("nimDecRefIsLastCyclic")
    return bin_path, compile_s, bin_path.stat().st_size, c_audit


def build_talqor_binary(
    wl: WorkloadSpec,
    lane: LaneSpec,
    talqor_bin: Path,
    build_root: Path,
    env: Mapping[str, str],
    *,
    counters: bool = False,
) -> Tuple[Path, float, int]:
    suffix = "_counters" if counters else ""
    out_dir = build_root / f"{lane.name}{suffix}"
    out_dir.mkdir(parents=True, exist_ok=True)
    bin_path = out_dir / wl.slug
    src_path = TALQOR_DIR / f"{wl.slug}.tq"
    cmd = [str(talqor_bin), "build", *lane.talqor_flags]
    if counters:
        cmd.append("--runtime-counters-json")
    cmd.extend(["-o", str(bin_path), str(src_path)])
    t0 = time.monotonic()
    cp = run_cmd(cmd, env=env)
    compile_s = time.monotonic() - t0
    if cp.returncode != 0:
        raise RuntimeError(f"Talqor build failed for {lane.name}{suffix}/{wl.slug}:\n{cp.stdout}\n{cp.stderr}")
    return bin_path, compile_s, bin_path.stat().st_size


# ---------------------------------------------------------------------------
# Process execution & parsing
# ---------------------------------------------------------------------------

def _select_c_compiler(env: Mapping[str, str]) -> str:
    path_arg = env.get("PATH")
    for cc in ("clang", "cc", "gcc"):
        resolved = shutil.which(cc, path=path_arg)
        if resolved is not None:
            return resolved
    raise RuntimeError(
        "No C compiler (clang/cc/gcc) found in PATH to compile measure_rss_exec.c"
    )


def _run_rss_wrapper_self_test(wrapper_bin: Path, env: Mapping[str, str]) -> Dict[str, object]:
    """Verify measure_rss_exec reports < 2.5 MB RSS for a trivial child process."""
    cp = run_cmd([str(wrapper_bin), "--self-test"], env=env)
    stdout_line = cp.stdout.strip().splitlines()[-1] if cp.stdout.strip() else ""
    if cp.returncode != 0:
        raise RuntimeError(
            f"measure_rss_exec self-test failed (rc={cp.returncode}):\n"
            f"STDOUT:\n{cp.stdout}\nSTDERR:\n{cp.stderr}"
        )
    try:
        meta = json.loads(stdout_line)
    except json.JSONDecodeError as exc:
        raise RuntimeError(
            f"measure_rss_exec self-test emitted invalid JSON: {stdout_line!r}"
        ) from exc
    rss_kb = int(meta.get("ru_maxrss_kb", -1))
    if not (0 < rss_kb < RSS_WRAPPER_MAX_FLOOR_KB):
        raise RuntimeError(
            f"measure_rss_exec self-test RSS floor out of bounds: {rss_kb} KB "
            f"(expected 1..{RSS_WRAPPER_MAX_FLOOR_KB - 1} KB)"
        )
    return meta


def build_rss_wrapper(
    build_root: Path,
    env: Mapping[str, str],
    *,
    prebuilt_bin: Optional[Path] = None,
    verify_self_test: bool = True,
) -> Tuple[Path, Dict[str, object]]:
    """Build (or reuse) the low-footprint C99 `measure_rss_exec` helper binary."""
    if prebuilt_bin is not None:
        wrapper_bin = prebuilt_bin
        if not wrapper_bin.is_file():
            raise RuntimeError(f"--rss-wrapper-bin not found: {wrapper_bin}")
    else:
        if not RSS_WRAPPER_SRC.is_file():
            raise RuntimeError(f"Missing RSS wrapper source: {RSS_WRAPPER_SRC}")
        build_root.mkdir(parents=True, exist_ok=True)
        wrapper_bin = build_root / "measure_rss_exec"
        needs_build = (
            not wrapper_bin.is_file()
            or wrapper_bin.stat().st_mtime < RSS_WRAPPER_SRC.stat().st_mtime
        )
        if needs_build:
            cc = _select_c_compiler(env)
            cmd = [
                cc, "-std=c99", "-O2", "-Wall", "-Wextra", "-Wpedantic",
                "-o", str(wrapper_bin), str(RSS_WRAPPER_SRC),
            ]
            cp = run_cmd(cmd, env=env)
            if cp.returncode != 0:
                raise RuntimeError(
                    f"Failed to compile {RSS_WRAPPER_SRC} with {cc}:\n"
                    f"STDOUT:\n{cp.stdout}\nSTDERR:\n{cp.stderr}"
                )
    meta: Dict[str, object] = {}
    if verify_self_test:
        meta = _run_rss_wrapper_self_test(wrapper_bin, env)
    return wrapper_bin, meta


def run_timed_process(
    bin_path: Path,
    wl: WorkloadSpec,
    core: int,
    env: Mapping[str, str],
    *,
    rss_wrapper: Optional[Path] = None,
) -> Dict[str, object]:
    """Run one independent pinned process and capture exact child peak RSS.

    When `rss_wrapper` (`measure_rss_exec`) is supplied (default in `main()`),
    `fork() + execvp() + wait4()` runs inside a ~1.1 MB C99 helper rather than
    Python 3.12 (~20-22 MB), avoiding Linux's `fork()` `mm->hiwater_rss` floor.
    """
    target_args = [str(bin_path), str(wl.samples), str(wl.warmup), str(wl.p1), str(wl.p2)]
    rss_meta: Dict[str, object] = {}
    rss_source = "python_os_wait4_fallback"
    wall_ns: Optional[int] = None
    at_wrapper_floor = False
    wrapper_vmhwm_kb = -1

    with tempfile.TemporaryFile(mode="w+b") as out_f, tempfile.TemporaryFile(mode="w+b") as err_f:
        if rss_wrapper is not None:
            rss_source = "measure_rss_exec"
            with tempfile.TemporaryDirectory(prefix="talqor_rss_") as meta_dir:
                meta_path = Path(meta_dir) / "meta.json"
                cmd = [
                    str(rss_wrapper),
                    "--meta-file", str(meta_path),
                    "--core", str(core),
                    "--",
                    *target_args,
                ]
                proc = subprocess.run(
                    cmd,
                    env=dict(env),
                    stdout=out_f,
                    stderr=err_f,
                    check=False,
                )
                if not meta_path.is_file():
                    err_f.seek(0)
                    err_txt = err_f.read().decode("utf-8", errors="replace")
                    raise RuntimeError(
                        f"measure_rss_exec produced no metadata for {bin_path} "
                        f"(rc={proc.returncode}):\n{err_txt}"
                    )
                rss_meta = json.loads(meta_path.read_text(encoding="utf-8"))
                rc = int(rss_meta.get("exit_code", proc.returncode))
                peak_rss_kb = int(rss_meta.get("ru_maxrss_kb", -1))
                wall_ns = int(rss_meta["wall_ns"]) if "wall_ns" in rss_meta else None
                at_wrapper_floor = bool(rss_meta.get("at_wrapper_floor", False))
                wrapper_vmhwm_kb = int(rss_meta.get("wrapper_vmhwm_kb", -1))
        else:
            cmd = ["taskset", "-c", str(core), *target_args]
            proc = subprocess.Popen(
                cmd,
                env=dict(env),
                stdout=out_f,
                stderr=err_f,
            )
            _, status, rusage = os.wait4(proc.pid, 0)
            rc = os.waitstatus_to_exitcode(status)
            # On Linux, rusage.ru_maxrss is reported in kilobytes (same counter as `/usr/bin/time -v`).
            peak_rss_kb = int(rusage.ru_maxrss) if rusage.ru_maxrss > 0 else -1
        out_f.seek(0)
        err_f.seek(0)
        stdout_text = out_f.read().decode("utf-8", errors="replace")
        stderr_text = err_f.read().decode("utf-8", errors="replace")
    if rc != 0:
        raise RuntimeError(f"Run failed for {bin_path} on core {core}:\nSTDOUT:\n{stdout_text}\nSTDERR:\n{stderr_text}")
    samples_us: List[float] = []
    phases: List[Dict[str, float]] = []
    checksum: Optional[int] = None
    for line in stdout_text.splitlines():
        m_s = SAMPLE_RE.match(line.strip())
        if m_s:
            samples_us.append(float(m_s.group(1)))
            continue
        m_p = PHASE_RE.match(line.strip())
        if m_p:
            phases.append({
                "build_us": float(m_p.group(1)),
                "work_us": float(m_p.group(2)),
                "drop_us": float(m_p.group(3)),
                "total_us": float(m_p.group(4)),
            })
            continue
        m_r = RESULT_RE.match(line.strip())
        if m_r:
            checksum = int(m_r.group(1))
    if not samples_us or checksum is None:
        raise RuntimeError(f"Malformed output from {bin_path}:\n{stdout_text}")
    if wl.expected_checksum is not None and checksum != wl.expected_checksum:
        raise RuntimeError(f"Checksum mismatch for {bin_path}: got {checksum}, expected {wl.expected_checksum}")
    out: Dict[str, object] = {
        "samples_us": samples_us,
        "median_us": statistics.median(samples_us),
        "checksum": checksum,
        "peak_rss_kb": peak_rss_kb,
        "rss_source": rss_source,
    }
    if rss_source == "measure_rss_exec":
        out["rss_at_wrapper_floor"] = at_wrapper_floor
        out["wrapper_vmhwm_kb"] = wrapper_vmhwm_kb
        if wall_ns is not None:
            out["wall_ns"] = wall_ns
        for k in ("ru_utime_us", "ru_stime_us", "ru_minflt", "ru_majflt"):
            if k in rss_meta:
                out[k] = int(rss_meta[k])
    if phases:
        out["phase_median_us"] = {
            k: statistics.median([p[k] for p in phases])
            for k in ("build_us", "work_us", "drop_us", "total_us")
        }
    return out


def measure_stripped_bytes(bin_path: Path, env: Mapping[str, str]) -> int:
    if not shutil.which("strip", path=env.get("PATH")):
        return bin_path.stat().st_size
    tmp = bin_path.with_name(f".{bin_path.name}.stripped")
    cp = run_cmd(["strip", "-o", str(tmp), str(bin_path)], env=env)
    if cp.returncode == 0 and tmp.is_file():
        sz = tmp.stat().st_size
        tmp.unlink(missing_ok=True)
        return sz
    tmp.unlink(missing_ok=True)
    return bin_path.stat().st_size


def run_counters_process(
    bin_path: Path,
    wl: WorkloadSpec,
    core: int,
    env: Mapping[str, str],
) -> Dict[str, object]:
    cmd = ["taskset", "-c", str(core), str(bin_path), "1", "0", str(wl.p1), str(wl.p2)]
    cp = run_cmd(cmd, env=env)
    if cp.returncode != 0:
        raise RuntimeError(f"Counters run failed for {bin_path}:\n{cp.stdout}\n{cp.stderr}")
    payload: Optional[Dict[str, object]] = None
    for line in cp.stderr.splitlines():
        s = line.strip()
        if s.startswith("RUNTIME_COUNTERS_JSON "):
            payload = json.loads(s[len("RUNTIME_COUNTERS_JSON "):].strip())
        elif s.startswith("{") and s.endswith("}"):
            payload = json.loads(s)
    if payload is None:
        raise RuntimeError(f"No JSON counter line emitted by {bin_path}:\n{cp.stderr}")
    return payload


def select_lanes(names: str) -> List[LaneSpec]:
    by_name = {l.name: l for l in ALL_LANES}
    if not names:
        return [
            by_name["nim_orc_clang"],
            by_name["nim_orc_gcc"],
            by_name["nim_orc_manual_acyclic"],
            by_name["talqor_llvm_sscc"],
            by_name["talqor_llvm_br_adaptive"],
        ]
    out = []
    for item in names.split(","):
        k = item.strip()
        if not k:
            continue
        if k not in by_name:
            raise ValueError(f"Unknown lane: {k}. Choices: {', '.join(by_name)}")
        out.append(by_name[k])
    return out


def select_workloads(names: str) -> List[WorkloadSpec]:
    if not names:
        return list(WORKLOADS)
    wanted = {x.strip().lower() for x in names.split(",") if x.strip()}
    selected = [w for w in WORKLOADS if w.slug in wanted or w.name.lower() in wanted]
    found = {w.slug for w in selected} | {w.name.lower() for w in selected}
    missing = sorted(wanted - found)
    if missing:
        raise ValueError(f"Unknown workload(s): {', '.join(missing)}")
    return selected


def render_markdown(report: Dict[str, object]) -> str:
    env_info = report["env"]
    lanes: List[Dict[str, object]] = report["lanes"]
    lane_names = [l["name"] for l in lanes]
    lines: List[str] = [
        f"# Linux Nim ORC vs Talqor Comparison ({env_info['platform']}, Standalone Cross-Platform Table)",
        "",
        f"> **CRITICAL REDLINE (R12)**: Measured on **{env_info['platform']}** (CPU-only, zero GPU usage, hostname anonymized). "
        "This is a **standalone cross-platform same-paradigm table** and MUST NOT be merged or ranked "
        "alongside the Windows 15-runtime AWFY table.",
        "",
        "## Environment & Parity Protocol",
        "",
        f"- **Host CPU**: `{env_info['cpu_model']}` (`{env_info['logical_cpus']}` logical CPUs; pinned to CPU `{report['core']}` via `taskset -c {report['core']}`)",
        f"- **Pinned Core Idle Check**: pre `{report.get('core_idle_pre', {}).get('idle_pct', float('nan')):.1f}%` idle / post `{report.get('core_idle_post', {}).get('idle_pct', float('nan')):.1f}%` idle",
        f"- **OS / Kernel (anonymized)**: `{env_info['os_release']}` / `{env_info['uname']}`",
        f"- **Paired independent OS processes**: `n = {report['repeats']}` per lane per workload (interleaved cyclic order; 95% Student-t & 10,000-resample BCa bootstrap CIs)",
        "- **Primary Nim baseline**: default `--mm:orc -d:release --opt:speed` **WITHOUT** manual unchecked `{.acyclic.}` pragmas.",
        "- **Optional manual column**: `nim_orc_manual_acyclic` applies `{.acyclic.}` only on genuinely acyclic recursive types (unchecked assertion; leaks if cyclic).",
        "- **Reclamation endpoint parity**: every timed episode calls `GC_fullCollect()` (Nim) / `gc_collect()` (Talqor) before stopping the monotonic clock.",
        "",
        "### Toolchain Versions",
        "",
    ]
    for k, v in env_info["versions"].items():
        lines.append(f"- `{k}`: `{v}`")
    lines.extend(["", "### Paired Timing Summary (Median & Geomean us/iter across n independent processes)", ""])

    header = ["Workload", "Category"] + lane_names
    lines.append("| " + " | ".join(header) + " |")
    lines.append("|" + "|".join(["---"] * len(header)) + "|")
    wl_results: List[Dict[str, object]] = report["workloads"]
    for wl in wl_results:
        row = [wl["name"], wl["category"]]
        for ln in lane_names:
            st = wl["lane_stats"].get(ln)
            if st is None:
                row.append("—")
            else:
                row.append(f"{st['median']:.2f} (CV {st['cv_pct']:.1f}%)")
        lines.append("| " + " | ".join(row) + " |")

    lines.extend(["", "### Paired Speedup Ratios (Ratio = Numerator / Denominator; >1.0 means Denominator is faster)", ""])
    pair_keys: List[str] = report["pair_keys"]
    phead = ["Workload"] + [pk.replace("__vs__", " / ") for pk in pair_keys]
    lines.append("| " + " | ".join(phead) + " |")
    lines.append("|" + "|".join(["---"] * len(phead)) + "|")
    for wl in wl_results:
        row = [wl["name"]]
        for pk in pair_keys:
            pr = wl["paired_ratios"].get(pk)
            if pr is None:
                row.append("—")
            else:
                row.append(f"{pr['geomean_ratio']:.2f}x [{pr['boot_bca_ci95_lo']:.2f}, {pr['boot_bca_ci95_hi']:.2f}]")
        lines.append("| " + " | ".join(row) + " |")

    lines.extend(["", "### Suite-Level Geometric Mean Ratios", ""])
    for subset_name, sub_map in report["suite_geomeans"].items():
        lines.append(f"- **{subset_name}**: " + ", ".join(
            f"`{pk.replace('__vs__', ' / ')} = {val:.3f}x`" for pk, val in sub_map.items()
        ))

    lines.extend([
        "",
        "### Median Peak RSS (MB) & Stripped Binary Size (KB)",
        "",
    ])
    if report.get("rss_method") == "measure_rss_exec":
        st_info = report.get("rss_wrapper_self_test") or {}
        floor_kb = st_info.get("ru_maxrss_kb", -1)
        floor_str = f"{float(floor_kb) / 1024.0:.2f} MB ({floor_kb} KB)" if isinstance(floor_kb, (int, float)) and floor_kb > 0 else "measured at runtime"
        lines.append(
            f"> **Peak RSS Measurement (`measure_rss_exec`)**: Peak RSS is captured via a low-footprint C99 `fork() + execvp() + wait4()` wrapper (self-test floor `{floor_str}`), eliminating Python 3.12's ~20.3–21.7 MB `fork()` `mm->hiwater_rss` inheritance floor. Cells marked `<=floor` did not exceed the wrapper's tiny pre-`fork` RSS; all other cells reflect true native peak RSS. Stripped binary sizes are exact ELF sizes via `strip`."
        )
    else:
        lines.append(
            "> **Measurement Caveat (Peak RSS)**: Legacy report captured child RSS via Python 3.12 `os.wait4(pid, 0)` (`ru_maxrss`). On Linux, `fork()` inherits the parent Python process's `mm->hiwater_rss` (~`20.28 MB` rising to ~`21.70 MB` across loop iterations); therefore **only `Havlak` (`talqor_llvm_sscc 23.10 MB` vs `talqor_llvm_br_adaptive 32.74 MB`) rose above the Python-fork floor**. Re-run with `measure_rss_exec` (default in this runner) for exact native peak RSS. Stripped binary sizes are exact ELF sizes via `strip`."
        )
    lines.append("")
    rhead = ["Workload"] + [f"{ln} (RSS / KB)" for ln in lane_names]
    lines.append("| " + " | ".join(rhead) + " |")
    lines.append("|" + "|".join(["---"] * len(rhead)) + "|")
    for wl in wl_results:
        row = [wl["name"]]
        for ln in lane_names:
            meta = wl["lane_meta"].get(ln)
            if meta is None:
                row.append("—")
            else:
                rss_mb = meta["median_peak_rss_kb"] / 1024.0 if meta["median_peak_rss_kb"] > 0 else float("nan")
                stripped_kb = meta.get("stripped_bin_bytes", meta["bin_bytes"]) / 1024.0
                floor_cnt = int(meta.get("rss_at_wrapper_floor_count", 0))
                n_runs = int(wl["lane_stats"].get(ln, {}).get("n", 0))
                floor_tag = " <=floor" if (n_runs > 0 and floor_cnt == n_runs) else ""
                row.append(f"{rss_mb:.2f} MB{floor_tag} / {stripped_kb:.1f} KB")
        lines.append("| " + " | ".join(row) + " |")

    lines.extend(["", "### Scale Phase Breakdown (Median build / work / drop+collect ms)", ""])
    p_b_head = ["Workload"] + [f"{ln} (build / work / drop ms)" for ln in lane_names]
    lines.append("| " + " | ".join(p_b_head) + " |")
    lines.append("|" + "|".join(["---"] * len(p_b_head)) + "|")
    for wl in wl_results:
        pm = wl.get("phase_medians_us", {})
        if not pm:
            continue
        row = [wl["name"]]
        for ln in lane_names:
            d = pm.get(ln)
            if not d:
                row.append("—")
            else:
                row.append(f"{d['build_us']/1000:.2f} / {d['work_us']/1000:.2f} / {d['drop_us']/1000:.2f}")
        lines.append("| " + " | ".join(row) + " |")

    lines.extend(["", "### Separate Diagnostic Audit (Nim C-Codegen Cyclic Tracking & Talqor `--runtime-counters-json`)", ""])
    lines.append("| Workload | Nim primary `nimDecRefIsLastCyclic` | Nim manual `{.acyclic.}` | Talqor SSCC `purple` | `alloc==dealloc` | `reclaimed` | `barriers_elim/total` |")
    lines.append("|---|---|---|---|---|---|---|")
    for wl in wl_results:
        nim_p = wl["nim_c_audit"].get("nim_orc_clang", wl["nim_c_audit"].get("nim_orc_gcc", {}))
        nim_m = wl["nim_c_audit"].get("nim_orc_manual_acyclic", {})
        tc = wl["talqor_counters"].get("talqor_llvm_sscc", wl["talqor_counters"].get("talqor_clif_sscc", {}))
        p_cnt = tc.get("purple_enqueued", "—")
        alloc = tc.get("allocation_count", "—")
        dealloc = tc.get("arc_deallocations", "—")
        eq = "yes" if (isinstance(alloc, int) and alloc == dealloc) else (f"{alloc}/{dealloc}" if tc else "—")
        recl = tc.get("gc_cycles_reclaimed", "—")
        b_emit = tc.get("sscc_barriers_emitted")
        b_elim_parts = [
            tc.get("sscc_barriers_eliminated_diffscc"),
            tc.get("sscc_barriers_eliminated_leaf"),
            tc.get("sscc_barriers_eliminated_fresh"),
            tc.get("sscc_barriers_eliminated_unique"),
        ]
        if isinstance(b_emit, int) and all(isinstance(x, int) for x in b_elim_parts):
            b_elim = sum(int(x) for x in b_elim_parts)
            b_str = f"{b_elim}/{b_emit + b_elim}"
        else:
            b_str = "—"
        lines.append(
            f"| {wl['name']} | {nim_p.get('cyclic_decref_refs', '—')} | "
            f"{nim_m.get('cyclic_decref_refs', '—')} | {p_cnt} | {eq} | {recl} | {b_str} |"
        )
    return "\n".join(lines)


def run_self_test() -> int:
    """Cross-platform self-test for statistics, markdown rendering, and RSS wrapper."""
    # 1. Check helper source encoding (UTF-8 no-BOM + LF)
    assert RSS_WRAPPER_SRC.is_file(), f"Missing {RSS_WRAPPER_SRC}"
    raw_c = RSS_WRAPPER_SRC.read_bytes()
    assert not raw_c.startswith(b"\xef\xbb\xbf"), "measure_rss_exec.c must not have UTF-8 BOM"
    assert b"\r\n" not in raw_c, "measure_rss_exec.c must use LF line endings"
    c_text = raw_c.decode("utf-8")
    assert "wait4(" in c_text and "execvp(" in c_text and "sched_setaffinity" in c_text

    # 2. Pure-stdlib stats sanity checks
    gm = geomean([2.0, 8.0])
    assert abs(gm - 4.0) < 1e-12, f"Unexpected geomean: {gm}"
    pr = paired_ratio_stats([2.0, 4.0, 8.0, 4.0], [1.0, 2.0, 4.0, 2.0], resamples=500, seed=42)
    assert abs(pr["geomean_ratio"] - 2.0) < 1e-12, f"Unexpected paired ratio: {pr}"

    # 3. Markdown renderer check for measure_rss_exec metadata
    mock_report: Dict[str, object] = {
        "env": {
            "platform": "Native-Linux",
            "cpu_model": "mock",
            "logical_cpus": 2,
            "os_release": "mock",
            "uname": "Linux",
            "versions": {"python3": "Python 3.12"},
        },
        "core": 0,
        "core_idle_pre": {"idle_pct": 100.0},
        "core_idle_post": {"idle_pct": 100.0},
        "repeats": 10,
        "rss_method": "measure_rss_exec",
        "rss_wrapper_self_test": {"ru_maxrss_kb": 1152},
        "lanes": [{"name": "nim_orc_clang"}, {"name": "talqor_llvm_sscc"}],
        "pair_keys": ["nim_orc_clang__vs__talqor_llvm_sscc"],
        "suite_geomeans": {"all_workloads": {"nim_orc_clang__vs__talqor_llvm_sscc": 1.0}},
        "workloads": [{
            "name": "List",
            "category": "awfy_acyclic",
            "lane_stats": {
                "nim_orc_clang": {"n": 10, "median": 20.0, "cv_pct": 1.0},
                "talqor_llvm_sscc": {"n": 10, "median": 10.0, "cv_pct": 1.0},
            },
            "paired_ratios": {
                "nim_orc_clang__vs__talqor_llvm_sscc": {
                    "geomean_ratio": 2.0, "boot_bca_ci95_lo": 1.9, "boot_bca_ci95_hi": 2.1,
                }
            },
            "lane_meta": {
                "nim_orc_clang": {"median_peak_rss_kb": 1152, "bin_bytes": 72000, "stripped_bin_bytes": 68400, "rss_at_wrapper_floor_count": 10},
                "talqor_llvm_sscc": {"median_peak_rss_kb": 3072, "bin_bytes": 1024000, "stripped_bin_bytes": 988000, "rss_at_wrapper_floor_count": 0},
            },
            "phase_medians_us": {},
            "nim_c_audit": {},
            "talqor_counters": {},
        }],
    }
    md = render_markdown(mock_report)
    assert "Peak RSS Measurement (`measure_rss_exec`)" in md
    assert "1.12 MB <=floor" in md
    assert "3.00 MB /" in md
    legacy_report = dict(mock_report)
    legacy_report.pop("rss_method", None)
    md_legacy = render_markdown(legacy_report)
    assert "Measurement Caveat (Peak RSS)" in md_legacy

    # 4. On Linux, also compile & run measure_rss_exec --self-test (+ 8 MB RSS check)
    if sys.platform.startswith("linux"):
        env = dict(os.environ)
        with tempfile.TemporaryDirectory(prefix="talqor_rss_selftest_") as td:
            wrapper_bin, st_meta = build_rss_wrapper(Path(td), env, verify_self_test=True)
            alloc_src = Path(td) / "alloc8.c"
            alloc_bin = Path(td) / "alloc8"
            alloc_meta = Path(td) / "alloc8_meta.json"
            alloc_src.write_text(
                "#include <stdlib.h>\n"
                "#include <string.h>\n"
                "int main(void) {\n"
                "    size_t n = 8u * 1024u * 1024u;\n"
                "    unsigned char *p = (unsigned char *)malloc(n);\n"
                "    if (!p) return 1;\n"
                "    memset(p, 42, n);\n"
                "    volatile unsigned long s = 0;\n"
                "    for (size_t i = 0; i < n; i += 4096) s += p[i];\n"
                "    free(p);\n"
                "    return s == 0 ? 2 : 0;\n"
                "}\n",
                encoding="utf-8",
                newline="\n",
            )
            cc = _select_c_compiler(env)
            cp = run_cmd([cc, "-O2", "-o", str(alloc_bin), str(alloc_src)], env=env)
            if cp.returncode != 0:
                raise RuntimeError(f"alloc8 compile failed:\n{cp.stdout}\n{cp.stderr}")
            cp2 = run_cmd([str(wrapper_bin), "--meta-file", str(alloc_meta), "--", str(alloc_bin)], env=env)
            if cp2.returncode != 0:
                raise RuntimeError(f"alloc8 run failed:\n{cp2.stdout}\n{cp2.stderr}")
            m8 = json.loads(alloc_meta.read_text(encoding="utf-8"))
            assert int(m8["ru_maxrss_kb"]) >= 8192, f"Expected >= 8192 KB for alloc8, got {m8}"
            assert not bool(m8["at_wrapper_floor"]), f"alloc8 unexpectedly flagged at_wrapper_floor: {m8}"
            print(
                f"SELF_TEST_OK (linux): wrapper_floor={st_meta['ru_maxrss_kb']} KB, "
                f"alloc8={m8['ru_maxrss_kb']} KB"
            )
    else:
        print(f"SELF_TEST_OK ({sys.platform}): stats, markdown, and measure_rss_exec.c encoding checks passed")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Linux same-machine Nim ORC vs Talqor paired benchmark runner")
    ap.add_argument("--talqor-bin", type=Path, default=DEFAULT_TALQOR_BIN)
    ap.add_argument("--build-root", type=Path, default=DEFAULT_BUILD_ROOT)
    ap.add_argument("--rss-wrapper-bin", type=Path, default=None, help="Optional prebuilt measure_rss_exec binary")
    ap.add_argument("--llvm-prefix", type=str, default="", help="Optional LLVM 18 install prefix (adds bin/ to PATH & lib/ to LD_LIBRARY_PATH)")
    ap.add_argument("--lanes", type=str, default="")
    ap.add_argument("--workloads", type=str, default="")
    ap.add_argument("--repeats", type=int, default=10, help="Independent OS processes per lane (default: 10)")
    ap.add_argument("--core", type=int, default=4, help="Linux logical CPU core for taskset pinning (default: 4)")
    ap.add_argument("--build-jobs", type=int, default=4, help="Parallel build workers during un-timed compile phase")
    ap.add_argument("--verify-only", action="store_true", help="Single-process compile + checksum check only")
    ap.add_argument("--self-test", action="store_true", help="Run cross-platform self-test (and Linux RSS wrapper check)")
    ap.add_argument("--skip-counters", action="store_true")
    ap.add_argument("--output-prefix", type=str, default="linux_nim_orc_latest")
    args = ap.parse_args()

    if args.self_test:
        return run_self_test()

    if not args.verify_only and args.repeats < 10:
        raise SystemExit("ERROR: paired benchmark runs require --repeats >= 10 (use --verify-only for smoke checks)")

    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = ""
    extra_paths = [str(Path.home() / ".local" / "bin"), str(Path.home() / ".cargo" / "bin")]
    llvm_prefix = args.llvm_prefix or env.get("LLVM_SYS_180_PREFIX", "")
    if not llvm_prefix:
        default_lp = Path.home() / ".local" / "talqor_linux_tools" / "llvm-18"
        if default_lp.is_dir():
            llvm_prefix = str(default_lp)
    if llvm_prefix:
        lp = Path(llvm_prefix)
        extra_paths.insert(0, str(lp / "bin"))
        env["LLVM_SYS_180_PREFIX"] = str(lp)
        lib_dir = str(lp / "lib")
        cur_ld = env.get("LD_LIBRARY_PATH", "")
        if lib_dir not in cur_ld.split(":"):
            env["LD_LIBRARY_PATH"] = f"{lib_dir}:{cur_ld}" if cur_ld else lib_dir
    cur_path = env.get("PATH", "")
    path_parts = cur_path.split(":") if cur_path else []
    for ep in reversed(extra_paths):
        if Path(ep).is_dir() and ep not in path_parts:
            path_parts.insert(0, ep)
    env["PATH"] = ":".join(path_parts)

    lanes = select_lanes(args.lanes)
    workloads = select_workloads(args.workloads)
    env_info = probe_env(args.talqor_bin, env)

    print("ENV:", json.dumps(env_info["versions"], indent=2), flush=True)
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    args.build_root.mkdir(parents=True, exist_ok=True)

    rss_wrapper_bin, rss_wrapper_self_test = build_rss_wrapper(
        args.build_root,
        env,
        prebuilt_bin=args.rss_wrapper_bin,
        verify_self_test=True,
    )
    print(
        f"RSS wrapper ready: {rss_wrapper_bin} "
        f"(self-test floor: {rss_wrapper_self_test.get('ru_maxrss_kb')} KB)",
        flush=True,
    )

    core_idle_pre = sample_core_idle_pct(args.core, 0.5) if not args.verify_only else {}
    if not args.verify_only:
        print(f"Core {args.core} pre-run idle: {core_idle_pre['idle_pct']:.1f}%", flush=True)

    wl_reports: List[Dict[str, object]] = []
    pair_defs = [
        ("nim_orc_clang", "talqor_llvm_sscc"),
        ("nim_orc_gcc", "talqor_llvm_sscc"),
        ("nim_orc_manual_acyclic", "talqor_llvm_sscc"),
        ("talqor_llvm_br_adaptive", "talqor_llvm_sscc"),
        ("nim_orc_clang", "talqor_clif_sscc"),
        ("nim_orc_clang", "nim_orc_manual_acyclic"),
    ]
    active_lane_set = {l.name for l in lanes}
    active_pairs = [(a, b) for (a, b) in pair_defs if a in active_lane_set and b in active_lane_set]

    for wl in workloads:
        print(f"\n=== {wl.name} ({wl.category}, p1={wl.p1}, p2={wl.p2}) ===", flush=True)
        wl_lanes = [l for l in lanes if not (l.manual_acyclic and not wl.supports_manual_acyclic)]
        built: Dict[str, Tuple[Path, float, int]] = {}
        nim_c_audit: Dict[str, Dict[str, int]] = {}
        talqor_counters: Dict[str, Dict[str, object]] = {}

        # Un-timed parallel build phase (4 workers), strictly before any pinned timed run.
        def _build_one(lane: LaneSpec):
            if lane.lang == "nim":
                bp, ct, bsz, audit = build_nim_binary(wl, lane, args.build_root, env)
                return lane.name, (bp, ct, bsz), audit
            bp, ct, bsz = build_talqor_binary(wl, lane, args.talqor_bin, args.build_root, env, counters=False)
            return lane.name, (bp, ct, bsz), None

        with ThreadPoolExecutor(max_workers=max(1, args.build_jobs)) as pool:
            for lname, info, audit in pool.map(_build_one, wl_lanes):
                built[lname] = info
                if audit is not None:
                    nim_c_audit[lname] = audit
                print(f"  built {lname}: {info[2]/1024:.1f} KB in {info[1]:.2f}s", flush=True)

        # Interleaved counterbalanced paired execution across n independent OS processes
        n_rep = 1 if args.verify_only else args.repeats
        raw_runs: Dict[str, List[Dict[str, object]]] = {l.name: [] for l in wl_lanes}
        k = len(wl_lanes)
        for rep in range(n_rep):
            # Rotate start index + alternate direction on odd reps to cancel thermal drift
            rotated = wl_lanes[rep % k:] + wl_lanes[:rep % k]
            if rep % 2 == 1:
                rotated = list(reversed(rotated))
            for lane in rotated:
                bp = built[lane.name][0]
                res = run_timed_process(bp, wl, args.core, env, rss_wrapper=rss_wrapper_bin)
                raw_runs[lane.name].append(res)
                if args.verify_only:
                    print(f"  verify {lane.name}: median={res['median_us']:.2f} us checksum={res['checksum']} rss={res['peak_rss_kb']} KB", flush=True)

        # Verify bit-identical checksum across ALL lanes
        checksums = {ln: raw_runs[ln][0]["checksum"] for ln in built}
        uniq_ck = set(checksums.values())
        if len(uniq_ck) != 1:
            raise RuntimeError(f"Cross-language checksum mismatch on {wl.name}: {checksums}")

        # Separate diagnostic counters process (NEVER mixed into timing!)
        if not args.skip_counters:
            for lane in wl_lanes:
                if lane.lang == "talqor" and lane.name in ("talqor_llvm_sscc", "talqor_llvm_sscc_fvs", "talqor_llvm_br_adaptive", "talqor_clif_sscc"):
                    cbp, _, _ = build_talqor_binary(wl, lane, args.talqor_bin, args.build_root, env, counters=True)
                    talqor_counters[lane.name] = run_counters_process(cbp, wl, args.core, env)
                    if "_sscc" in lane.name and talqor_counters[lane.name].get("purple_enqueued", -1) != 0:
                        raise RuntimeError(f"SSCC purple_enqueued != 0 on {wl.name}/{lane.name}: {talqor_counters[lane.name]}")

        lane_stats: Dict[str, Dict[str, float]] = {}
        lane_meta: Dict[str, Dict[str, object]] = {}
        for lane in wl_lanes:
            proc_medians = [float(r["median_us"]) for r in raw_runs[lane.name]]
            lane_stats[lane.name] = summarize_samples(proc_medians)
            lane_meta[lane.name] = {
                "compile_s": built[lane.name][1],
                "bin_bytes": built[lane.name][2],
                "stripped_bin_bytes": measure_stripped_bytes(built[lane.name][0], env),
                "median_peak_rss_kb": statistics.median([int(r["peak_rss_kb"]) for r in raw_runs[lane.name]]),
                "rss_source": "measure_rss_exec",
                "rss_at_wrapper_floor_count": sum(1 for r in raw_runs[lane.name] if r.get("rss_at_wrapper_floor")),
                "checksum": checksums[lane.name],
            }
            vmhwm_vals = [int(r["wrapper_vmhwm_kb"]) for r in raw_runs[lane.name] if int(r.get("wrapper_vmhwm_kb", -1)) > 0]
            if vmhwm_vals:
                lane_meta[lane.name]["median_wrapper_vmhwm_kb"] = statistics.median(vmhwm_vals)

        paired_ratios: Dict[str, Dict[str, float]] = {}
        if not args.verify_only:
            for a, b in active_pairs:
                if a in raw_runs and b in raw_runs:
                    av = [float(r["median_us"]) for r in raw_runs[a]]
                    bv = [float(r["median_us"]) for r in raw_runs[b]]
                    paired_ratios[f"{a}__vs__{b}"] = paired_ratio_stats(av, bv)
                    pr = paired_ratios[f"{a}__vs__{b}"]
                    print(f"  pair {a}/{b}: {pr['geomean_ratio']:.3f}x [BCa {pr['boot_bca_ci95_lo']:.3f}, {pr['boot_bca_ci95_hi']:.3f}]", flush=True)

        phase_medians_us: Dict[str, Dict[str, float]] = {}
        for lane in wl_lanes:
            pm_list = [r["phase_median_us"] for r in raw_runs[lane.name] if "phase_median_us" in r]
            if pm_list:
                phase_medians_us[lane.name] = {
                    k: statistics.median([float(p[k]) for p in pm_list])
                    for k in ("build_us", "work_us", "drop_us", "total_us")
                }

        wl_reports.append({
            "name": wl.name,
            "slug": wl.slug,
            "category": wl.category,
            "p1": wl.p1,
            "p2": wl.p2,
            "supports_manual_acyclic": wl.supports_manual_acyclic,
            "checksum": next(iter(uniq_ck)),
            "lane_stats": lane_stats,
            "lane_meta": lane_meta,
            "phase_medians_us": phase_medians_us,
            "paired_ratios": paired_ratios,
            "raw_runs": raw_runs,
            "nim_c_audit": nim_c_audit,
            "talqor_counters": talqor_counters,
        })

    pair_keys = [f"{a}__vs__{b}" for (a, b) in active_pairs]
    subsets = {
        "all_workloads": lambda w: True,
        "acyclic_subset": lambda w: w["category"] in ("awfy_acyclic", "scale_acyclic"),
        "cyclic_and_adversarial_subset": lambda w: w["category"] in ("awfy_cyclic", "scale_cyclic", "scale_adversarial"),
        "awfy_subset": lambda w: w["category"].startswith("awfy_"),
        "scale_subset": lambda w: w["category"].startswith("scale_"),
    }
    suite_geomeans: Dict[str, Dict[str, float]] = {}
    for sname, pred in subsets.items():
        sub_map: Dict[str, float] = {}
        for pk in pair_keys:
            vals = [
                w["paired_ratios"][pk]["geomean_ratio"]
                for w in wl_reports
                if pred(w) and pk in w["paired_ratios"]
            ]
            if vals:
                sub_map[pk] = geomean(vals)
        if sub_map:
            suite_geomeans[sname] = sub_map

    core_idle_post = sample_core_idle_pct(args.core, 0.5) if not args.verify_only else {}
    if not args.verify_only:
        print(f"Core {args.core} post-run idle: {core_idle_post['idle_pct']:.1f}%", flush=True)

    report: Dict[str, object] = {
        "schema_version": 2,
        "standalone_linux_cross_platform": True,
        "must_not_merge_with_windows_table": True,
        "rss_method": "measure_rss_exec",
        "rss_wrapper_self_test": rss_wrapper_self_test,
        "env": env_info,
        "core": args.core,
        "core_idle_pre": core_idle_pre,
        "core_idle_post": core_idle_post,
        "repeats": 1 if args.verify_only else args.repeats,
        "verify_only": args.verify_only,
        "lanes": [l.__dict__ for l in lanes],
        "pair_keys": pair_keys,
        "suite_geomeans": suite_geomeans,
        "workloads": wl_reports,
    }

    if not args.verify_only:
        json_path = RESULTS_DIR / f"{args.output_prefix}.json"
        md_path = RESULTS_DIR / f"{args.output_prefix}.md"
        json_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
        md_path.write_text(render_markdown(report) + "\n", encoding="utf-8", newline="\n")
        print(f"\nWrote {json_path}\nWrote {md_path}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
