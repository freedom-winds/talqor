#!/usr/bin/env python3
"""Automated runner for the Talqor Phase 3C/3D large-scale & adversarial
cycle-collector benchmark suite (`bench/scale/`).

Measures per-(benchmark, config, N):
  - Phase-split monotonic timings via `now_ns()`: build, work, drop, total
    (median, min, max, stdev, reproducible bootstrap 95% CI)
  - Windows kernel PeakWorkingSetSize (`K32GetProcessMemoryInfo`)
  - Standalone binary size (bytes) and compile time (`build_sec`)
  - Optional separate `--runtime-counters-json` instrumentation pass for exact
    GC/SSCC mechanism counters & N-invariant leak verification
"""
from __future__ import annotations

import argparse
import ctypes
import importlib.util
import json
import math
import platform
import random
import re
import shlex
import statistics
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

SCALE_DIR = Path(__file__).resolve().parent
AWFY_DIR = SCALE_DIR.parent / "awfy"
if str(AWFY_DIR) not in sys.path:
    sys.path.insert(0, str(AWFY_DIR))

from check_counters import parse_counters_output, summarize_counters  # noqa: E402
from run_awfy import (  # noqa: E402
    DEFAULT_LLVM_BIN_DIR,
    DEFAULT_TALQOR_BIN,
    DEFAULT_VCVARS,
    FALLBACK_FROZEN_TALQOR_BIN,
    has_thinlto_runtime,
    load_msvc_llvm_env,
    query_version,
    resolve_binary,
    run_checked,
)


def _load_scale_suite_module():
    spec = importlib.util.spec_from_file_location(
        "talqor_scale_suite", SCALE_DIR / "suite.py"
    )
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Unable to load scale suite registry from {SCALE_DIR / 'suite.py'}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


_scale_suite = _load_scale_suite_module()
SCALE_CONFIGS = _scale_suite.SCALE_CONFIGS
ScaleBenchmarkSpec = _scale_suite.ScaleBenchmarkSpec
select_scale_suite = _scale_suite.select_scale_suite
source_path = _scale_suite.source_path


BUILD_DIR = SCALE_DIR / "build"
RESULTS_DIR = SCALE_DIR / "results"

PHASE_RE = re.compile(
    r"^PHASE_US\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s*$"
)
RESULT_VERIFIED_RE = re.compile(r"^RESULT\b.*\bverified=true\b")


class _ProcessMemoryCounters(ctypes.Structure):
    _fields_ = [
        ("cb", ctypes.c_uint32),
        ("PageFaultCount", ctypes.c_uint32),
        ("PeakWorkingSetSize", ctypes.c_size_t),
        ("WorkingSetSize", ctypes.c_size_t),
        ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
        ("QuotaPagedPoolUsage", ctypes.c_size_t),
        ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
        ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
        ("PagefileUsage", ctypes.c_size_t),
        ("PeakPagefileUsage", ctypes.c_size_t),
    ]


def _query_windows_peak_rss(proc_handle: int) -> Optional[int]:
    if platform.system() != "Windows":
        return None
    try:
        pmc = _ProcessMemoryCounters()
        pmc.cb = ctypes.sizeof(pmc)
        k32 = ctypes.WinDLL("kernel32", use_last_error=True)
        fn = k32.K32GetProcessMemoryInfo
        fn.argtypes = [ctypes.c_void_p, ctypes.POINTER(_ProcessMemoryCounters), ctypes.c_uint32]
        fn.restype = ctypes.c_int
        ok = fn(ctypes.c_void_p(proc_handle), ctypes.byref(pmc), pmc.cb)
        if ok:
            return int(pmc.PeakWorkingSetSize)
    except Exception:
        return None
    return None


def run_with_peak_rss(
    cmd: Sequence[str],
    *,
    cwd: Path,
    env: Optional[Mapping[str, str]],
    timeout_sec: float,
    label: str,
) -> Tuple[str, str, float, Optional[int]]:
    t0 = time.perf_counter()
    with subprocess.Popen(
        list(cmd),
        cwd=str(cwd),
        env=dict(env) if env is not None else None,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        encoding="utf-8",
        errors="replace",
    ) as proc:
        try:
            stdout, stderr = proc.communicate(timeout=timeout_sec)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.communicate()
            raise RuntimeError(f"{label} timed out after {timeout_sec}s")
        peak_rss = _query_windows_peak_rss(int(proc._handle))
        rc = proc.returncode

    elapsed = time.perf_counter() - t0
    if rc != 0:
        raise RuntimeError(
            f"{label} failed with exit code {rc}:\n"
            f"  cmd: {' '.join(cmd)}\n"
            f"  stdout:\n{stdout}\n"
            f"  stderr:\n{stderr}"
        )
    return stdout, stderr, elapsed, peak_rss


def bootstrap_ci95(
    values: Sequence[float], *, seed: int = 42, resamples: int = 2000
) -> Tuple[float, float]:
    if not values:
        return (float("nan"), float("nan"))
    if len(values) == 1:
        v = float(values[0])
        return (round(v, 4), round(v, 4))
    rng = random.Random(seed)
    n = len(values)
    meds: List[float] = []
    for _ in range(resamples):
        draw = [values[rng.randrange(n)] for _ in range(n)]
        meds.append(float(statistics.median(draw)))
    meds.sort()
    lo_idx = max(0, int(0.025 * resamples))
    hi_idx = min(resamples - 1, int(0.975 * resamples))
    return (round(meds[lo_idx], 4), round(meds[hi_idx], 4))


def summarize_phase(values: Sequence[float]) -> Dict[str, object]:
    med = float(statistics.median(values))
    mean = float(statistics.fmean(values))
    stdev = float(statistics.stdev(values)) if len(values) >= 2 else 0.0
    ci_lo, ci_hi = bootstrap_ci95(values)
    return {
        "samples_us": [round(x, 4) for x in values],
        "median_us": round(med, 4),
        "min_us": round(min(values), 4),
        "max_us": round(max(values), 4),
        "mean_us": round(mean, 4),
        "stdev_us": round(stdev, 4),
        "ci95_us": [ci_lo, ci_hi],
    }


def parse_scale_output(
    stdout: str, expected_samples: int, label: str
) -> Dict[str, List[float]]:
    phases: Dict[str, List[float]] = {
        "build": [],
        "work": [],
        "drop": [],
        "total": [],
    }
    verified = False
    for raw_line in stdout.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        m_phase = PHASE_RE.match(line)
        if m_phase:
            phases["build"].append(float(m_phase.group(1)))
            phases["work"].append(float(m_phase.group(2)))
            phases["drop"].append(float(m_phase.group(3)))
            phases["total"].append(float(m_phase.group(4)))
            continue
        if RESULT_VERIFIED_RE.match(line):
            verified = True

    if not verified:
        raise RuntimeError(f"{label} did not emit verified=true:\n{stdout}")
    if len(phases["total"]) != expected_samples:
        raise RuntimeError(
            f"{label} emitted {len(phases['total'])} PHASE_US rows, "
            f"expected {expected_samples}:\n{stdout}"
        )
    return phases


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Talqor Phase 3C/3D large-scale & adversarial benchmark runner."
    )
    parser.add_argument(
        "--benchmarks",
        default="",
        help="Optional comma-separated subset of scale benchmarks (default: all implemented).",
    )
    parser.add_argument(
        "--configs",
        default="br_fixed,br_adaptive,sscc",
        help=(
            "Comma-separated collector configs from "
            f"{','.join(SCALE_CONFIGS.keys())} (default: br_fixed,br_adaptive,sscc)."
        ),
    )
    parser.add_argument(
        "--quick",
        action="store_true",
        help="Use each benchmark's quick_ns ladder instead of full default_ns.",
    )
    parser.add_argument(
        "--ns",
        default="",
        help="Optional comma-separated N values overriding benchmark default_ns.",
    )
    parser.add_argument(
        "--extra",
        type=int,
        default=None,
        help="Optional override for benchmark extra_param (traversals/rounds/rho).",
    )
    parser.add_argument(
        "--samples",
        type=int,
        default=None,
        help="Override measured in-process samples per run.",
    )
    parser.add_argument(
        "--warmup",
        type=int,
        default=None,
        help="Override warmup runs before timed measurement.",
    )
    parser.add_argument(
        "--backend",
        choices=("llvm", "cranelift"),
        default="llvm",
        help="Talqor AOT backend (default: llvm).",
    )
    parser.add_argument(
        "--no-lto",
        action="store_true",
        help="Disable --thinlto on LLVM backend.",
    )
    parser.add_argument(
        "--talqor-bin",
        default="",
        help="Path to talqor executable (default: target/release/talqor.exe).",
    )
    parser.add_argument(
        "--talqor-extra-flags",
        default="",
        help="Optional extra flags passed to all `talqor build` invocations.",
    )
    parser.add_argument(
        "--vcvars",
        default=str(DEFAULT_VCVARS),
        help=f"MSVC vcvars64.bat path on Windows (default: {DEFAULT_VCVARS}).",
    )
    parser.add_argument(
        "--with-counters",
        action="store_true",
        help="Run a separate `--runtime-counters-json` build/run pass per (benchmark, config, N).",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=600.0,
        help="Per-process timeout in seconds (default: 600).",
    )
    parser.add_argument(
        "--json-out",
        default=str(RESULTS_DIR / "scale_latest.json"),
        help="Output JSON path.",
    )
    parser.add_argument(
        "--md-out",
        default=str(RESULTS_DIR / "scale_latest.md"),
        help="Output Markdown path.",
    )
    return parser.parse_args()


def build_scale_binary(
    *,
    talqor_bin: Path,
    spec: ScaleBenchmarkSpec,
    backend: str,
    thinlto_active: bool,
    config_name: str,
    config_flags: Sequence[str],
    extra_flags: Sequence[str],
    with_counters: bool,
    env: Mapping[str, str],
) -> Tuple[Path, float, int]:
    exe_suffix = ".exe" if platform.system() == "Windows" else ""
    tq_dir = SCALE_DIR / "talqor"
    src = source_path("talqor", spec.slug)
    suffix = "counters" if with_counters else "timed"
    out_dir = BUILD_DIR / f"{backend}_{config_name}_{suffix}"
    out_dir.mkdir(parents=True, exist_ok=True)
    stem = out_dir / f"{spec.slug}_{config_name}_{suffix}"
    exe = out_dir / f"{spec.slug}_{config_name}_{suffix}{exe_suffix}"

    build_cmd = [str(talqor_bin), "build", str(src), "-O2", f"--backend={backend}"]
    if backend == "llvm":
        build_cmd.append("--llvm-opt=O2")
        if thinlto_active:
            build_cmd.append("--thinlto")
    if with_counters:
        build_cmd.append("--runtime-counters-json")
    build_cmd.extend(config_flags)
    build_cmd.extend(extra_flags)
    build_cmd.extend(["-o", str(stem)])

    try:
        _, _, build_sec = run_checked(
            build_cmd,
            cwd=tq_dir,
            env=env,
            timeout_sec=240.0,
            label=f"Build {spec.name} ({config_name}/{suffix})",
        )
    except RuntimeError as err:
        if backend == "llvm" and thinlto_active and "ThinLTO runtime" in str(err):
            fallback_cmd = [c for c in build_cmd if c != "--thinlto"]
            _, _, build_sec = run_checked(
                fallback_cmd,
                cwd=tq_dir,
                env=env,
                timeout_sec=240.0,
                label=f"Build {spec.name} ({config_name}/{suffix} non-LTO)",
            )
        else:
            raise

    binary_bytes = exe.stat().st_size if exe.is_file() else 0
    return exe, round(build_sec, 4), binary_bytes


def render_markdown(payload: Mapping[str, object]) -> str:
    meta = payload["meta"]
    rows = payload["rows"]
    lines: List[str] = [
        "# Talqor Large-Scale & Adversarial Cycle-Collector Benchmark Report",
        "",
        f"- **Generated (UTC)**: `{meta['timestamp_utc']}`",
        f"- **Talqor**: `{meta['talqor_version']}` (`--backend={meta['backend']}`, ThinLTO=`{meta['thinlto_active']}`)",
        f"- **Configs**: `{', '.join(meta['configs'])}`",
        "",
        "| Benchmark | N | Extra | Config | Build (ms) | Work (ms) | Drop (ms) | Total (ms) | Peak RSS (MB) | Binary (KB) | GC / Purple / Witnesses | Max Pause (ms) |",
        "|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for r in rows:
        p = r["phases"]
        rss_s = (
            f"{r['peak_rss_bytes'] / (1024 * 1024):.1f}"
            if r.get("peak_rss_bytes")
            else "n/a"
        )
        bin_kb = f"{r['binary_bytes'] / 1024.0:.1f}"
        cnt = r.get("counters")
        cnt_s = (
            f"{cnt['gc_collects']} / {cnt['purple_enqueued']:,} / {cnt['sscc_witnesses_inserted']:,}"
            if cnt
            else "—"
        )
        max_pause_s = (
            f"{cnt.get('gc_max_pause_ns', 0) / 1_000_000.0:.3f}"
            if cnt
            else "—"
        )
        lines.append(
            f"| {r['benchmark']} | {r['n']:,} | {r['extra']} | `{r['config']}` | "
            f"{p['build']['median_us'] / 1000.0:.2f} | "
            f"{p['work']['median_us'] / 1000.0:.2f} | "
            f"{p['drop']['median_us'] / 1000.0:.2f} | "
            f"**{p['total']['median_us'] / 1000.0:.2f}** | "
            f"{rss_s} | {bin_kb} | {cnt_s} | {max_pause_s} |"
        )
    lines.append("")
    return "\n".join(lines)


def main() -> int:
    args = parse_args()
    specs = select_scale_suite(args.benchmarks, implemented_only=True)
    config_names = [c.strip() for c in args.configs.split(",") if c.strip()]
    unknown_cfg = [c for c in config_names if c not in SCALE_CONFIGS]
    if unknown_cfg:
        raise ValueError(f"Unknown config(s): {', '.join(unknown_cfg)}")

    extra_flags = (
        shlex.split(args.talqor_extra_flags)
        if args.talqor_extra_flags.strip()
        else []
    )
    override_ns = (
        tuple(int(x.strip()) for x in args.ns.split(",") if x.strip())
        if args.ns.strip()
        else None
    )

    msvc_llvm_env = load_msvc_llvm_env(Path(args.vcvars), DEFAULT_LLVM_BIN_DIR)
    talqor_bin = resolve_binary(
        args.talqor_bin,
        DEFAULT_TALQOR_BIN,
        "talqor",
        fallbacks=(FALLBACK_FROZEN_TALQOR_BIN,),
    )
    tq_ver = query_version([str(talqor_bin), "version"], env=msvc_llvm_env)
    has_lto, _ = has_thinlto_runtime(talqor_bin)
    thinlto_active = (not args.no_lto) and has_lto

    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)

    rows: List[Dict[str, object]] = []
    tq_dir = SCALE_DIR / "talqor"

    for spec in specs:
        n_ladder = (
            override_ns
            if override_ns is not None
            else (spec.quick_ns if args.quick else spec.default_ns)
        )
        samples = args.samples if args.samples is not None else spec.default_samples
        warmup = args.warmup if args.warmup is not None else spec.default_warmup
        extra = args.extra if args.extra is not None else spec.default_extra

        for cfg in config_names:
            cfg_flags = SCALE_CONFIGS[cfg]
            exe_timed, build_sec, binary_bytes = build_scale_binary(
                talqor_bin=talqor_bin,
                spec=spec,
                backend=args.backend,
                thinlto_active=thinlto_active,
                config_name=cfg,
                config_flags=cfg_flags,
                extra_flags=extra_flags,
                with_counters=False,
                env=msvc_llvm_env,
            )
            exe_cnt: Optional[Path] = None
            if args.with_counters:
                exe_cnt, _, _ = build_scale_binary(
                    talqor_bin=talqor_bin,
                    spec=spec,
                    backend=args.backend,
                    thinlto_active=thinlto_active,
                    config_name=cfg,
                    config_flags=cfg_flags,
                    extra_flags=extra_flags,
                    with_counters=True,
                    env=msvc_llvm_env,
                )

            residuals: List[Tuple[int, int]] = []
            for n_val in n_ladder:
                stdout, _, _, peak_rss = run_with_peak_rss(
                    [str(exe_timed), str(samples), str(warmup), str(n_val), str(extra)],
                    cwd=tq_dir,
                    env=msvc_llvm_env,
                    timeout_sec=args.timeout,
                    label=f"Run {spec.name} ({cfg} N={n_val})",
                )
                raw_phases = parse_scale_output(
                    stdout, samples, f"{spec.name} ({cfg} N={n_val})"
                )
                phase_summary = {
                    k: summarize_phase(v) for k, v in raw_phases.items()
                }

                row: Dict[str, object] = {
                    "benchmark": spec.name,
                    "slug": spec.slug,
                    "category": spec.category,
                    "config": cfg,
                    "n": n_val,
                    "extra": extra,
                    "samples": samples,
                    "warmup": warmup,
                    "build_sec": build_sec,
                    "binary_bytes": binary_bytes,
                    "peak_rss_bytes": peak_rss,
                    "phases": phase_summary,
                }

                if exe_cnt is not None:
                    c_out, c_err, _ = run_checked(
                        [str(exe_cnt), "1", "0", str(n_val), str(extra)],
                        cwd=tq_dir,
                        env=msvc_llvm_env,
                        timeout_sec=args.timeout,
                        label=f"Counters {spec.name} ({cfg} N={n_val})",
                    )
                    raw_cnt = parse_counters_output(
                        c_out, c_err, f"Counters {spec.name} ({cfg} N={n_val})"
                    )
                    cnt_sum = summarize_counters(raw_cnt)
                    for extra_key in (
                        "sscc_minor_collects",
                        "sscc_major_collects",
                        "sscc_s_old_peak",
                        "gc_max_pause_ns",
                        "sscc_dyn_barriers_executed",
                    ):
                        cnt_sum[extra_key] = int(raw_cnt.get(extra_key, 0))
                    row["counters"] = cnt_sum
                    residuals.append((n_val, int(cnt_sum["static_residual"])))

                total_ms = phase_summary["total"]["median_us"] / 1000.0
                print(
                    f"[scale] {spec.name:20s} cfg={cfg:12s} N={n_val:8d} "
                    f"total={total_ms:9.2f} ms  bin={binary_bytes / 1024.0:5.1f} KB"
                )
                rows.append(row)

            if len(residuals) >= 2:
                distinct = {res for _, res in residuals}
                if len(distinct) > 1:
                    print(
                        f"[warn] {spec.name} ({cfg}) residual varied with N: {residuals}",
                        file=sys.stderr,
                    )

    payload: Dict[str, object] = {
        "meta": {
            "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "talqor_bin": str(talqor_bin),
            "talqor_version": tq_ver,
            "backend": args.backend,
            "thinlto_active": thinlto_active,
            "configs": config_names,
            "talqor_extra_flags": extra_flags,
            "with_counters": args.with_counters,
        },
        "rows": rows,
    }

    json_out = Path(args.json_out)
    json_out.parent.mkdir(parents=True, exist_ok=True)
    with json_out.open("w", encoding="utf-8", newline="\n") as fh:
        json.dump(payload, fh, indent=2)
        fh.write("\n")

    md_text = render_markdown(payload)
    md_out = Path(args.md_out)
    md_out.parent.mkdir(parents=True, exist_ok=True)
    with md_out.open("w", encoding="utf-8", newline="\n") as fh:
        fh.write(md_text)

    print(f"\n[scale] Wrote JSON:     {json_out}")
    print(f"[scale] Wrote Markdown: {md_out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
