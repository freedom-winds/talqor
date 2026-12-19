#!/usr/bin/env python3
"""Automated runner for the Talqor Phase 3C/3D/4 large-scale & adversarial
cycle-collector benchmark suite (`bench/scale/`).

Schema v2 strictly separates three disjoint measurement classes in both JSON
and Markdown (zero mixed-table ambiguity):
  1. `timing_rows` (Table 1): uninstrumented `exe_timed` hot-path timings
     (`construct`, `work`, `drop`, `total` via `now_ns()`), Windows kernel
     `PeakWorkingSetSize`, binary size, verified CPU affinity, and P-core
     HT-sibling idle check. NO `--runtime-counters-json` data inside timing rows.
  2. `compile_rows` (Table 2): cold compile wall-time, direct compiler
     `PeakWorkingSetSize`, Windows Job Object process-tree peak memory
     (`PeakProcessMemoryUsed` / `PeakJobMemoryUsed`), and binary size.
  3. `counter_rows` (Table 3a/3b, when `--with-counters`): separate
     `--runtime-counters-json` (`samples=1, warmup=0`) GC/SSCC mechanism
     counters, all 13 Milestone 4.0d causal counters, derived `w_scan`,
     `t_scan_ns`, `c_unit_ns`, and N-invariant leak verification.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import platform
import random
import re
import shlex
import statistics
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
    _format_mb,
    has_thinlto_runtime,
    load_msvc_llvm_env,
    query_version,
    resolve_binary,
    resolve_profile_selections,
)
import win_proc  # noqa: E402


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

EXTRA_COUNTER_KEYS: Tuple[str, ...] = (
    "sscc_minor_collects",
    "sscc_major_collects",
    "sscc_s_old_peak",
    "gc_max_pause_ns",
    "sscc_dyn_barriers_executed",
    "total_nodes_visited",
    "total_edges_visited",
    "repeated_node_visits",
    "max_scan_nodes",
    "witness_checks",
    "witness_insertions",
    "witness_retained",
    "gc_temp_allocations",
    "gc_temp_bytes",
    "trial_time_ns",
    "rescue_time_ns",
    "tarjan_time_ns",
    "cascade_free_time_ns",
)


def run_with_peak_rss(
    cmd: Sequence[str],
    *,
    cwd: Path,
    env: Optional[Mapping[str, str]],
    timeout_sec: float,
    label: str,
    cpu_affinity_mask: Optional[int] = None,
) -> Tuple[str, str, float, Optional[int]]:
    """Backward-compatible wrapper returning `(stdout, stderr, elapsed_sec, peak_rss_bytes)`."""
    res = win_proc.run_process(
        cmd,
        cwd=cwd,
        env=env,
        timeout_sec=timeout_sec,
        label=label,
        cpu_affinity_mask=cpu_affinity_mask,
        measure_job_rss=False,
    )
    return res.stdout, res.stderr, res.elapsed_sec, res.peak_rss_bytes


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
        "construct": [],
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
            phases["construct"].append(float(m_phase.group(1)))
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
        description="Talqor large-scale & adversarial cycle-collector benchmark runner (schema v2)."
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
        "--warm-build",
        action="store_true",
        help="Skip cleaning prior build artifacts before compiling (default: cold clean build).",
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
        "--core-profile",
        choices=("auto", "p_core", "e_core", "both", "none"),
        default="auto",
        help=(
            "Core pinning profile for uninstrumented timed runs (default: auto; "
            "'both' reports P-core and E-core in independent tables)."
        ),
    )
    parser.add_argument(
        "--p-core",
        default="auto",
        help="Logical P-core index (0..11) or 'auto' (idle physical P-core pair).",
    )
    parser.add_argument(
        "--e-core",
        default="18",
        help="Logical E-core index (12..19) or 'auto' (default: 18).",
    )
    parser.add_argument(
        "--max-sibling-util",
        type=float,
        default=5.0,
        help="Threshold (%%) below which a P-core HT sibling is considered idle (default: 5.0).",
    )
    parser.add_argument(
        "--cpu-affinity",
        default="auto" if sys.platform == "win32" else "none",
        help="Legacy single-CPU override (integer index, hex mask, or 'none').",
    )
    parser.add_argument(
        "--cooldown-sec",
        type=float,
        default=1.5,
        help="Cooldown pause between P-core and E-core passes when --core-profile=both (default: 1.5).",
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


def _clean_stem_artifacts(stem: Path) -> None:
    for ext in ("", ".exe", ".obj", ".o", ".pdb", ".ilk", ".lib", ".exp", ".bc", ".ll"):
        cand = Path(f"{stem}{ext}")
        if cand.is_file():
            try:
                cand.unlink()
            except OSError:
                pass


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
    cold_build: bool,
    env: Mapping[str, str],
) -> Tuple[Path, Dict[str, object], bool]:
    exe_suffix = ".exe" if platform.system() == "Windows" else ""
    tq_dir = SCALE_DIR / "talqor"
    src = source_path("talqor", spec.slug)
    suffix = "counters" if with_counters else "timed"
    out_dir = BUILD_DIR / f"{backend}_{config_name}_{suffix}"
    out_dir.mkdir(parents=True, exist_ok=True)
    stem = out_dir / f"{spec.slug}_{config_name}_{suffix}"
    exe = Path(f"{stem}{exe_suffix}")
    if cold_build:
        _clean_stem_artifacts(stem)

    eff_lto = thinlto_active
    build_cmd = [str(talqor_bin), "build", str(src), "-O2", f"--backend={backend}"]
    if backend == "llvm":
        build_cmd.append("--llvm-opt=O2")
        if eff_lto:
            build_cmd.append("--thinlto")
    if with_counters:
        build_cmd.append("--runtime-counters-json")
    build_cmd.extend(config_flags)
    build_cmd.extend(extra_flags)
    build_cmd.extend(["-o", str(stem)])

    try:
        res = win_proc.run_process(
            build_cmd,
            cwd=tq_dir,
            env=env,
            timeout_sec=240.0,
            label=f"Build {spec.name} ({config_name}/{suffix})",
            measure_job_rss=True,
        )
    except RuntimeError as err:
        if backend == "llvm" and eff_lto and "ThinLTO runtime" in str(err):
            eff_lto = False
            fallback_cmd = [c for c in build_cmd if c != "--thinlto"]
            res = win_proc.run_process(
                fallback_cmd,
                cwd=tq_dir,
                env=env,
                timeout_sec=240.0,
                label=f"Build {spec.name} ({config_name}/{suffix} non-LTO)",
                measure_job_rss=True,
            )
        else:
            raise

    binary_bytes = exe.stat().st_size if exe.is_file() else 0
    compile_row: Dict[str, object] = {
        "benchmark": spec.name,
        "slug": spec.slug,
        "config": config_name,
        "artifact_kind": suffix,
        "cold_build": cold_build,
        "cold_build_sec": round(res.elapsed_sec, 4),
        "build_peak_rss_bytes": res.peak_rss_bytes,
        "build_peak_process_mem_bytes": res.peak_process_mem_bytes,
        "build_peak_job_mem_bytes": res.peak_job_mem_bytes,
        "job_object_ok": res.job_object_ok,
        "binary_bytes": binary_bytes,
    }
    return exe, compile_row, eff_lto


def _extract_counter_summary(raw_cnt: Mapping[str, int]) -> Dict[str, object]:
    """Build full counter summary preserving all 13 Milestone 4.0d causal metrics
    and derived `w_scan`, `t_scan_ns`, `c_unit_ns`."""
    cnt_sum = summarize_counters(raw_cnt)
    for extra_key in EXTRA_COUNTER_KEYS:
        cnt_sum[extra_key] = int(raw_cnt.get(extra_key, 0))
    w_scan = int(cnt_sum["total_nodes_visited"]) + int(cnt_sum["total_edges_visited"])
    t_scan_ns = (
        int(cnt_sum["trial_time_ns"])
        + int(cnt_sum["rescue_time_ns"])
        + int(cnt_sum["tarjan_time_ns"])
    )
    cnt_sum["w_scan"] = w_scan
    cnt_sum["t_scan_ns"] = t_scan_ns
    cnt_sum["c_unit_ns"] = (
        round(t_scan_ns / float(w_scan), 4) if w_scan > 0 else None
    )
    return cnt_sum


def _render_timing_table(
    profile_name: str, profile_data: Mapping[str, object]
) -> List[str]:
    aff = profile_data["cpu_affinity"]
    timing_rows: Sequence[Mapping[str, object]] = profile_data["timing_rows"]
    title_map = {
        "p_core": "P-Core (HT Sibling Idle Verification)",
        "e_core": "E-Core (Non-HT)",
    }
    sib_note = (
        f", sibling `{aff['sibling_cpus']}` util pre/post=`{aff['sibling_util_pct']}%`/`{aff.get('sibling_util_pct_post')}%` idle_ok=`{aff.get('sibling_idle_ok_combined')}`"
        if aff.get("sibling_cpus")
        else (", non-HT" if aff.get("cpu_index") is not None else "")
    )
    lines: List[str] = [
        f"### {title_map.get(profile_name, profile_name)} — CPU `{aff['cpu_index']}` (`{aff['mask_hex']}`{sib_note})",
        "",
        "| Benchmark | N | Extra | Config | Construct (ms) | Work (ms) | Drop (ms) | Total (ms) | Peak RSS (MB) | Binary (KB) | Aff / Sib OK |",
        "|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---|",
    ]
    for r in timing_rows:
        p = r["phases"]
        c_phase = p.get("construct", p["build"])
        rss_s = _format_mb(r.get("peak_rss_bytes"))
        bin_kb = f"{r['binary_bytes'] / 1024.0:.1f}"
        aff_s = f"{r.get('affinity_verified', True)} / {aff.get('sibling_idle_ok_combined')}"
        lines.append(
            f"| {r['benchmark']} | {r['n']:,} | {r['extra']} | `{r['config']}` | "
            f"{c_phase['median_us'] / 1000.0:.2f} | "
            f"{p['work']['median_us'] / 1000.0:.2f} | "
            f"{p['drop']['median_us'] / 1000.0:.2f} | "
            f"**{p['total']['median_us'] / 1000.0:.2f}** | "
            f"{rss_s} | {bin_kb} | {aff_s} |"
        )
    lines.append("")
    return lines


def render_markdown(payload: Mapping[str, object]) -> str:
    meta = payload["meta"]
    profiles: Mapping[str, Mapping[str, object]] = payload["profiles"]
    compile_rows: Sequence[Mapping[str, object]] = payload["compile_rows"]
    counter_rows: Sequence[Mapping[str, object]] = payload["counter_rows"]

    lines: List[str] = [
        "# Talqor Large-Scale & Adversarial Cycle-Collector Benchmark Report",
        "",
        f"- **Generated (UTC)**: `{meta['timestamp_utc']}`",
        f"- **Schema**: `v{meta['schema_version']}` (`timing_binary_instrumented={meta['timing_binary_instrumented']}`, `counter_pass_separate={meta['counter_pass_separate']}`, `cold_build={meta['cold_build']}`)",
        f"- **Talqor**: `{meta['talqor_version']}` (`--backend={meta['backend']}`, ThinLTO=`{meta['thinlto_active']}`)",
        f"- **Configs**: `{', '.join(meta['configs'])}`",
        "",
        "## 1. Uninstrumented Hot-Path Timing & Memory",
        "",
        "> Measured exclusively on uninstrumented `exe_timed` binaries (zero `--runtime-counters-json` instrumentation).",
        "",
    ]
    for pname, pdata in profiles.items():
        lines.extend(_render_timing_table(pname, pdata))

    lines.extend(
        [
            "## 2. Cold Compile Cost & Peak Compiler RSS",
            "",
            "| Benchmark | Config | Artifact | Cold Compile (s) | Direct RSS (MB) | Job Peak Mem (MB) | Binary (KB) |",
            "|---|---|---|---:|---:|---:|---:|",
        ]
    )
    for cr in compile_rows:
        lines.append(
            f"| {cr['benchmark']} | `{cr['config']}` | `{cr['artifact_kind']}` | "
            f"{cr['cold_build_sec']:.2f} | "
            f"{_format_mb(cr.get('build_peak_rss_bytes'))} | "
            f"{_format_mb(cr.get('build_peak_job_mem_bytes'))} | "
            f"{cr['binary_bytes'] / 1024.0:.1f} |"
        )
    lines.append("")

    if counter_rows:
        c_aff = meta.get("counter_cpu_affinity") or {}
        c_pin_note = (
            f" Pinned to CPU `{c_aff['cpu_index']}` (`{c_aff['mask_hex']}`)."
            if c_aff.get("cpu_index") is not None
            else ""
        )
        lines.extend(
            [
                "## 3. Separate Instrumented Mechanism Counters (`--runtime-counters-json`)",
                "",
                f"> Measured exclusively on separate `--runtime-counters-json` (`samples=1, warmup=0`) binaries — **NOT** the uninstrumented timing binaries in Table 1.{c_pin_note}",
                "",
                "### 3a. Collection Activity, Witnesses & Pause",
                "",
                "| Benchmark | N | Extra | Config | GC (Min / Maj) | Purple | Witnesses (Ins / Ret) | Dyn Barriers | `S_old` Peak | Max Pause (ms) | Residual (N-inv) |",
                "|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---|",
            ]
        )
        for r in counter_rows:
            cnt = r["counters"]
            ninv = r.get("n_invariant_ok")
            ninv_s = "—" if ninv is None else ("ok" if ninv else "FAIL")
            lines.append(
                f"| {r['benchmark']} | {r['n']:,} | {r['extra']} | `{r['config']}` | "
                f"{cnt['gc_collects']} ({cnt.get('sscc_minor_collects', 0)} / {cnt.get('sscc_major_collects', 0)}) | "
                f"{cnt['purple_enqueued']:,} | "
                f"{cnt['sscc_witnesses_inserted']:,} / {cnt.get('witness_retained', 0):,} | "
                f"{cnt.get('sscc_dyn_barriers_executed', 0):,} | "
                f"{cnt.get('sscc_s_old_peak', 0):,} | "
                f"{cnt.get('gc_max_pause_ns', 0) / 1_000_000.0:.3f} | "
                f"{cnt['static_residual']} ({ninv_s}) |"
            )
        lines.extend(
            [
                "",
                "### 3b. Causal Work & Phase Breakdown (Milestone 4.0d)",
                "",
                "| Benchmark | N | Config | Nodes | Edges | Repeated | Max Scan | `W_scan` | `T_scan` (ms) | `C_unit` (ns) | Trial / Rescue / Tarjan / Free (ms) | Temp Allocs / Bytes (MB) | W-Checks / Ins |",
                "|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
            ]
        )
        for r in counter_rows:
            cnt = r["counters"]
            c_unit_s = (
                f"{cnt['c_unit_ns']:.1f}" if cnt.get("c_unit_ns") is not None else "—"
            )
            phases_s = (
                f"{cnt.get('trial_time_ns', 0) / 1e6:.2f} / "
                f"{cnt.get('rescue_time_ns', 0) / 1e6:.2f} / "
                f"{cnt.get('tarjan_time_ns', 0) / 1e6:.2f} / "
                f"{cnt.get('cascade_free_time_ns', 0) / 1e6:.2f}"
            )
            temp_mb = cnt.get("gc_temp_bytes", 0) / (1024.0 * 1024.0)
            lines.append(
                f"| {r['benchmark']} | {r['n']:,} | `{r['config']}` | "
                f"{cnt.get('total_nodes_visited', 0):,} | "
                f"{cnt.get('total_edges_visited', 0):,} | "
                f"{cnt.get('repeated_node_visits', 0):,} | "
                f"{cnt.get('max_scan_nodes', 0):,} | "
                f"{cnt.get('w_scan', 0):,} | "
                f"{cnt.get('t_scan_ns', 0) / 1e6:.2f} | "
                f"{c_unit_s} | "
                f"{phases_s} | "
                f"{cnt.get('gc_temp_allocations', 0):,} / {temp_mb:.2f} | "
                f"{cnt.get('witness_checks', 0):,} / {cnt.get('witness_insertions', 0):,} |"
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
    cold_build = not args.warm_build

    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)

    tq_dir = SCALE_DIR / "talqor"
    compile_rows: List[Dict[str, object]] = []
    timed_bins: Dict[Tuple[str, str], Tuple[Path, int]] = {}
    cnt_bins: Dict[Tuple[str, str], Tuple[Path, int]] = {}

    # 1. Cold-compile ALL uninstrumented timed binaries (and separate counter binaries) up front
    for spec in specs:
        for cfg in config_names:
            cfg_flags = SCALE_CONFIGS[cfg]
            exe_timed, comp_timed, eff_lto = build_scale_binary(
                talqor_bin=talqor_bin,
                spec=spec,
                backend=args.backend,
                thinlto_active=thinlto_active,
                config_name=cfg,
                config_flags=cfg_flags,
                extra_flags=extra_flags,
                with_counters=False,
                cold_build=cold_build,
                env=msvc_llvm_env,
            )
            thinlto_active = eff_lto
            compile_rows.append(comp_timed)
            timed_bins[(spec.slug, cfg)] = (exe_timed, int(comp_timed["binary_bytes"]))

            if args.with_counters:
                exe_cnt, comp_cnt, eff_lto = build_scale_binary(
                    talqor_bin=talqor_bin,
                    spec=spec,
                    backend=args.backend,
                    thinlto_active=thinlto_active,
                    config_name=cfg,
                    config_flags=cfg_flags,
                    extra_flags=extra_flags,
                    with_counters=True,
                    cold_build=cold_build,
                    env=msvc_llvm_env,
                )
                thinlto_active = eff_lto
                compile_rows.append(comp_cnt)
                cnt_bins[(spec.slug, cfg)] = (exe_cnt, int(comp_cnt["binary_bytes"]))

    # 2. Resolve pinned core profile(s) after builds settle
    selections = resolve_profile_selections(
        args.core_profile,
        args.cpu_affinity,
        args.p_core,
        args.e_core,
        args.max_sibling_util,
    )

    profiles_out: Dict[str, Dict[str, object]] = {}
    for s_idx, sel in enumerate(selections):
        if s_idx > 0 and args.cooldown_sec > 0:
            time.sleep(args.cooldown_sec)
        pkey = sel.profile if sel.profile not in profiles_out else f"{sel.profile}_{sel.cpu_index}"
        print(
            f"\n[scale] Timing profile={pkey} CPU={sel.cpu_index} mask={sel.mask_hex} "
            f"siblings={list(sel.sibling_cpus)} sib_util={sel.sibling_util_pct}% "
            f"idle_ok={sel.sibling_idle_ok}"
        )
        t_rows: List[Dict[str, object]] = []
        for spec in specs:
            n_ladder = (
                override_ns
                if override_ns is not None
                else (spec.quick_ns if args.quick else spec.default_ns)
            )
            samples = args.samples if args.samples is not None else spec.default_samples
            warmup = args.warmup if args.warmup is not None else spec.default_warmup
            extra = args.extra if args.extra is not None else spec.default_extra

            for n_idx, n_val in enumerate(n_ladder):
                # Rotate config order across N steps to reduce thermal/order drift
                shift = n_idx % max(1, len(config_names))
                cfg_order = config_names[shift:] + config_names[:shift]
                for cfg in cfg_order:
                    exe_timed, binary_bytes = timed_bins[(spec.slug, cfg)]
                    res = win_proc.run_process(
                        [str(exe_timed), str(samples), str(warmup), str(n_val), str(extra)],
                        cwd=tq_dir,
                        env=msvc_llvm_env,
                        timeout_sec=args.timeout,
                        label=f"Run {pkey} {spec.name} ({cfg} N={n_val})",
                        cpu_affinity_mask=sel.mask,
                        measure_job_rss=False,
                    )
                    raw_phases = parse_scale_output(
                        res.stdout, samples, f"{spec.name} ({cfg} N={n_val})"
                    )
                    phase_summary = {
                        k: summarize_phase(v) for k, v in raw_phases.items()
                    }
                    # Keep `build` alias alongside `construct` for JSON consumers
                    phase_summary["build"] = phase_summary["construct"]

                    total_ms = phase_summary["total"]["median_us"] / 1000.0
                    print(
                        f"  [timed/{pkey}] {spec.name:21s} cfg={cfg:12s} N={n_val:8d} "
                        f"total={total_ms:9.2f} ms  bin={binary_bytes / 1024.0:5.1f} KB "
                        f"aff_ok={res.affinity_verified}"
                    )
                    t_rows.append(
                        {
                            "profile": pkey,
                            "benchmark": spec.name,
                            "slug": spec.slug,
                            "category": spec.category,
                            "config": cfg,
                            "n": n_val,
                            "extra": extra,
                            "samples": samples,
                            "warmup": warmup,
                            "binary_bytes": binary_bytes,
                            "peak_rss_bytes": res.peak_rss_bytes,
                            "affinity_verified": res.affinity_verified,
                            "verified_affinity_mask_hex": res.verified_affinity_mask_hex,
                            "phases": phase_summary,
                        }
                    )

        # Preserve canonical (spec, config, N) ordering in output tables
        spec_rank = {s.slug: i for i, s in enumerate(specs)}
        cfg_rank = {c: i for i, c in enumerate(config_names)}
        t_rows.sort(key=lambda r: (spec_rank[r["slug"]], cfg_rank[r["config"]], r["n"]))

        post_sib_util: Optional[float] = None
        post_sib_idle_ok: Optional[bool] = sel.sibling_idle_ok
        if sys.platform == "win32" and sel.sibling_cpus:
            util_after = win_proc.sample_cpu_utilization(window_ms=150)
            vals = [util_after[s] for s in sel.sibling_cpus if s in util_after]
            if vals:
                post_sib_util = round(max(vals), 2)
                post_sib_idle_ok = bool(
                    sel.sibling_idle_ok and post_sib_util <= sel.max_sibling_util_threshold_pct
                )

        aff_dict = sel.to_dict()
        aff_dict["sibling_util_pct_post"] = post_sib_util
        aff_dict["sibling_idle_ok_combined"] = post_sib_idle_ok
        for r in t_rows:
            r["sibling_idle_ok"] = post_sib_idle_ok

        profiles_out[pkey] = {
            "cpu_affinity": aff_dict,
            "timing_rows": t_rows,
        }

    # 3. Separate instrumented `--runtime-counters-json` pass (never mixed into timing_rows)
    # Pin counter pass to primary selected core so phase timers & C_unit never bounce P<->E.
    cnt_sel = selections[0]
    counter_rows: List[Dict[str, object]] = []
    if args.with_counters:
        print(
            f"\n[scale] Running separate instrumented --runtime-counters-json pass "
            f"(pinned CPU={cnt_sel.cpu_index} mask={cnt_sel.mask_hex})..."
        )
        for spec in specs:
            n_ladder = (
                override_ns
                if override_ns is not None
                else (spec.quick_ns if args.quick else spec.default_ns)
            )
            extra = args.extra if args.extra is not None else spec.default_extra
            for cfg in config_names:
                exe_cnt, cnt_bin_bytes = cnt_bins[(spec.slug, cfg)]
                cfg_counter_rows: List[Dict[str, object]] = []
                residuals: List[Tuple[int, int]] = []
                for n_val in n_ladder:
                    c_res = win_proc.run_process(
                        [str(exe_cnt), "1", "0", str(n_val), str(extra)],
                        cwd=tq_dir,
                        env=msvc_llvm_env,
                        timeout_sec=args.timeout,
                        label=f"Counters {spec.name} ({cfg} N={n_val})",
                        cpu_affinity_mask=cnt_sel.mask,
                    )
                    raw_cnt = parse_counters_output(
                        c_res.stdout, c_res.stderr, f"Counters {spec.name} ({cfg} N={n_val})"
                    )
                    cnt_sum = _extract_counter_summary(raw_cnt)
                    residuals.append((n_val, int(cnt_sum["static_residual"])))
                    print(
                        f"  [cnt] {spec.name:21s} cfg={cfg:12s} N={n_val:8d} "
                        f"gc={cnt_sum['gc_collects']} purple={cnt_sum['purple_enqueued']:,} "
                        f"w_ins={cnt_sum['sscc_witnesses_inserted']:,} "
                        f"w_scan={cnt_sum['w_scan']:,} aff_ok={c_res.affinity_verified}"
                    )
                    cfg_counter_rows.append(
                        {
                            "benchmark": spec.name,
                            "slug": spec.slug,
                            "category": spec.category,
                            "config": cfg,
                            "n": n_val,
                            "extra": extra,
                            "samples": 1,
                            "warmup": 0,
                            "binary_bytes": cnt_bin_bytes,
                            "affinity_verified": c_res.affinity_verified,
                            "verified_affinity_mask_hex": c_res.verified_affinity_mask_hex,
                            "counters": cnt_sum,
                        }
                    )

                n_inv_ok: Optional[bool] = None
                if len(residuals) >= 2:
                    distinct = {res_v for _, res_v in residuals}
                    n_inv_ok = len(distinct) == 1
                    if not n_inv_ok:
                        print(
                            f"[warn] {spec.name} ({cfg}) residual varied with N: {residuals}",
                            file=sys.stderr,
                        )
                for cr in cfg_counter_rows:
                    cr["n_invariant_ok"] = n_inv_ok
                counter_rows.extend(cfg_counter_rows)

    primary_key = next(iter(profiles_out.keys()))
    primary_data = profiles_out[primary_key]

    payload: Dict[str, object] = {
        "meta": {
            "schema_version": 2,
            "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "talqor_bin": str(talqor_bin),
            "talqor_version": tq_ver,
            "backend": args.backend,
            "thinlto_active": thinlto_active,
            "cold_build": cold_build,
            "configs": config_names,
            "talqor_extra_flags": extra_flags,
            "with_counters": args.with_counters,
            "timing_binary_instrumented": False,
            "counter_pass_separate": True,
            "primary_profile": primary_key,
            "cpu_affinity": primary_data["cpu_affinity"],
            "counter_cpu_affinity": cnt_sel.to_dict() if args.with_counters else None,
        },
        "compile_rows": compile_rows,
        "timing_rows": primary_data["timing_rows"],
        "counter_rows": counter_rows,
        "profiles": profiles_out,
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
