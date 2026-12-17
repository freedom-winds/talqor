#!/usr/bin/env python3
"""One-command official Are We Fast Yet? (AWFY) automated benchmark runner.

Compiles and executes the AWFY suite across:
  1. GCC 16.2 `-O2` (`-O2 -std=c++17`)
  2. Clang 18.1.8 `-O2` (`-O2 -std=c++17`, under VS 2022 `vcvars64.bat`)
  3. Talqor LLVM `-O2` (`+ --thinlto` when `talqor_rt_thinlto.lib` is available, or `--no-lto`)
  4. Talqor Cranelift `-O2`
  5. CPython 3.10.6

Produces:
  - Machine-readable JSON report (`results/latest.json`)
  - Dual-tokenizer JSON report (`results/tokens_latest.json`)
  - Publication-ready Markdown summary (`results/latest.md`)
  - 3-panel Pareto frontier PNG chart (`results/pareto_latest.png`)
"""
from __future__ import annotations

import argparse
import json
import math
import os
import platform
import re
import shlex
import shutil
import statistics
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

from suite import AWFY_DIR, BenchmarkSpec, select_suite, source_path
from tokens import compute_token_report, geomean, render_markdown_table


REPO_ROOT = AWFY_DIR.parent.parent
BUILD_DIR = AWFY_DIR / "build"
RESULTS_DIR = AWFY_DIR / "results"

DEFAULT_GCC_BIN = REPO_ROOT / "target" / "tools" / "w64devkit" / "w64devkit" / "bin" / "g++.exe"
DEFAULT_CLANG_BIN = Path(r"G:\Programs\LLVM\bin\clang++.exe")
DEFAULT_LLVM_BIN_DIR = Path(r"G:\Programs\LLVM\bin")
DEFAULT_VCVARS = Path(
    r"C:\Program Files\Microsoft Visual Studio\2022\Enterprise\VC\Auxiliary\Build\vcvars64.bat"
)
DEFAULT_PYTHON_BIN = Path(r"D:\Python\python3106\python.exe")
DEFAULT_TALQOR_BIN = REPO_ROOT / "target" / "release" / (
    "talqor.exe" if platform.system() == "Windows" else "talqor"
)
FALLBACK_FROZEN_TALQOR_BIN = Path(
    r"U:\backups\talqor1213\dist\talqor-v1.7.0-windows-x86_64-msvc\bin\talqor.exe"
)

LANE_ORDER = (
    "gcc_o2",
    "clang_o2",
    "talqor_llvm_o2",
    "talqor_cranelift_o2",
    "cpython",
)

SAMPLE_RE = re.compile(r"^SAMPLE_US=\s*([0-9eE+\-.]+)\s*$")
RESULT_RE = re.compile(r"^RESULT\s+(.*)$")


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Official Are We Fast Yet? (AWFY) automated cross-language benchmark runner."
    )
    parser.add_argument(
        "--suite",
        default="micro",
        choices=("micro", "macro", "all", "all14"),
        help="Benchmark tier to execute (default: micro).",
    )
    parser.add_argument(
        "--benchmarks",
        default="",
        help="Optional comma-separated subset of benchmarks (e.g. 'mandelbrot,sieve').",
    )
    parser.add_argument(
        "--lanes",
        default=",".join(LANE_ORDER),
        help=f"Comma-separated lanes to run (default: {','.join(LANE_ORDER)}).",
    )
    parser.add_argument(
        "--samples",
        type=int,
        default=9,
        help="Measured in-process samples per native benchmark (default: 9).",
    )
    parser.add_argument(
        "--python-samples",
        type=int,
        default=5,
        help="Measured in-process samples per CPython benchmark (default: 5).",
    )
    parser.add_argument(
        "--warmup",
        type=int,
        default=1,
        help="In-process warmup batches before timed samples (default: 1).",
    )
    parser.add_argument(
        "--batch-scale",
        type=float,
        default=1.0,
        help="Multiplier for per-benchmark inner batch count (default: 1.0).",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=600.0,
        help="Per-process execution timeout in seconds (default: 600).",
    )
    parser.add_argument(
        "--talqor-bin",
        default="",
        help="Path to talqor executable (defaults to target/release/talqor.exe, with frozen v1.7 fallback).",
    )
    parser.add_argument(
        "--python-bin",
        default=str(DEFAULT_PYTHON_BIN),
        help=f"CPython benchmark subject interpreter (default: {DEFAULT_PYTHON_BIN}).",
    )
    parser.add_argument(
        "--gcc-bin",
        default=str(DEFAULT_GCC_BIN),
        help=f"GCC g++ compiler binary (default: {DEFAULT_GCC_BIN}).",
    )
    parser.add_argument(
        "--clang-bin",
        default=str(DEFAULT_CLANG_BIN),
        help=f"Clang++ compiler binary (default: {DEFAULT_CLANG_BIN}).",
    )
    parser.add_argument(
        "--vcvars",
        default=str(DEFAULT_VCVARS),
        help=f"MSVC vcvars64.bat path on Windows (default: {DEFAULT_VCVARS}).",
    )
    parser.add_argument(
        "--no-lto",
        action="store_true",
        help="Disable --thinlto when building Talqor LLVM -O2.",
    )
    parser.add_argument(
        "--talqor-extra-flags",
        default="",
        help=(
            "Optional whitespace-separated extra flags passed to `talqor build` "
            "(e.g. '--cycle-collector=br-adaptive --allocator=system --no-layer1')."
        ),
    )
    parser.add_argument(
        "--skip-plot",
        action="store_true",
        help="Skip generating the 3-panel Pareto PNG chart.",
    )
    parser.add_argument(
        "--title-tag",
        default="",
        help="Optional short Talqor label for chart title (e.g. 'Talqor v1.7').",
    )
    parser.add_argument(
        "--json-out",
        default=str(RESULTS_DIR / "latest.json"),
        help="Output JSON report path.",
    )
    parser.add_argument(
        "--tokens-out",
        default=str(RESULTS_DIR / "tokens_latest.json"),
        help="Output token analysis JSON path.",
    )
    parser.add_argument(
        "--md-out",
        default=str(RESULTS_DIR / "latest.md"),
        help="Output Markdown report path.",
    )
    parser.add_argument(
        "--plot-out",
        default=str(RESULTS_DIR / "pareto_latest.png"),
        help="Output 3-panel Pareto PNG path.",
    )
    return parser.parse_args()


def resolve_binary(explicit: str, default_path: Path, which_name: str, fallbacks: Sequence[Path] = ()) -> Path:
    if explicit:
        p = Path(explicit)
        if p.is_file():
            return p.resolve()
        found = shutil.which(explicit)
        if found:
            return Path(found).resolve()
        raise RuntimeError(f"Configured executable not found: {explicit}")

    for cand in (default_path, *fallbacks):
        if cand.is_file():
            return cand.resolve()

    found = shutil.which(which_name)
    if found:
        return Path(found).resolve()

    raise RuntimeError(f"Unable to locate '{which_name}' (checked {default_path})")


def load_msvc_llvm_env(vcvars_path: Path, llvm_bin_dir: Path) -> Dict[str, str]:
    """Capture vcvars64.bat environment once and prepend LLVM bin to PATH."""
    env = dict(os.environ)
    if platform.system() == "Windows" and vcvars_path.is_file():
        cmd = f'call "{vcvars_path}" >nul && set'
        proc = subprocess.run(
            cmd,
            shell=True,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=60,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"Failed to initialize vcvars64.bat ({vcvars_path}):\n{proc.stderr}"
            )
        captured: Dict[str, str] = {}
        for line in proc.stdout.splitlines():
            if "=" in line:
                k, v = line.split("=", 1)
                if k:
                    captured[k] = v
        if captured:
            env = captured

    if llvm_bin_dir.is_dir():
        path_key = next((k for k in env if k.upper() == "PATH"), "PATH")
        env[path_key] = f"{llvm_bin_dir}{os.pathsep}{env.get(path_key, '')}"

    return env


def prepend_dir_to_env(base_env: Mapping[str, str], bin_dir: Path) -> Dict[str, str]:
    env = dict(base_env)
    if bin_dir.is_dir():
        path_key = next((k for k in env if k.upper() == "PATH"), "PATH")
        env[path_key] = f"{bin_dir}{os.pathsep}{env.get(path_key, '')}"
    return env


def has_thinlto_runtime(talqor_bin: Path) -> Tuple[bool, Optional[Path]]:
    explicit = os.environ.get("TALQOR_RT_THINLTO", "")
    if explicit:
        p = Path(explicit)
        manifest = p.with_name(f"{p.stem}.manifest.json")
        if p.is_file() and manifest.is_file():
            return True, p.resolve()

    exe_dir = talqor_bin.parent
    candidates = (
        exe_dir / "talqor_rt_thinlto.lib",
        exe_dir / "libtalqor_rt_thinlto.a",
        exe_dir.parent / "lib" / "talqor_rt_thinlto.lib",
        exe_dir.parent / "lib" / "libtalqor_rt_thinlto.a",
    )
    for cand in candidates:
        manifest = cand.with_name(f"{cand.stem}.manifest.json")
        if cand.is_file() and manifest.is_file():
            return True, cand.resolve()
    return False, None


def query_version(cmd: Sequence[str], env: Optional[Mapping[str, str]] = None) -> str:
    try:
        proc = subprocess.run(
            list(cmd),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=dict(env) if env is not None else None,
            timeout=20,
        )
        combined = (proc.stdout + "\n" + proc.stderr).splitlines()
        for line in combined:
            if line.strip():
                return line.strip()
    except Exception as exc:
        return f"unknown ({exc})"
    return "unknown"


def run_checked(
    cmd: Sequence[str],
    *,
    cwd: Path,
    env: Optional[Mapping[str, str]],
    timeout_sec: float,
    label: str,
) -> Tuple[str, str, float]:
    t0 = time.perf_counter()
    proc = subprocess.run(
        list(cmd),
        cwd=str(cwd),
        env=dict(env) if env is not None else None,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout_sec,
    )
    elapsed = time.perf_counter() - t0
    if proc.returncode != 0:
        raise RuntimeError(
            f"{label} failed with exit code {proc.returncode}:\n"
            f"  cmd: {' '.join(cmd)}\n"
            f"  stdout:\n{proc.stdout}\n"
            f"  stderr:\n{proc.stderr}"
        )
    return proc.stdout, proc.stderr, elapsed


def parse_benchmark_output(stdout: str, expected_samples: int, label: str) -> List[float]:
    samples: List[float] = []
    verified = False
    for raw_line in stdout.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        m_sample = SAMPLE_RE.match(line)
        if m_sample:
            samples.append(float(m_sample.group(1)))
            continue
        m_res = RESULT_RE.match(line)
        if m_res:
            fields = dict(
                kv.split("=", 1) for kv in m_res.group(1).split() if "=" in kv
            )
            if fields.get("verified") == "true":
                verified = True

    if not verified:
        raise RuntimeError(f"{label} did not report verified=true:\n{stdout}")
    if len(samples) != expected_samples:
        raise RuntimeError(
            f"{label} emitted {len(samples)} samples, expected {expected_samples}:\n{stdout}"
        )
    return samples


def summarize_samples(samples_us: Sequence[float], build_sec: float = 0.0) -> Dict[str, object]:
    med = float(statistics.median(samples_us))
    mean = float(statistics.fmean(samples_us))
    stdev = float(statistics.stdev(samples_us)) if len(samples_us) >= 2 else 0.0
    return {
        "samples_us": [round(x, 4) for x in samples_us],
        "median_us": round(med, 4),
        "min_us": round(min(samples_us), 4),
        "max_us": round(max(samples_us), 4),
        "mean_us": round(mean, 4),
        "stdev_us": round(stdev, 4),
        "cv": round(stdev / med, 4) if med > 0 else 0.0,
        "build_sec": round(build_sec, 4),
        "verified": True,
    }


def format_us(val: Optional[float]) -> str:
    if val is None or math.isnan(val):
        return "—"
    if val >= 10000.0:
        return f"{val:,.0f}"
    return f"{val:,.1f}"


def render_full_markdown(payload: Dict[str, object]) -> str:
    meta = payload["meta"]
    benchmarks = payload["benchmarks"]
    summary = payload["summary"]
    tokens_report = payload["tokens"]
    tok_by_slug = {r["slug"]: r for r in tokens_report["benchmarks"]}

    lines: List[str] = [
        f"# Are We Fast Yet? ({meta['suite_label']}) — Benchmark & LLM Token Report",
        "",
        f"- **Generated (UTC)**: `{meta['timestamp_utc']}`",
        f"- **Protocol**: in-process median after `{meta['warmup']}` warmup batch (`{meta['native_samples']}` native / `{meta['python_samples']}` Python samples), mandatory checksum verification on every iteration.",
        "",
        "## 1. Active Toolchains",
        "",
        "| Lane | Label | Version / Binary |",
        "|---|---|---|",
    ]
    for lane_key, info in meta["toolchains"].items():
        lines.append(
            f"| `{lane_key}` | {info['label']} | `{info['version']}` (`{info['binary']}`) |"
        )

    lines.extend(
        [
            "",
            "## 2. Per-Benchmark Performance & Core Token Summary",
            "",
            "| Benchmark | GCC `-O2` (us) | Clang `-O2` (us) | Talqor LLVM `-O2` (us) | Talqor Cranelift `-O2` (us) | CPython (us) | Talqor / Clang | Py / Tq (LLVM) | Token `o200k` (Py / Tq / C++) |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
        ]
    )

    for row in benchmarks:
        lanes = row["lanes"]
        gcc_us = lanes.get("gcc_o2", {}).get("median_us", float("nan"))
        clang_us = lanes.get("clang_o2", {}).get("median_us", float("nan"))
        tq_llvm_us = lanes.get("talqor_llvm_o2", {}).get("median_us", float("nan"))
        tq_cl_us = lanes.get("talqor_cranelift_o2", {}).get("median_us", float("nan"))
        py_us = lanes.get("cpython", {}).get("median_us", float("nan"))

        tq_vs_clang = (
            f"{tq_llvm_us / clang_us:.2f}x"
            if not math.isnan(tq_llvm_us) and not math.isnan(clang_us) and clang_us > 0
            else "—"
        )
        py_vs_tq = (
            f"{py_us / tq_llvm_us:.2f}x"
            if not math.isnan(py_us) and not math.isnan(tq_llvm_us) and tq_llvm_us > 0
            else "—"
        )
        t_langs = tok_by_slug[row["slug"]]["languages"]
        tok_cell = (
            f"{t_langs['python']['o200k_base']:,} / "
            f"{t_langs['talqor']['o200k_base']:,} / "
            f"{t_langs['cpp']['o200k_base']:,}"
        )
        lines.append(
            f"| {row['benchmark']} | {format_us(gcc_us)} | {format_us(clang_us)} | "
            f"{format_us(tq_llvm_us)} | {format_us(tq_cl_us)} | {format_us(py_us)} | "
            f"{tq_vs_clang} | {py_vs_tq} | {tok_cell} |"
        )

    gm_clang = summary["geomean_ratio_vs_clang"]
    gm_py = summary["geomean_speedup_vs_cpython"]
    tok_tot = tokens_report["summary"]["totals"]
    tok_gm = tokens_report["summary"]["geomean_ratios_o200k"]

    def fmt_pair(lane_k: str) -> str:
        rc = gm_clang.get(lane_k, float("nan"))
        rp = gm_py.get(lane_k, float("nan"))
        if math.isnan(rc) and math.isnan(rp):
            return "—"
        if not math.isnan(rc) and not math.isnan(rp):
            return f"**{rc:.2f}x Clang** ({rp:.1f}x Py)"
        if not math.isnan(rc):
            return f"**{rc:.2f}x Clang**"
        return f"**{rp:.1f}x Py**"

    tq_clang_tot = (
        f"**{gm_clang['talqor_llvm_o2']:.2f}x**"
        if not math.isnan(gm_clang.get("talqor_llvm_o2", float("nan")))
        else "—"
    )
    tq_py_tot = (
        f"**{gm_py['talqor_llvm_o2']:.2f}x**"
        if not math.isnan(gm_py.get("talqor_llvm_o2", float("nan")))
        else "—"
    )
    tok_tot_cell = (
        f"**{tok_tot['python']['o200k_base']:,} / "
        f"{tok_tot['talqor']['o200k_base']:,} / "
        f"{tok_tot['cpp']['o200k_base']:,}** "
        f"(geomean **{tok_gm['python_vs_cpp']:.2f}x / {tok_gm['talqor_vs_cpp']:.2f}x / 1.00x**)"
    )

    lines.append(
        f"| **Geomean ({len(benchmarks)} benchmarks)** | "
        f"{fmt_pair('gcc_o2')} | {fmt_pair('clang_o2')} | "
        f"{fmt_pair('talqor_llvm_o2')} | {fmt_pair('talqor_cranelift_o2')} | "
        f"{fmt_pair('cpython')} | {tq_clang_tot} | {tq_py_tot} | {tok_tot_cell} |"
    )
    lines.append("")
    lines.append(render_markdown_table(tokens_report).strip())
    lines.append("")
    return "\n".join(lines)


def main() -> int:
    args = parse_args()
    specs = select_suite(args.suite, args.benchmarks)
    selected_lanes = [l.strip() for l in args.lanes.split(",") if l.strip()]
    unknown = [l for l in selected_lanes if l not in LANE_ORDER]
    if unknown:
        raise ValueError(f"Unknown lane(s): {', '.join(unknown)}")

    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)

    # Resolve environments & binaries for requested lanes
    toolchains: Dict[str, Dict[str, object]] = {}
    vcvars_path = Path(args.vcvars)
    msvc_llvm_env: Optional[Dict[str, str]] = None
    if any(l in selected_lanes for l in ("clang_o2", "talqor_llvm_o2", "talqor_cranelift_o2")):
        msvc_llvm_env = load_msvc_llvm_env(vcvars_path, DEFAULT_LLVM_BIN_DIR)

    gcc_bin: Optional[Path] = None
    gcc_env: Optional[Dict[str, str]] = None
    if "gcc_o2" in selected_lanes:
        gcc_bin = resolve_binary(args.gcc_bin, DEFAULT_GCC_BIN, "g++")
        gcc_env = prepend_dir_to_env(os.environ, gcc_bin.parent)
        toolchains["gcc_o2"] = {
            "label": "C++ GCC 16.2 -O2",
            "binary": str(gcc_bin),
            "flags": ["-O2", "-std=c++17"],
            "version": query_version([str(gcc_bin), "--version"], env=gcc_env),
        }

    clang_bin: Optional[Path] = None
    if "clang_o2" in selected_lanes:
        clang_bin = resolve_binary(args.clang_bin, DEFAULT_CLANG_BIN, "clang++")
        toolchains["clang_o2"] = {
            "label": "C++ Clang 18.1.8 -O2",
            "binary": str(clang_bin),
            "flags": ["-O2", "-std=c++17"],
            "version": query_version([str(clang_bin), "--version"], env=msvc_llvm_env),
        }

    talqor_bin: Optional[Path] = None
    thinlto_active = False
    thinlto_lib: Optional[Path] = None
    talqor_short_version = "Talqor"
    talqor_extra_flags: List[str] = (
        shlex.split(args.talqor_extra_flags) if args.talqor_extra_flags.strip() else []
    )
    if any(l in selected_lanes for l in ("talqor_llvm_o2", "talqor_cranelift_o2")):
        talqor_bin = resolve_binary(
            args.talqor_bin,
            DEFAULT_TALQOR_BIN,
            "talqor",
            fallbacks=(FALLBACK_FROZEN_TALQOR_BIN,),
        )
        tq_ver = query_version([str(talqor_bin), "version"], env=msvc_llvm_env)
        m_ver = re.search(r"(\d+\.\d+(?:\.\d+)?)", tq_ver)
        if m_ver:
            talqor_short_version = f"Talqor v{m_ver.group(1)}"

        if "talqor_llvm_o2" in selected_lanes:
            has_lto, lto_path = has_thinlto_runtime(talqor_bin)
            thinlto_active = (not args.no_lto) and has_lto
            thinlto_lib = lto_path if thinlto_active else None
            llvm_flags = ["-O2", "--backend=llvm", "--llvm-opt=O2"]
            if thinlto_active:
                llvm_flags.append("--thinlto")
            llvm_flags.extend(talqor_extra_flags)
            toolchains["talqor_llvm_o2"] = {
                "label": f"{talqor_short_version} LLVM -O2"
                + (" + ThinLTO" if thinlto_active else ""),
                "binary": str(talqor_bin),
                "flags": llvm_flags,
                "thinlto_runtime": str(thinlto_lib) if thinlto_lib else None,
                "version": tq_ver,
            }

        if "talqor_cranelift_o2" in selected_lanes:
            toolchains["talqor_cranelift_o2"] = {
                "label": f"{talqor_short_version} Cranelift -O2",
                "binary": str(talqor_bin),
                "flags": ["-O2", "--backend=cranelift", *talqor_extra_flags],
                "version": tq_ver,
            }

    python_bin: Optional[Path] = None
    if "cpython" in selected_lanes:
        python_bin = resolve_binary(
            args.python_bin, DEFAULT_PYTHON_BIN, "python", fallbacks=(Path(sys.executable),)
        )
        toolchains["cpython"] = {
            "label": "CPython 3.10.6",
            "binary": str(python_bin),
            "flags": [],
            "version": query_version([str(python_bin), "--version"]),
        }

    # 1. Dual-tokenizer & LOC analysis
    print(f"[AWFY] Computing core LLM token counts ({len(specs)} benchmarks)...")
    tokens_report = compute_token_report(specs)

    # 2. Build & execute all selected benchmarks across lanes
    exe_suffix = ".exe" if platform.system() == "Windows" else ""
    cpp_dir = AWFY_DIR / "cpp"
    py_dir = AWFY_DIR / "python"
    tq_dir = AWFY_DIR / "talqor"

    benchmark_rows: List[Dict[str, object]] = []
    for idx, spec in enumerate(specs, start=1):
        batch = max(1, int(round(spec.default_batch * args.batch_scale)))
        print(
            f"[{idx}/{len(specs)}] {spec.name} "
            f"(inner={spec.inner_param}, batch={batch}, warmup={args.warmup})"
        )
        lane_results: Dict[str, Dict[str, object]] = {}

        for lane in selected_lanes:
            if lane == "gcc_o2":
                assert gcc_bin is not None
                src = source_path("cpp", spec.slug)
                out_dir = BUILD_DIR / "gcc_o2"
                out_dir.mkdir(parents=True, exist_ok=True)
                exe = out_dir / f"{spec.slug}_gcc_o2{exe_suffix}"
                _, _, b_sec = run_checked(
                    [
                        str(gcc_bin),
                        "-O2",
                        "-std=c++17",
                        f"-I{cpp_dir}",
                        str(src),
                        "-o",
                        str(exe),
                    ],
                    cwd=cpp_dir,
                    env=gcc_env,
                    timeout_sec=180.0,
                    label=f"GCC build {spec.name}",
                )
                stdout, _, _ = run_checked(
                    [
                        str(exe),
                        str(args.samples),
                        str(args.warmup),
                        str(batch),
                        str(spec.inner_param),
                    ],
                    cwd=cpp_dir,
                    env=gcc_env,
                    timeout_sec=args.timeout,
                    label=f"GCC run {spec.name}",
                )
                samples_us = parse_benchmark_output(stdout, args.samples, f"GCC {spec.name}")
                lane_results[lane] = summarize_samples(samples_us, build_sec=b_sec)

            elif lane == "clang_o2":
                assert clang_bin is not None
                src = source_path("cpp", spec.slug)
                out_dir = BUILD_DIR / "clang_o2"
                out_dir.mkdir(parents=True, exist_ok=True)
                exe = out_dir / f"{spec.slug}_clang_o2{exe_suffix}"
                _, _, b_sec = run_checked(
                    [
                        str(clang_bin),
                        "-O2",
                        "-std=c++17",
                        f"-I{cpp_dir}",
                        str(src),
                        "-o",
                        str(exe),
                    ],
                    cwd=cpp_dir,
                    env=msvc_llvm_env,
                    timeout_sec=180.0,
                    label=f"Clang build {spec.name}",
                )
                stdout, _, _ = run_checked(
                    [
                        str(exe),
                        str(args.samples),
                        str(args.warmup),
                        str(batch),
                        str(spec.inner_param),
                    ],
                    cwd=cpp_dir,
                    env=msvc_llvm_env,
                    timeout_sec=args.timeout,
                    label=f"Clang run {spec.name}",
                )
                samples_us = parse_benchmark_output(stdout, args.samples, f"Clang {spec.name}")
                lane_results[lane] = summarize_samples(samples_us, build_sec=b_sec)

            elif lane == "talqor_llvm_o2":
                assert talqor_bin is not None
                src = source_path("talqor", spec.slug)
                out_dir = BUILD_DIR / "talqor_llvm_o2"
                out_dir.mkdir(parents=True, exist_ok=True)
                stem = out_dir / f"{spec.slug}_tq_llvm_o2"
                exe = out_dir / f"{spec.slug}_tq_llvm_o2{exe_suffix}"
                build_cmd = [
                    str(talqor_bin),
                    "build",
                    str(src),
                    "-O2",
                    "--backend=llvm",
                    "--llvm-opt=O2",
                ]
                if thinlto_active:
                    build_cmd.append("--thinlto")
                build_cmd.extend(talqor_extra_flags)
                build_cmd.extend(["-o", str(stem)])
                try:
                    _, _, b_sec = run_checked(
                        build_cmd,
                        cwd=tq_dir,
                        env=msvc_llvm_env,
                        timeout_sec=240.0,
                        label=f"Talqor LLVM build {spec.name}",
                    )
                except RuntimeError as err:
                    if thinlto_active and "ThinLTO runtime" in str(err):
                        print(
                            "  [warn] ThinLTO manifest mismatch on rebuilt compiler; falling back to non-LTO LLVM -O2."
                        )
                        thinlto_active = False
                        toolchains["talqor_llvm_o2"]["label"] = f"{talqor_short_version} LLVM -O2"
                        toolchains["talqor_llvm_o2"]["flags"] = [
                            "-O2",
                            "--backend=llvm",
                            "--llvm-opt=O2",
                            *talqor_extra_flags,
                        ]
                        fallback_cmd = [c for c in build_cmd if c != "--thinlto"]
                        _, _, b_sec = run_checked(
                            fallback_cmd,
                            cwd=tq_dir,
                            env=msvc_llvm_env,
                            timeout_sec=240.0,
                            label=f"Talqor LLVM (non-LTO) build {spec.name}",
                        )
                    else:
                        raise

                stdout, _, _ = run_checked(
                    [
                        str(exe),
                        str(args.samples),
                        str(args.warmup),
                        str(batch),
                        str(spec.inner_param),
                    ],
                    cwd=tq_dir,
                    env=msvc_llvm_env,
                    timeout_sec=args.timeout,
                    label=f"Talqor LLVM run {spec.name}",
                )
                samples_us = parse_benchmark_output(
                    stdout, args.samples, f"Talqor LLVM {spec.name}"
                )
                lane_results[lane] = summarize_samples(samples_us, build_sec=b_sec)

            elif lane == "talqor_cranelift_o2":
                assert talqor_bin is not None
                src = source_path("talqor", spec.slug)
                out_dir = BUILD_DIR / "talqor_cranelift_o2"
                out_dir.mkdir(parents=True, exist_ok=True)
                stem = out_dir / f"{spec.slug}_tq_cl_o2"
                exe = out_dir / f"{spec.slug}_tq_cl_o2{exe_suffix}"
                _, _, b_sec = run_checked(
                    [
                        str(talqor_bin),
                        "build",
                        str(src),
                        "-O2",
                        "--backend=cranelift",
                        *talqor_extra_flags,
                        "-o",
                        str(stem),
                    ],
                    cwd=tq_dir,
                    env=msvc_llvm_env,
                    timeout_sec=240.0,
                    label=f"Talqor Cranelift build {spec.name}",
                )
                stdout, _, _ = run_checked(
                    [
                        str(exe),
                        str(args.samples),
                        str(args.warmup),
                        str(batch),
                        str(spec.inner_param),
                    ],
                    cwd=tq_dir,
                    env=msvc_llvm_env,
                    timeout_sec=args.timeout,
                    label=f"Talqor Cranelift run {spec.name}",
                )
                samples_us = parse_benchmark_output(
                    stdout, args.samples, f"Talqor Cranelift {spec.name}"
                )
                lane_results[lane] = summarize_samples(samples_us, build_sec=b_sec)

            elif lane == "cpython":
                assert python_bin is not None
                src = source_path("python", spec.slug)
                py_env = dict(os.environ)
                py_env["PYTHONPATH"] = str(py_dir)
                stdout, _, _ = run_checked(
                    [
                        str(python_bin),
                        str(src),
                        str(args.python_samples),
                        str(args.warmup),
                        str(batch),
                        str(spec.inner_param),
                    ],
                    cwd=py_dir,
                    env=py_env,
                    timeout_sec=args.timeout,
                    label=f"CPython run {spec.name}",
                )
                samples_us = parse_benchmark_output(
                    stdout, args.python_samples, f"CPython {spec.name}"
                )
                lane_results[lane] = summarize_samples(samples_us, build_sec=0.0)

            med = lane_results[lane]["median_us"]
            print(f"    {lane:20s} -> median {med:11.2f} us  [verified]")

        clang_med = lane_results.get("clang_o2", {}).get("median_us", 0.0)
        py_med = lane_results.get("cpython", {}).get("median_us", 0.0)
        ratios_vs_clang = {
            lk: round(lv["median_us"] / clang_med, 4)
            for lk, lv in lane_results.items()
            if clang_med > 0
        }
        speedups_vs_py = {
            lk: round(py_med / lv["median_us"], 4)
            for lk, lv in lane_results.items()
            if py_med > 0 and lv["median_us"] > 0
        }

        benchmark_rows.append(
            {
                "benchmark": spec.name,
                "slug": spec.slug,
                "tier": spec.tier,
                "inner_param": spec.inner_param,
                "batch": batch,
                "expected_checksum": spec.expected_checksum,
                "lanes": lane_results,
                "ratio_vs_clang": ratios_vs_clang,
                "speedup_vs_cpython": speedups_vs_py,
            }
        )

    # 3. Aggregate suite geomeans & v1.8 AI-Better gate checks
    geomean_vs_clang: Dict[str, float] = {}
    geomean_speedup_py: Dict[str, float] = {}
    for lane in selected_lanes:
        r_clang = [
            row["ratio_vs_clang"][lane]
            for row in benchmark_rows
            if lane in row["ratio_vs_clang"]
        ]
        s_py = [
            row["speedup_vs_cpython"][lane]
            for row in benchmark_rows
            if lane in row["speedup_vs_cpython"]
        ]
        if r_clang:
            geomean_vs_clang[lane] = round(geomean(r_clang), 4)
        if s_py:
            geomean_speedup_py[lane] = round(geomean(s_py), 4)

    tq_tok_ratio_tot = float(
        tokens_report["summary"]["total_ratios_o200k"]["talqor_vs_cpp"]
    )
    tq_clang_gm = geomean_vs_clang.get("talqor_llvm_o2", float("nan"))

    suite_label = (
        f"{len(specs)} Microbenchmarks"
        if args.suite == "micro"
        else f"{len(specs)} Benchmarks ({args.suite})"
    )

    payload: Dict[str, object] = {
        "meta": {
            "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "suite": args.suite,
            "suite_label": suite_label,
            "benchmark_count": len(specs),
            "selected_lanes": selected_lanes,
            "native_samples": args.samples,
            "python_samples": args.python_samples,
            "warmup": args.warmup,
            "batch_scale": args.batch_scale,
            "talqor_short_version": args.title_tag or talqor_short_version,
            "thinlto_active": thinlto_active,
            "talqor_extra_flags": talqor_extra_flags,
            "host": {
                "system": platform.system(),
                "release": platform.release(),
                "machine": platform.machine(),
            },
            "toolchains": toolchains,
        },
        "summary": {
            "geomean_ratio_vs_clang": geomean_vs_clang,
            "geomean_speedup_vs_cpython": geomean_speedup_py,
            "v18_gates_micro9": {
                "token_total_vs_cpp_o200k": round(tq_tok_ratio_tot, 4),
                "phase1_token_gate_le_0_82x_cpp": tq_tok_ratio_tot <= 0.82,
                "perf_geomean_vs_clang_o2": (
                    round(tq_clang_gm, 4) if not math.isnan(tq_clang_gm) else None
                ),
                "phase2_perf_gate_le_2_50x_clang": (
                    bool(tq_clang_gm <= 2.50) if not math.isnan(tq_clang_gm) else None
                ),
                "phase3_perf_gate_le_1_50x_clang": (
                    bool(tq_clang_gm <= 1.50) if not math.isnan(tq_clang_gm) else None
                ),
                "phase3_perf_gate_le_1_05x_clang": (
                    bool(tq_clang_gm <= 1.05) if not math.isnan(tq_clang_gm) else None
                ),
            },
        },
        "tokens": tokens_report,
        "benchmarks": benchmark_rows,
    }

    json_out = Path(args.json_out)
    json_out.parent.mkdir(parents=True, exist_ok=True)
    with json_out.open("w", encoding="utf-8", newline="\n") as fh:
        json.dump(payload, fh, indent=2)
        fh.write("\n")

    tokens_out = Path(args.tokens_out)
    tokens_out.parent.mkdir(parents=True, exist_ok=True)
    with tokens_out.open("w", encoding="utf-8", newline="\n") as fh:
        json.dump(tokens_report, fh, indent=2)
        fh.write("\n")

    md_text = render_full_markdown(payload)
    md_out = Path(args.md_out)
    md_out.parent.mkdir(parents=True, exist_ok=True)
    with md_out.open("w", encoding="utf-8", newline="\n") as fh:
        fh.write(md_text)

    print(f"\n[AWFY] Wrote JSON report:   {json_out}")
    print(f"[AWFY] Wrote Token report:  {tokens_out}")
    print(f"[AWFY] Wrote Markdown:      {md_out}")

    if not args.skip_plot:
        from plot_pareto import render_pareto_chart

        plot_out = Path(args.plot_out)
        render_pareto_chart(
            payload,
            plot_out,
            title_tag=args.title_tag or talqor_short_version,
        )
        print(f"[AWFY] Wrote Pareto chart:  {plot_out}")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
