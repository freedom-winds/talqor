#!/usr/bin/env python3
"""One-command official Are We Fast Yet? (AWFY) automated benchmark runner.

Compiles and executes the AWFY suite across:
  1. GCC 16.2 `-O2` (`-O2 -std=c++17`) [upstream `bench/awfy/cpp/`]
  2. Clang 18.1.8 `-O2` (`-O2 -std=c++17`) [upstream `bench/awfy/cpp/`]
  3. Clang 18.1.8 `-O2 -flto` (`-O2 -flto -fuse-ld=lld -std=c++17`) [upstream `bench/awfy/cpp/`]
  4. Strong C++ Clang `-O2` & `-O2 -flto` [idiomatic `bench/awfy/cpp_strong/`]
  5. Talqor LLVM `-O2` (`+ --thinlto` when `talqor_rt_thinlto.lib` is available, or `--no-lto`)
  6. Talqor Cranelift `-O2`
  7. CPython 3.10.6

Supports independent dual-core P-core (HT sibling idle verified) vs E-core
(non-HT) pinning, cyclic/alternating benchmark interleaving, and cold compile
wall-time + Windows Job Object peak compiler RSS reporting.

Produces:
  - Machine-readable JSON report (`results/latest.json`)
  - Dual-tokenizer JSON report (`results/tokens_latest.json`, official `cpp/` only)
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
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

from suite import AWFY_DIR, BenchmarkSpec, select_suite, source_path
from tokens import compute_token_report, geomean, render_markdown_table
import win_proc


REPO_ROOT = AWFY_DIR.parent.parent
BUILD_DIR = AWFY_DIR / "build"
RESULTS_DIR = AWFY_DIR / "results"
CPP_STRONG_DIR = AWFY_DIR / "cpp_strong"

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
    "clang_o2_lto",
    "clang_strong_o2",
    "clang_strong_o2_lto",
    "talqor_llvm_o2",
    "talqor_cranelift_o2",
    "cpython",
)

DEFAULT_LANES = (
    "gcc_o2",
    "clang_o2",
    "clang_o2_lto",
    "clang_strong_o2_lto",
    "talqor_llvm_o2",
    "talqor_cranelift_o2",
    "cpython",
)

SAMPLE_RE = re.compile(r"^SAMPLE_US=\s*([0-9eE+\-.]+)\s*$")
RESULT_RE = re.compile(r"^RESULT\s+(.*)$")


@dataclass(frozen=True)
class BuildArtifact:
    exe: Path
    build_sec: float
    binary_bytes: int
    build_peak_rss_bytes: Optional[int]
    build_peak_process_mem_bytes: Optional[int]
    build_peak_job_mem_bytes: Optional[int]
    job_object_ok: bool

    def to_metrics_dict(self) -> Dict[str, object]:
        return {
            "cold_build_sec": round(self.build_sec, 4),
            "binary_bytes": self.binary_bytes,
            "build_peak_rss_bytes": self.build_peak_rss_bytes,
            "build_peak_process_mem_bytes": self.build_peak_process_mem_bytes,
            "build_peak_job_mem_bytes": self.build_peak_job_mem_bytes,
            "job_object_ok": self.job_object_ok,
        }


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
        default=",".join(DEFAULT_LANES),
        help=(
            f"Comma-separated lanes to run (available: {','.join(LANE_ORDER)}; "
            f"default: {','.join(DEFAULT_LANES)})."
        ),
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
        "--rounds",
        type=int,
        default=1,
        help="Interleaved rounds per benchmark (alternating lane order; default: 1).",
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
        "--warm-build",
        action="store_true",
        help="Skip cleaning prior build artifacts before compiling (default: cold clean compile).",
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
        "--core-profile",
        choices=("auto", "p_core", "e_core", "both", "none"),
        default="auto",
        help=(
            "Core pinning profile on hybrid CPUs (default: 'auto', honoring explicit "
            "--cpu-affinity if set, else picking an idle P-core; 'both' runs P-core "
            "and E-core independently and reports separate tables)."
        ),
    )
    parser.add_argument(
        "--p-core",
        default="auto",
        help="Logical P-core index (0..11) or 'auto' (picks idle physical P-core pair).",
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
        help=(
            "Legacy single-core CPU affinity override: 'auto' (delegates to --core-profile), "
            "integer CPU index (e.g. '18'), hex mask (e.g. '0x40000'), or 'none'."
        ),
    )
    parser.add_argument(
        "--cooldown-sec",
        type=float,
        default=1.5,
        help="Cooldown pause between P-core and E-core passes when --core-profile=both (default: 1.5).",
    )
    parser.add_argument(
        "--skip-plot",
        action="store_true",
        help="Skip generating the 3-panel Pareto PNG chart.",
    )
    parser.add_argument(
        "--title-tag",
        default="",
        help="Optional short Talqor label for chart title (e.g. 'Talqor v1.8').",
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


def resolve_binary(
    explicit: str, default_path: Path, which_name: str, fallbacks: Sequence[Path] = ()
) -> Path:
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


def resolve_cpu_affinity_mask(spec: str) -> Tuple[Optional[int], Optional[int]]:
    """Resolve `--cpu-affinity` into `(bitmask, single_cpu_index_or_none)`."""
    raw = spec.strip().lower()
    if raw in ("", "none", "off", "false", "0x0"):
        return None, None
    if sys.platform != "win32":
        return None, None

    masks = win_proc.get_process_affinity_masks()
    if masks is None:
        return None, None
    proc_mask, _ = masks

    if raw == "auto":
        sel = win_proc.select_core_for_profile("p_core")
        return sel.mask, sel.cpu_index

    if raw.startswith("0x"):
        req_mask = int(raw, 16)
        eff_mask = req_mask & proc_mask
        if eff_mask == 0:
            raise ValueError(
                f"Requested --cpu-affinity={spec!r} has no CPUs in process affinity mask {hex(proc_mask)}"
            )
        single_cpu = (
            eff_mask.bit_length() - 1 if (eff_mask & (eff_mask - 1)) == 0 else None
        )
        return eff_mask, single_cpu

    cpu_idx = int(raw, 10)
    if cpu_idx < 0:
        raise ValueError(f"Invalid negative --cpu-affinity CPU index: {spec!r}")
    bit = 1 << cpu_idx
    if (proc_mask & bit) == 0:
        raise ValueError(
            f"Requested CPU {cpu_idx} is outside process affinity mask {hex(proc_mask)}"
        )
    return bit, cpu_idx


def resolve_profile_selections(
    core_profile: str,
    cpu_affinity_spec: str,
    p_core_spec: str,
    e_core_spec: str,
    max_sibling_util_pct: float,
) -> List[win_proc.CpuSelection]:
    """Resolve requested core profile(s) into verified `CpuSelection` entries."""
    if sys.platform != "win32" or core_profile == "none":
        return [win_proc.select_core_for_profile("none", max_sibling_util_pct=max_sibling_util_pct)]

    # Explicit legacy --cpu-affinity overrides --core-profile=auto
    aff_raw = cpu_affinity_spec.strip().lower()
    if core_profile == "auto" and aff_raw not in ("", "auto"):
        if aff_raw in ("none", "off", "false", "0x0"):
            return [win_proc.select_core_for_profile("none", max_sibling_util_pct=max_sibling_util_pct)]
        mask, cpu_idx = resolve_cpu_affinity_mask(cpu_affinity_spec)
        if cpu_idx is not None:
            return [
                win_proc.select_core_for_profile(
                    "explicit",
                    explicit_cpu=cpu_idx,
                    max_sibling_util_pct=max_sibling_util_pct,
                )
            ]
        return [
            win_proc.CpuSelection(
                profile="explicit",
                cpu_index=None,
                mask=mask,
                mask_hex=hex(mask) if mask is not None else None,
                efficiency_class=None,
                sibling_cpus=(),
                cpu_util_pct=None,
                sibling_util_pct=None,
                sibling_idle_ok=None,
                max_sibling_util_threshold_pct=max_sibling_util_pct,
            )
        ]

    profiles: List[str]
    if core_profile == "both":
        profiles = ["p_core", "e_core"]
    elif core_profile == "auto":
        profiles = ["p_core"]
    else:
        profiles = [core_profile]

    selections: List[win_proc.CpuSelection] = []
    for prof in profiles:
        if prof == "p_core":
            explicit_p = None if p_core_spec.strip().lower() == "auto" else int(p_core_spec)
            selections.append(
                win_proc.select_core_for_profile(
                    "p_core",
                    explicit_cpu=explicit_p,
                    max_sibling_util_pct=max_sibling_util_pct,
                )
            )
        elif prof == "e_core":
            explicit_e = None if e_core_spec.strip().lower() == "auto" else int(e_core_spec)
            selections.append(
                win_proc.select_core_for_profile(
                    "e_core",
                    explicit_cpu=explicit_e,
                    max_sibling_util_pct=max_sibling_util_pct,
                )
            )
    return selections


def run_checked(
    cmd: Sequence[str],
    *,
    cwd: Path,
    env: Optional[Mapping[str, str]],
    timeout_sec: float,
    label: str,
    cpu_affinity_mask: Optional[int] = None,
) -> Tuple[str, str, float]:
    """Backward-compatible wrapper returning `(stdout, stderr, elapsed_sec)`."""
    res = win_proc.run_process(
        cmd,
        cwd=cwd,
        env=env,
        timeout_sec=timeout_sec,
        label=label,
        cpu_affinity_mask=cpu_affinity_mask,
        measure_job_rss=False,
    )
    return res.stdout, res.stderr, res.elapsed_sec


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


def summarize_samples(
    samples_us: Sequence[float],
    build_artifact: Optional[BuildArtifact] = None,
    *,
    build_sec: float = 0.0,
    affinity_verified: Optional[bool] = None,
    verified_affinity_mask_hex: Optional[str] = None,
) -> Dict[str, object]:
    med = float(statistics.median(samples_us))
    mean = float(statistics.fmean(samples_us))
    stdev = float(statistics.stdev(samples_us)) if len(samples_us) >= 2 else 0.0
    out: Dict[str, object] = {
        "samples_us": [round(x, 4) for x in samples_us],
        "median_us": round(med, 4),
        "min_us": round(min(samples_us), 4),
        "max_us": round(max(samples_us), 4),
        "mean_us": round(mean, 4),
        "stdev_us": round(stdev, 4),
        "cv": round(stdev / med, 4) if med > 0 else 0.0,
        "build_sec": round(build_artifact.build_sec if build_artifact else build_sec, 4),
        "verified": True,
    }
    if build_artifact is not None:
        out["binary_bytes"] = build_artifact.binary_bytes
        out["build_peak_rss_bytes"] = build_artifact.build_peak_rss_bytes
        out["build_peak_process_mem_bytes"] = build_artifact.build_peak_process_mem_bytes
        out["build_peak_job_mem_bytes"] = build_artifact.build_peak_job_mem_bytes
    if affinity_verified is not None:
        out["affinity_verified"] = affinity_verified
    if verified_affinity_mask_hex is not None:
        out["verified_affinity_mask_hex"] = verified_affinity_mask_hex
    return out


def _clean_stem_artifacts(stem: Path) -> None:
    for ext in ("", ".exe", ".obj", ".o", ".pdb", ".ilk", ".lib", ".exp", ".bc", ".ll"):
        cand = Path(f"{stem}{ext}")
        if cand.is_file():
            try:
                cand.unlink()
            except OSError:
                pass


def build_lane_binary(
    *,
    lane: str,
    spec: BenchmarkSpec,
    out_dir: Path,
    cold_build: bool,
    gcc_bin: Optional[Path] = None,
    gcc_env: Optional[Mapping[str, str]] = None,
    clang_bin: Optional[Path] = None,
    msvc_llvm_env: Optional[Mapping[str, str]] = None,
    talqor_bin: Optional[Path] = None,
    thinlto_active: bool = False,
    talqor_extra_flags: Sequence[str] = (),
    timeout_sec: float = 240.0,
    tag_suffix: str = "",
) -> Tuple[BuildArtifact, bool]:
    """Build one `(benchmark, lane)` native executable and measure cold compile + Job RSS.

    Returns `(BuildArtifact, effective_thinlto_active)`.
    """
    exe_suffix = ".exe" if platform.system() == "Windows" else ""
    cpp_dir = AWFY_DIR / "cpp"
    tq_dir = AWFY_DIR / "talqor"
    out_dir.mkdir(parents=True, exist_ok=True)
    name_tag = f"{spec.slug}_{lane}{tag_suffix}"
    stem = out_dir / name_tag
    exe = Path(f"{stem}{exe_suffix}")
    if cold_build:
        _clean_stem_artifacts(stem)

    eff_lto = thinlto_active
    if lane == "gcc_o2":
        assert gcc_bin is not None
        src = source_path("cpp", spec.slug)
        cmd = [str(gcc_bin), "-O2", "-std=c++17", f"-I{cpp_dir}", str(src), "-o", str(exe)]
        res = win_proc.run_process(
            cmd, cwd=cpp_dir, env=gcc_env, timeout_sec=timeout_sec,
            label=f"GCC build {spec.name}", measure_job_rss=True,
        )
    elif lane in ("clang_o2", "clang_o2_lto"):
        assert clang_bin is not None
        src = source_path("cpp", spec.slug)
        flags = ["-O2", "-std=c++17"]
        if lane == "clang_o2_lto":
            flags.extend(["-flto", "-fuse-ld=lld"])
        cmd = [str(clang_bin), *flags, f"-I{cpp_dir}", str(src), "-o", str(exe)]
        res = win_proc.run_process(
            cmd, cwd=cpp_dir, env=msvc_llvm_env, timeout_sec=timeout_sec,
            label=f"{lane} build {spec.name}", measure_job_rss=True,
        )
    elif lane in ("clang_strong_o2", "clang_strong_o2_lto"):
        assert clang_bin is not None
        strong_src = CPP_STRONG_DIR / f"{spec.slug}.cpp"
        if strong_src.is_file():
            src = strong_src
            inc_dir = CPP_STRONG_DIR
        else:
            src = source_path("cpp", spec.slug)
            inc_dir = cpp_dir
        flags = ["-O2", "-std=c++17"]
        if lane == "clang_strong_o2_lto":
            flags.extend(["-flto", "-fuse-ld=lld"])
        cmd = [str(clang_bin), *flags, f"-I{inc_dir}", str(src), "-o", str(exe)]
        res = win_proc.run_process(
            cmd, cwd=inc_dir, env=msvc_llvm_env, timeout_sec=timeout_sec,
            label=f"{lane} build {spec.name}", measure_job_rss=True,
        )
    elif lane == "talqor_llvm_o2":
        assert talqor_bin is not None
        src = source_path("talqor", spec.slug)
        cmd = [str(talqor_bin), "build", str(src), "-O2", "--backend=llvm", "--llvm-opt=O2"]
        if eff_lto:
            cmd.append("--thinlto")
        cmd.extend(talqor_extra_flags)
        cmd.extend(["-o", str(stem)])
        try:
            res = win_proc.run_process(
                cmd, cwd=tq_dir, env=msvc_llvm_env, timeout_sec=timeout_sec,
                label=f"Talqor LLVM build {spec.name}", measure_job_rss=True,
            )
        except RuntimeError as err:
            if eff_lto and "ThinLTO runtime" in str(err):
                print(
                    "  [warn] ThinLTO manifest mismatch on rebuilt compiler; falling back to non-LTO LLVM -O2."
                )
                eff_lto = False
                fallback_cmd = [c for c in cmd if c != "--thinlto"]
                res = win_proc.run_process(
                    fallback_cmd, cwd=tq_dir, env=msvc_llvm_env, timeout_sec=timeout_sec,
                    label=f"Talqor LLVM (non-LTO) build {spec.name}", measure_job_rss=True,
                )
            else:
                raise
    elif lane == "talqor_cranelift_o2":
        assert talqor_bin is not None
        src = source_path("talqor", spec.slug)
        cmd = [
            str(talqor_bin), "build", str(src), "-O2", "--backend=cranelift",
            *talqor_extra_flags, "-o", str(stem),
        ]
        res = win_proc.run_process(
            cmd, cwd=tq_dir, env=msvc_llvm_env, timeout_sec=timeout_sec,
            label=f"Talqor Cranelift build {spec.name}", measure_job_rss=True,
        )
    else:
        raise ValueError(f"Unsupported native build lane: {lane}")

    binary_bytes = exe.stat().st_size if exe.is_file() else 0
    return (
        BuildArtifact(
            exe=exe,
            build_sec=res.elapsed_sec,
            binary_bytes=binary_bytes,
            build_peak_rss_bytes=res.peak_rss_bytes,
            build_peak_process_mem_bytes=res.peak_process_mem_bytes,
            build_peak_job_mem_bytes=res.peak_job_mem_bytes,
            job_object_ok=res.job_object_ok,
        ),
        eff_lto,
    )


def format_us(val: Optional[float]) -> str:
    if val is None or math.isnan(val):
        return "—"
    if val >= 10000.0:
        return f"{val:,.0f}"
    return f"{val:,.1f}"


def _format_mb(b: Optional[int]) -> str:
    if b is None:
        return "n/a"
    return f"{b / (1024.0 * 1024.0):.1f}"


def _ratio_or_dash(num: Optional[float], den: Optional[float]) -> str:
    if num is None or den is None or math.isnan(num) or math.isnan(den) or den <= 0:
        return "—"
    return f"{num / den:.2f}x"


def _compute_profile_geomeans(
    benchmark_rows: Sequence[Mapping[str, object]],
    lane_keys: Sequence[str],
) -> Dict[str, Dict[str, float]]:
    gm_clang: Dict[str, float] = {}
    gm_clang_lto: Dict[str, float] = {}
    gm_strong_lto: Dict[str, float] = {}
    gm_py: Dict[str, float] = {}
    for lk in lane_keys:
        rc = [r["ratio_vs_clang"][lk] for r in benchmark_rows if lk in r.get("ratio_vs_clang", {})]
        rl = [r["ratio_vs_clang_lto"][lk] for r in benchmark_rows if lk in r.get("ratio_vs_clang_lto", {})]
        rs = [
            r["ratio_vs_clang_strong_lto"][lk]
            for r in benchmark_rows
            if lk in r.get("ratio_vs_clang_strong_lto", {})
        ]
        sp = [r["speedup_vs_cpython"][lk] for r in benchmark_rows if lk in r.get("speedup_vs_cpython", {})]
        if rc:
            gm_clang[lk] = round(geomean(rc), 4)
        if rl:
            gm_clang_lto[lk] = round(geomean(rl), 4)
        if rs:
            gm_strong_lto[lk] = round(geomean(rs), 4)
        if sp:
            gm_py[lk] = round(geomean(sp), 4)
    return {
        "geomean_ratio_vs_clang": gm_clang,
        "geomean_ratio_vs_clang_lto": gm_clang_lto,
        "geomean_ratio_vs_clang_strong_lto": gm_strong_lto,
        "geomean_speedup_vs_cpython": gm_py,
    }


def _run_timed_single(
    *,
    lane: str,
    spec: BenchmarkSpec,
    batch: int,
    native_samples: int,
    python_samples: int,
    warmup: int,
    timeout_sec: float,
    built_bins: Mapping[Tuple[str, str], BuildArtifact],
    gcc_env: Optional[Mapping[str, str]],
    msvc_llvm_env: Optional[Mapping[str, str]],
    python_bin: Optional[Path],
    cpu_affinity_mask: Optional[int],
) -> Dict[str, object]:
    cpp_dir = AWFY_DIR / "cpp"
    py_dir = AWFY_DIR / "python"
    tq_dir = AWFY_DIR / "talqor"

    if lane == "cpython":
        assert python_bin is not None
        src = source_path("python", spec.slug)
        py_env = dict(os.environ)
        py_env["PYTHONPATH"] = str(py_dir)
        res = win_proc.run_process(
            [str(python_bin), str(src), str(python_samples), str(warmup), str(batch), str(spec.inner_param)],
            cwd=py_dir, env=py_env, timeout_sec=timeout_sec,
            label=f"CPython run {spec.name}", cpu_affinity_mask=cpu_affinity_mask,
        )
        samples_us = parse_benchmark_output(res.stdout, python_samples, f"CPython {spec.name}")
        return summarize_samples(
            samples_us,
            build_sec=0.0,
            affinity_verified=res.affinity_verified,
            verified_affinity_mask_hex=res.verified_affinity_mask_hex,
        )

    art = built_bins[(spec.slug, lane)]
    if lane == "gcc_o2":
        cwd, env = cpp_dir, gcc_env
    elif lane in ("clang_o2", "clang_o2_lto"):
        cwd, env = cpp_dir, msvc_llvm_env
    elif lane in ("clang_strong_o2", "clang_strong_o2_lto"):
        cwd, env = CPP_STRONG_DIR, msvc_llvm_env
    else:
        cwd, env = tq_dir, msvc_llvm_env

    res = win_proc.run_process(
        [str(art.exe), str(native_samples), str(warmup), str(batch), str(spec.inner_param)],
        cwd=cwd, env=env, timeout_sec=timeout_sec,
        label=f"{lane} run {spec.name}", cpu_affinity_mask=cpu_affinity_mask,
    )
    samples_us = parse_benchmark_output(res.stdout, native_samples, f"{lane} {spec.name}")
    return summarize_samples(
        samples_us,
        build_artifact=art,
        affinity_verified=res.affinity_verified,
        verified_affinity_mask_hex=res.verified_affinity_mask_hex,
    )


def run_profile_suite(
    *,
    selection: win_proc.CpuSelection,
    specs: Sequence[BenchmarkSpec],
    selected_lanes: Sequence[str],
    built_bins: Mapping[Tuple[str, str], BuildArtifact],
    native_samples: int,
    python_samples: int,
    warmup: int,
    rounds: int,
    batch_scale: float,
    timeout_sec: float,
    gcc_env: Optional[Mapping[str, str]],
    msvc_llvm_env: Optional[Mapping[str, str]],
    python_bin: Optional[Path],
) -> Dict[str, object]:
    """Execute cyclic-interleaved timed runs pinned to a single verified core."""
    print(
        f"\n[AWFY] Profile={selection.profile} CPU={selection.cpu_index} "
        f"mask={selection.mask_hex} eff={selection.efficiency_class} "
        f"siblings={list(selection.sibling_cpus)} sibling_util={selection.sibling_util_pct}% "
        f"sibling_idle_ok={selection.sibling_idle_ok}"
    )

    benchmark_rows: List[Dict[str, object]] = []
    for idx, spec in enumerate(specs, start=1):
        batch = max(1, int(round(spec.default_batch * batch_scale)))
        print(
            f"  [{idx}/{len(specs)}] {spec.name} "
            f"(inner={spec.inner_param}, batch={batch}, warmup={warmup}, rounds={rounds})"
        )
        all_samples: Dict[str, List[float]] = {lane: [] for lane in selected_lanes}
        aff_ok_map: Dict[str, bool] = {lane: True for lane in selected_lanes}
        aff_mask_map: Dict[str, Optional[str]] = {lane: None for lane in selected_lanes}

        # Cyclic lane rotation per benchmark + alternating direction per round
        shift = (idx - 1) % max(1, len(selected_lanes))
        base_order = list(selected_lanes[shift:]) + list(selected_lanes[:shift])
        for rnd in range(max(1, rounds)):
            order = base_order if (rnd % 2 == 0) else list(reversed(base_order))
            for lane in order:
                row_res = _run_timed_single(
                    lane=lane,
                    spec=spec,
                    batch=batch,
                    native_samples=native_samples,
                    python_samples=python_samples,
                    warmup=warmup,
                    timeout_sec=timeout_sec,
                    built_bins=built_bins,
                    gcc_env=gcc_env,
                    msvc_llvm_env=msvc_llvm_env,
                    python_bin=python_bin,
                    cpu_affinity_mask=selection.mask,
                )
                all_samples[lane].extend(row_res["samples_us"])
                aff_ok_map[lane] = aff_ok_map[lane] and bool(row_res.get("affinity_verified", True))
                aff_mask_map[lane] = row_res.get("verified_affinity_mask_hex")

        lane_results: Dict[str, Dict[str, object]] = {}
        for lane in selected_lanes:
            art = built_bins.get((spec.slug, lane))
            lane_results[lane] = summarize_samples(
                all_samples[lane],
                build_artifact=art,
                affinity_verified=aff_ok_map[lane],
                verified_affinity_mask_hex=aff_mask_map[lane],
            )
            med = lane_results[lane]["median_us"]
            print(f"      {lane:22s} -> median {med:11.2f} us  [aff_ok={aff_ok_map[lane]}]")

        clang_med = lane_results.get("clang_o2", {}).get("median_us", 0.0)
        clang_lto_med = lane_results.get("clang_o2_lto", {}).get("median_us", 0.0)
        strong_lto_med = lane_results.get("clang_strong_o2_lto", {}).get("median_us", 0.0)
        py_med = lane_results.get("cpython", {}).get("median_us", 0.0)

        benchmark_rows.append(
            {
                "benchmark": spec.name,
                "slug": spec.slug,
                "tier": spec.tier,
                "inner_param": spec.inner_param,
                "batch": batch,
                "expected_checksum": spec.expected_checksum,
                "lanes": lane_results,
                "ratio_vs_clang": {
                    lk: round(lv["median_us"] / clang_med, 4)
                    for lk, lv in lane_results.items() if clang_med > 0
                },
                "ratio_vs_clang_lto": {
                    lk: round(lv["median_us"] / clang_lto_med, 4)
                    for lk, lv in lane_results.items() if clang_lto_med > 0
                },
                "ratio_vs_clang_strong_lto": {
                    lk: round(lv["median_us"] / strong_lto_med, 4)
                    for lk, lv in lane_results.items() if strong_lto_med > 0
                },
                "speedup_vs_cpython": {
                    lk: round(py_med / lv["median_us"], 4)
                    for lk, lv in lane_results.items() if py_med > 0 and lv["median_us"] > 0
                },
            }
        )

    post_sib_util: Optional[float] = None
    post_sib_idle_ok: Optional[bool] = selection.sibling_idle_ok
    if sys.platform == "win32" and selection.sibling_cpus:
        util_after = win_proc.sample_cpu_utilization(window_ms=150)
        vals = [util_after[s] for s in selection.sibling_cpus if s in util_after]
        if vals:
            post_sib_util = round(max(vals), 2)
            post_sib_idle_ok = bool(
                selection.sibling_idle_ok and post_sib_util <= selection.max_sibling_util_threshold_pct
            )

    aff_dict = selection.to_dict()
    aff_dict["sibling_util_pct_post"] = post_sib_util
    aff_dict["sibling_idle_ok_combined"] = post_sib_idle_ok

    summary = _compute_profile_geomeans(benchmark_rows, selected_lanes)
    return {
        "cpu_affinity": aff_dict,
        "benchmarks": benchmark_rows,
        "summary": summary,
    }


def _render_profile_table(
    profile_name: str,
    profile_data: Mapping[str, object],
    selected_lanes: Sequence[str],
    tok_by_slug: Mapping[str, Mapping[str, object]],
    include_tokens: bool = True,
) -> List[str]:
    aff = profile_data["cpu_affinity"]
    rows = profile_data["benchmarks"]
    summary = profile_data["summary"]

    title_map = {
        "p_core": "P-Core (HT Sibling Idle Verification)",
        "e_core": "E-Core (Non-HT)",
    }
    label = title_map.get(profile_name, profile_name)
    sib_note = (
        f", sibling `{aff['sibling_cpus']}` util pre/post=`{aff['sibling_util_pct']}%`/`{aff.get('sibling_util_pct_post')}%` idle_ok=`{aff.get('sibling_idle_ok_combined')}`"
        if aff.get("sibling_cpus")
        else ", non-HT"
    )
    lines: List[str] = [
        f"### {label} — CPU `{aff['cpu_index']}` (`{aff['mask_hex']}`{sib_note})",
        "",
    ]

    lane_headers = {
        "gcc_o2": "GCC `-O2`",
        "clang_o2": "Clang `-O2`",
        "clang_o2_lto": "Clang `-flto`",
        "clang_strong_o2": "Strong `-O2`",
        "clang_strong_o2_lto": "Strong `-flto`",
        "talqor_llvm_o2": "Tq LLVM `-O2`",
        "talqor_cranelift_o2": "Tq CL `-O2`",
        "cpython": "CPython",
    }
    hdr = ["| Benchmark"] + [f"{lane_headers[l]} (us)" for l in selected_lanes]
    aln = ["|---"] + ["---:" for _ in selected_lanes]
    if "talqor_llvm_o2" in selected_lanes and "clang_o2" in selected_lanes:
        hdr.append("Tq / Clang `-O2`")
        aln.append("---:")
    if "talqor_llvm_o2" in selected_lanes and "clang_o2_lto" in selected_lanes:
        hdr.append("Tq / Clang `-flto`")
        aln.append("---:")
    if "talqor_llvm_o2" in selected_lanes and "clang_strong_o2_lto" in selected_lanes:
        hdr.append("Tq / Strong `-flto`")
        aln.append("---:")
    if include_tokens:
        hdr.append("Token `o200k` (Py / Tq / C++)")
        aln.append("---:")

    lines.append(" | ".join(hdr) + " |")
    lines.append(" | ".join(aln) + " |")

    for row in rows:
        lanes = row["lanes"]
        cells = [f"| {row['benchmark']}"]
        for lk in selected_lanes:
            cells.append(format_us(lanes.get(lk, {}).get("median_us", float("nan"))))
        tq_us = lanes.get("talqor_llvm_o2", {}).get("median_us")
        if "talqor_llvm_o2" in selected_lanes and "clang_o2" in selected_lanes:
            cells.append(_ratio_or_dash(tq_us, lanes.get("clang_o2", {}).get("median_us")))
        if "talqor_llvm_o2" in selected_lanes and "clang_o2_lto" in selected_lanes:
            cells.append(_ratio_or_dash(tq_us, lanes.get("clang_o2_lto", {}).get("median_us")))
        if "talqor_llvm_o2" in selected_lanes and "clang_strong_o2_lto" in selected_lanes:
            cells.append(_ratio_or_dash(tq_us, lanes.get("clang_strong_o2_lto", {}).get("median_us")))
        if include_tokens:
            tl = tok_by_slug[row["slug"]]["languages"]
            cells.append(f"{tl['python']['o200k_base']:,} / {tl['talqor']['o200k_base']:,} / {tl['cpp']['o200k_base']:,}")
        lines.append(" | ".join(cells) + " |")

    gm_c = summary["geomean_ratio_vs_clang"]
    gm_l = summary.get("geomean_ratio_vs_clang_lto", {})
    gm_s = summary.get("geomean_ratio_vs_clang_strong_lto", {})
    gm_cells = [f"| **Geomean ({len(rows)})**"]
    for lk in selected_lanes:
        if lk in gm_c:
            gm_cells.append(f"**{gm_c[lk]:.2f}x**")
        elif lk in gm_l:
            gm_cells.append(f"**{gm_l[lk]:.2f}x** (vs flto)")
        elif lk in gm_s:
            gm_cells.append(f"**{gm_s[lk]:.2f}x** (vs strong flto)")
        else:
            gm_cells.append("—")
    if "talqor_llvm_o2" in selected_lanes and "clang_o2" in selected_lanes:
        v = gm_c.get("talqor_llvm_o2")
        gm_cells.append(f"**{v:.2f}x**" if v is not None else "—")
    if "talqor_llvm_o2" in selected_lanes and "clang_o2_lto" in selected_lanes:
        v = gm_l.get("talqor_llvm_o2")
        gm_cells.append(f"**{v:.2f}x**" if v is not None else "—")
    if "talqor_llvm_o2" in selected_lanes and "clang_strong_o2_lto" in selected_lanes:
        v = gm_s.get("talqor_llvm_o2")
        gm_cells.append(f"**{v:.2f}x**" if v is not None else "—")
    if include_tokens:
        gm_cells.append("official `cpp/` only")
    lines.append(" | ".join(gm_cells) + " |")
    lines.append("")
    return lines


def render_compile_table(compile_summary: Mapping[str, Mapping[str, object]]) -> List[str]:
    lines: List[str] = [
        "## 3. Cold Compile Wall-Time & Peak Compiler RSS (per Lane)",
        "",
        "| Lane | Total Cold Build (s) | Median Build (s) | Max Direct RSS (MB) | Max Job Peak Mem (MB) | Median Binary (KB) |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    for lane, info in compile_summary.items():
        lines.append(
            f"| `{lane}` | {info['total_build_sec']:.2f} | {info['median_build_sec']:.2f} | "
            f"{_format_mb(info.get('max_direct_rss_bytes'))} | "
            f"{_format_mb(info.get('max_job_mem_bytes'))} | "
            f"{info['median_binary_bytes'] / 1024.0:.1f} |"
        )
    lines.append("")
    return lines


def render_full_markdown(payload: Dict[str, object]) -> str:
    meta = payload["meta"]
    tokens_report = payload["tokens"]
    tok_by_slug = {r["slug"]: r for r in tokens_report["benchmarks"]}
    selected_lanes: Sequence[str] = meta["selected_lanes"]
    profiles: Mapping[str, Mapping[str, object]] = payload["profiles"]

    lines: List[str] = [
        f"# Are We Fast Yet? ({meta['suite_label']}) — Benchmark & LLM Token Report",
        "",
        f"- **Generated (UTC)**: `{meta['timestamp_utc']}`",
        f"- **Protocol**: cyclic-interleaved per benchmark (`rounds={meta['rounds']}`), in-process median after `{meta['warmup']}` warmup batch (`{meta['native_samples']}` native / `{meta['python_samples']}` Python samples), cold_build=`{meta['cold_build']}`, mandatory checksum verification.",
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

    lines.extend(["", "## 2. Per-Core Performance Summary (Independent Tables)", ""])
    for pname, pdata in profiles.items():
        lines.extend(_render_profile_table(pname, pdata, selected_lanes, tok_by_slug))

    if payload.get("compile_summary"):
        lines.extend(render_compile_table(payload["compile_summary"]))

    lines.append(render_markdown_table(tokens_report).strip())
    lines.append("")
    return "\n".join(lines)


def summarize_compile_metrics(
    built_bins: Mapping[Tuple[str, str], BuildArtifact],
    native_lanes: Sequence[str],
    specs: Sequence[BenchmarkSpec],
) -> Tuple[Dict[str, object], Dict[str, Dict[str, object]]]:
    per_entry: Dict[str, Dict[str, object]] = {}
    summary: Dict[str, Dict[str, object]] = {}
    for lane in native_lanes:
        arts = [built_bins[(s.slug, lane)] for s in specs if (s.slug, lane) in built_bins]
        if not arts:
            continue
        secs = [a.build_sec for a in arts]
        bins = [a.binary_bytes for a in arts]
        directs = [a.build_peak_rss_bytes for a in arts if a.build_peak_rss_bytes is not None]
        jobs = [a.build_peak_job_mem_bytes for a in arts if a.build_peak_job_mem_bytes is not None]
        summary[lane] = {
            "count": len(arts),
            "total_build_sec": round(sum(secs), 4),
            "median_build_sec": round(float(statistics.median(secs)), 4),
            "max_direct_rss_bytes": max(directs) if directs else None,
            "max_job_mem_bytes": max(jobs) if jobs else None,
            "median_binary_bytes": int(statistics.median(bins)),
        }
        per_entry[lane] = {
            s.slug: built_bins[(s.slug, lane)].to_metrics_dict()
            for s in specs if (s.slug, lane) in built_bins
        }
    return per_entry, summary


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
    if any(
        l in selected_lanes
        for l in (
            "clang_o2",
            "clang_o2_lto",
            "clang_strong_o2",
            "clang_strong_o2_lto",
            "talqor_llvm_o2",
            "talqor_cranelift_o2",
        )
    ):
        msvc_llvm_env = load_msvc_llvm_env(vcvars_path, DEFAULT_LLVM_BIN_DIR)

    gcc_bin: Optional[Path] = None
    gcc_env: Optional[Dict[str, str]] = None
    if "gcc_o2" in selected_lanes:
        gcc_bin = resolve_binary(args.gcc_bin, DEFAULT_GCC_BIN, "g++")
        gcc_env = prepend_dir_to_env(os.environ, gcc_bin.parent)
        toolchains["gcc_o2"] = {
            "label": "C++ GCC 16.2 -O2 (upstream)",
            "binary": str(gcc_bin),
            "flags": ["-O2", "-std=c++17"],
            "version": query_version([str(gcc_bin), "--version"], env=gcc_env),
        }

    clang_bin: Optional[Path] = None
    if any(l in selected_lanes for l in ("clang_o2", "clang_o2_lto", "clang_strong_o2", "clang_strong_o2_lto")):
        clang_bin = resolve_binary(args.clang_bin, DEFAULT_CLANG_BIN, "clang++")
        clang_ver = query_version([str(clang_bin), "--version"], env=msvc_llvm_env)
        if "clang_o2" in selected_lanes:
            toolchains["clang_o2"] = {
                "label": "C++ Clang 18.1.8 -O2 (upstream)",
                "binary": str(clang_bin),
                "flags": ["-O2", "-std=c++17"],
                "version": clang_ver,
            }
        if "clang_o2_lto" in selected_lanes:
            toolchains["clang_o2_lto"] = {
                "label": "C++ Clang 18.1.8 -O2 -flto (upstream)",
                "binary": str(clang_bin),
                "flags": ["-O2", "-flto", "-fuse-ld=lld", "-std=c++17"],
                "version": clang_ver,
            }
        if "clang_strong_o2" in selected_lanes:
            toolchains["clang_strong_o2"] = {
                "label": "Strong C++ Clang 18.1.8 -O2 (cpp_strong/)",
                "binary": str(clang_bin),
                "flags": ["-O2", "-std=c++17"],
                "version": clang_ver,
            }
        if "clang_strong_o2_lto" in selected_lanes:
            toolchains["clang_strong_o2_lto"] = {
                "label": "Strong C++ Clang 18.1.8 -O2 -flto (cpp_strong/)",
                "binary": str(clang_bin),
                "flags": ["-O2", "-flto", "-fuse-ld=lld", "-std=c++17"],
                "version": clang_ver,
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

    # 1. Dual-tokenizer & LOC analysis (official `cpp/` strictly untouched!)
    print(f"[AWFY] Computing core LLM token counts ({len(specs)} benchmarks, official cpp/)...")
    tokens_report = compute_token_report(specs)

    # 2a. Compile all native binaries up front with cold-compile + Job Object RSS tracking
    cold_build = not args.warm_build
    native_lanes = [l for l in selected_lanes if l != "cpython"]
    built_bins: Dict[Tuple[str, str], BuildArtifact] = {}
    if native_lanes:
        print(
            f"[AWFY] Building {len(specs)} benchmarks across {len(native_lanes)} native lane(s) "
            f"(cold_build={cold_build})..."
        )
        for spec in specs:
            for lane in native_lanes:
                art, eff_lto = build_lane_binary(
                    lane=lane,
                    spec=spec,
                    out_dir=BUILD_DIR / lane,
                    cold_build=cold_build,
                    gcc_bin=gcc_bin,
                    gcc_env=gcc_env,
                    clang_bin=clang_bin,
                    msvc_llvm_env=msvc_llvm_env,
                    talqor_bin=talqor_bin,
                    thinlto_active=thinlto_active,
                    talqor_extra_flags=talqor_extra_flags,
                    timeout_sec=240.0,
                )
                if lane == "talqor_llvm_o2" and eff_lto != thinlto_active:
                    thinlto_active = eff_lto
                    toolchains["talqor_llvm_o2"]["label"] = f"{talqor_short_version} LLVM -O2"
                    toolchains["talqor_llvm_o2"]["flags"] = [
                        "-O2", "--backend=llvm", "--llvm-opt=O2", *talqor_extra_flags,
                    ]
                built_bins[(spec.slug, lane)] = art

    compile_by_lane, compile_summary = summarize_compile_metrics(built_bins, native_lanes, specs)

    # 2b. Resolve core profile(s) after builds settle so CPU utilization isn't perturbed by compilers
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
        key = sel.profile if sel.profile not in profiles_out else f"{sel.profile}_{sel.cpu_index}"
        profiles_out[key] = run_profile_suite(
            selection=sel,
            specs=specs,
            selected_lanes=selected_lanes,
            built_bins=built_bins,
            native_samples=args.samples,
            python_samples=args.python_samples,
            warmup=args.warmup,
            rounds=args.rounds,
            batch_scale=args.batch_scale,
            timeout_sec=args.timeout,
            gcc_env=gcc_env,
            msvc_llvm_env=msvc_llvm_env,
            python_bin=python_bin,
        )

    primary_profile = next(iter(profiles_out.keys()))
    primary_data = profiles_out[primary_profile]
    primary_summary = primary_data["summary"]

    tq_tok_ratio_tot = float(tokens_report["summary"]["total_ratios_o200k"]["talqor_vs_cpp"])
    tq_clang_gm = primary_summary["geomean_ratio_vs_clang"].get("talqor_llvm_o2", float("nan"))

    suite_label = (
        f"{len(specs)} Microbenchmarks"
        if args.suite == "micro"
        else f"{len(specs)} Benchmarks ({args.suite})"
    )

    payload: Dict[str, object] = {
        "meta": {
            "schema_version": 2,
            "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "suite": args.suite,
            "suite_label": suite_label,
            "benchmark_count": len(specs),
            "selected_lanes": selected_lanes,
            "native_samples": args.samples,
            "python_samples": args.python_samples,
            "warmup": args.warmup,
            "rounds": args.rounds,
            "batch_scale": args.batch_scale,
            "cold_build": cold_build,
            "talqor_short_version": args.title_tag or talqor_short_version,
            "thinlto_active": thinlto_active,
            "talqor_extra_flags": talqor_extra_flags,
            "primary_profile": primary_profile,
            "cpu_affinity": primary_data["cpu_affinity"],
            "host": {
                "system": platform.system(),
                "release": platform.release(),
                "machine": platform.machine(),
            },
            "toolchains": toolchains,
        },
        "summary": {
            **primary_summary,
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
        "compile_by_lane": compile_by_lane,
        "compile_summary": compile_summary,
        "profiles": profiles_out,
        "tokens": tokens_report,
        "benchmarks": primary_data["benchmarks"],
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
