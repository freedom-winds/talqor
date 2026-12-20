#!/usr/bin/env python3
"""Phase 6D Dual-Platform Synthetic Calibration Runner (Zero Data Leakage).

Standardized, pure-stdlib calibration runner for Talqor v1.8.0 Phase 6D
Direction 1 analytical cost model (`T_BR` and `T_SSCC`).

Strict scientific & zero-data-leakage guarantees:
  1. Executes ONLY the 8 synthetic microbenchmark kernels in
     `bench/cost_model/calibration_micros/cal_01..08.tq` — structurally
     refusing any path outside `calibration_micros/` or containing any
     real/external/scale/AWFY benchmark token.
  2. Dual-platform pinned execution (`--platform windows|linux|auto`):
       - Windows Raptor Lake (Intel i7-13700H): non-HT E-core pinning
         (default CPU 18) or explicit P-core with HT-sibling idle check
         via `bench/awfy/win_proc.py`.
       - Native Linux Sapphire Rapids (Intel Xeon Platinum 8470Q):
         physical core pinning (default core 206) via the low-footprint
         C99 `bench/linux_nim_orc/measure_rss_exec.c` wrapper (or `taskset`).
  3. Alternating counterbalanced paired independent OS processes (`n=30`
     repeats by default) for differential kernels (`cal_01..04`, `cal_07`)
     and full-rank `(N, deg, k)` / `k` sweeps (`cal_05..06`, `cal_08`),
     hard-guarding timed builds/runs against instrumentation via
     `stats_paired_ci.assert_uninstrumented_cmd`.
  4. Separate `--runtime-counters-json` verification pass confirming exact
     operation counts, zero-GC isolation, witness counts, and mid-run vs.
     exit-cleanup counter conservation on every kernel.
  5. Writes the exact schema required by `calibration_micros/fit_constants.py`
     inside `calibration_micros/` and invokes `fit_constants.py` to emit
     calibrated machine constants + 10,000-resample bootstrap 95% CIs +
     SHA-256 provenance digest.

Run `--self-test` to validate zero-leakage guards, output parsing, counter
isolation checks, paired scheduling, and end-to-end `fit_constants.py`
constant recovery without compiling or running benchmarks.
"""
from __future__ import annotations

import argparse
import hashlib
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
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

COST_MODEL_DIR = Path(__file__).resolve().parent
CAL_DIR = COST_MODEL_DIR / "calibration_micros"
BENCH_DIR = COST_MODEL_DIR.parent
REPO_ROOT = BENCH_DIR.parent
AWFY_DIR = BENCH_DIR / "awfy"
LINUX_ORC_DIR = BENCH_DIR / "linux_nim_orc"
MANIFEST_PATH = COST_MODEL_DIR / "preregistration_manifest.json"
FIT_SCRIPT = CAL_DIR / "fit_constants.py"
DEFAULT_BUILD_DIR = COST_MODEL_DIR / "build_calibration"

for _p in (str(CAL_DIR), str(BENCH_DIR), str(AWFY_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import fit_constants  # noqa: E402
import stats_paired_ci as spci  # noqa: E402

try:
    import win_proc as _win_proc  # type: ignore[import-not-found]
except Exception:
    _win_proc = None

SCHEMA_VERSION = "phase6d_calibration_raw_v1"
DEFAULT_REPEATS = 30
DEFAULT_WINDOWS_CPU = 18  # Intel i7-13700H non-HT E-core
DEFAULT_LINUX_CPU = 206   # Intel Xeon Platinum 8470Q isolated physical core
DEFAULT_WINDOWS_VCVARS = Path(
    r"C:\Program Files\Microsoft Visual Studio\2022\Enterprise\VC\Auxiliary\Build\vcvars64.bat"
)
DEFAULT_WINDOWS_LLVM_BIN = Path(r"G:\Programs\LLVM\bin")
RSS_WRAPPER_SRC = LINUX_ORC_DIR / "measure_rss_exec.c"

COUNTERS_PREFIX = "RUNTIME_COUNTERS_JSON "
CAL_SAMPLE_RE = re.compile(
    r"^CAL_SAMPLE\s+(\S+)\s+([0-9]+)\s+([0-9]+(?:\.[0-9]+)?)\s+(-?[0-9]+)\s*$"
)
RESULT_VERIFIED_RE = re.compile(r"^RESULT\b.*\bverified=true\b")

ORDERED_KERNELS: Tuple[str, ...] = (
    "cal_01_d_chk",
    "cal_02_d_buf",
    "cal_03_s_chk",
    "cal_04_s_ins",
    "cal_05_scan_br",
    "cal_06_scan_sscc",
    "cal_07_maint",
    "cal_08_gc_fixed",
)

# Assert exact lockstep with fit_constants.ALLOWED_KERNELS at import time.
if frozenset(ORDERED_KERNELS) != fit_constants.ALLOWED_KERNELS:
    raise RuntimeError(
        f"ORDERED_KERNELS drift vs fit_constants.ALLOWED_KERNELS: "
        f"{sorted(ORDERED_KERNELS)} != {sorted(fit_constants.ALLOWED_KERNELS)}"
    )

KERNEL_FILES: Dict[str, str] = {k: f"{k}.tq" for k in ORDERED_KERNELS}

KERNEL_EXPECTED_LABELS: Dict[str, Tuple[str, ...]] = {
    "cal_01_d_chk": ("c_d_chk",),
    "cal_02_d_buf": ("c_d_buf",),
    "cal_03_s_chk": ("c_s_chk",),
    "cal_04_s_ins": ("c_s_ins",),
    "cal_05_scan_br": ("c_scan_BR",),
    "cal_06_scan_sscc": ("c_scan_SSCC",),
    "cal_07_maint": ("c_maint_dense", "c_maint_sparse"),
    "cal_08_gc_fixed": ("c_gc_0",),
}

# Default sweep configurations (full vs --quick).
# Each tuple for cal_05/06 is (n, deg, k); varying n, deg, AND k guarantees a
# well-conditioned rank-3 (V, E, F) design matrix for fit_constants.ols_vef.
SCAN_SWEEP_FULL: Tuple[Tuple[int, int, int], ...] = (
    (16384, 1, 40),
    (16384, 2, 40),
    (16384, 4, 40),
    (65536, 1, 20),
    (65536, 2, 20),
    (65536, 4, 20),
    (262144, 1, 8),
    (262144, 2, 8),
    (262144, 4, 8),
)
SCAN_SWEEP_QUICK: Tuple[Tuple[int, int, int], ...] = (
    (2048, 1, 12),
    (2048, 2, 12),
    (2048, 4, 12),
    (8192, 1, 8),
    (8192, 2, 8),
    (8192, 4, 8),
    (16384, 1, 6),
    (16384, 2, 6),
    (16384, 4, 6),
)

GC0_SWEEP_FULL: Tuple[int, ...] = (16, 64, 256, 1024)
GC0_SWEEP_QUICK: Tuple[int, ...] = (16, 64, 256)


@dataclass(frozen=True)
class CalBuildSpec:
    lane_id: str
    cycle_collector: str
    extra_flags: Tuple[str, ...] = ()


CAL_LANES: Dict[str, CalBuildSpec] = {
    "br_fixed": CalBuildSpec(
        lane_id="br_fixed",
        cycle_collector="br-fixed",
    ),
    "sscc": CalBuildSpec(
        lane_id="sscc",
        cycle_collector="sscc",
    ),
    "sscc_none": CalBuildSpec(
        lane_id="sscc_none",
        cycle_collector="sscc",
        extra_flags=("--no-sscc-elision",),
    ),
    "sscc_full": CalBuildSpec(
        lane_id="sscc_full",
        cycle_collector="sscc",
        extra_flags=("--sscc-elision=full",),
    ),
    "sscc_fvs": CalBuildSpec(
        lane_id="sscc_fvs",
        cycle_collector="sscc",
        extra_flags=("--sscc-compress-fvs",),
    ),
}


# ---------------------------------------------------------------------------
# Zero-data-leakage guards & kernel provenance
# ---------------------------------------------------------------------------

def resolve_kernel_source(kernel_name: str) -> Path:
    """Resolve and leakage-check a calibration kernel source file."""
    if kernel_name not in KERNEL_FILES:
        raise ValueError(
            f"DATA LEAKAGE GUARD: unknown calibration kernel '{kernel_name}' "
            f"(allowed: {list(ORDERED_KERNELS)})"
        )
    src = (CAL_DIR / KERNEL_FILES[kernel_name]).resolve()
    fit_constants.assert_zero_leakage_path(src)
    if not src.is_file():
        raise FileNotFoundError(f"Calibration kernel missing: {src}")
    return src


def assert_valid_raw_output_path(path: Path) -> Path:
    """Ensure raw calibration JSON resides inside calibration_micros/ with no forbidden tokens."""
    resolved = path.resolve()
    fit_constants.assert_zero_leakage_path(resolved)
    if resolved.suffix.lower() != ".json":
        raise ValueError(f"Calibration raw output must be a .json file, got: {resolved}")
    return resolved


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def collect_kernel_provenance(*, strict_manifest: bool = False) -> Dict[str, object]:
    """Compute SHA-256 digests of all 8 synthetic kernels and compare against manifest."""
    manifest_hashes: Dict[str, str] = {}
    if MANIFEST_PATH.is_file():
        manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
        for fname, meta in manifest.get("locked_calibration_kernels", {}).items():
            if isinstance(meta, dict) and "sha256" in meta:
                manifest_hashes[fname] = str(meta["sha256"])

    entries: Dict[str, Dict[str, object]] = {}
    mismatches: List[str] = []
    for kname in ORDERED_KERNELS:
        src = resolve_kernel_source(kname)
        digest = sha256_file(src)
        expected = manifest_hashes.get(src.name)
        matches_manifest = (expected == digest) if expected is not None else None
        if matches_manifest is False:
            mismatches.append(src.name)
        entries[kname] = {
            "file": src.name,
            "bytes": src.stat().st_size,
            "sha256": digest,
            "manifest_sha256": expected,
            "matches_manifest": matches_manifest,
        }

    if strict_manifest and mismatches:
        raise RuntimeError(
            f"Kernel SHA-256 mismatch vs {MANIFEST_PATH.name} for: {', '.join(mismatches)}"
        )

    return {
        "manifest_path": str(MANIFEST_PATH.relative_to(REPO_ROOT).as_posix())
        if MANIFEST_PATH.is_file()
        else None,
        "all_match_manifest": len(mismatches) == 0 and bool(manifest_hashes),
        "manifest_mismatches": mismatches,
        "kernels": entries,
    }


def exact_scan_edges(n: int, deg: int) -> int:
    """Exact edge count matching cal_05_scan_br.tq and cal_06_scan_sscc.tq."""
    e = n
    if deg >= 2 and n > 7:
        e += n - 7
    if deg >= 4 and n > 31:
        e += n - 31
    if deg >= 4 and n > 127:
        e += n - 127
    return e


# ---------------------------------------------------------------------------
# Platform, environment, compiler & RSS wrapper utilities
# ---------------------------------------------------------------------------

def detect_platform(requested: str) -> str:
    if requested != "auto":
        return requested
    if os.name == "nt" or sys.platform.startswith("win"):
        return "windows"
    return "linux"


def detect_cpu_model(plat: str) -> str:
    if plat == "linux":
        cpuinfo = Path("/proc/cpuinfo")
        if cpuinfo.is_file():
            for line in cpuinfo.read_text(encoding="utf-8", errors="replace").splitlines():
                if line.lower().startswith("model name") and ":" in line:
                    return line.split(":", 1)[1].strip()
    if plat == "windows":
        try:
            cp = subprocess.run(
                [
                    "powershell",
                    "-NoProfile",
                    "-Command",
                    "(Get-CimInstance Win32_Processor | Select-Object -First 1 -ExpandProperty Name)",
                ],
                capture_output=True,
                text=True,
                timeout=10,
                check=False,
            )
            name = cp.stdout.strip()
            if name:
                return name
        except Exception:
            pass
    return platform.processor() or platform.machine() or "unknown"


def default_platform_tag(plat: str, cpu_model: str) -> str:
    low = cpu_model.lower()
    if plat == "windows":
        if "13700" in low:
            return "win_raptorlake"
        return "windows_x64"
    if "8470" in low or "sapphire" in low:
        return "linux_xeon8470q"
    return f"linux_{platform.machine().lower() or 'x64'}"


def load_windows_msvc_llvm_env(
    vcvars_path: Path,
    llvm_bin_dir: Path = DEFAULT_WINDOWS_LLVM_BIN,
) -> Dict[str, str]:
    env = dict(os.environ)
    if vcvars_path.is_file():
        cmd = f'call "{vcvars_path}" >nul && set'
        cp = subprocess.run(
            ["cmd", "/c", cmd],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=60,
            check=False,
        )
        if cp.returncode == 0:
            for line in cp.stdout.splitlines():
                if "=" in line:
                    k, v = line.split("=", 1)
                    if k:
                        env[k] = v
    if llvm_bin_dir.is_dir():
        cur_path = env.get("PATH") or env.get("Path") or ""
        if str(llvm_bin_dir).lower() not in cur_path.lower():
            env["PATH"] = f"{llvm_bin_dir};{cur_path}"
        env.setdefault("LLVM_SYS_180_PREFIX", str(llvm_bin_dir.parent))
    return env


def resolve_talqor_bin(plat: str, explicit: Optional[Path]) -> Path:
    if explicit is not None:
        if not explicit.is_file():
            raise FileNotFoundError(f"Explicit --talqor-bin not found: {explicit}")
        return explicit.resolve()
    exe_name = "talqor.exe" if plat == "windows" else "talqor"
    candidates = [
        REPO_ROOT / "target" / "release" / exe_name,
        REPO_ROOT / "target" / "debug" / exe_name,
    ]
    for cand in candidates:
        if cand.is_file():
            return cand.resolve()
    which = shutil.which(exe_name)
    if which:
        return Path(which).resolve()
    raise FileNotFoundError(
        f"Unable to locate {exe_name}. Build with `cargo build --release --features llvm` "
        f"or pass --talqor-bin."
    )


def query_talqor_version(talqor_bin: Path, env: Mapping[str, str]) -> str:
    try:
        cp = subprocess.run(
            [str(talqor_bin), "--version"],
            capture_output=True,
            text=True,
            env=dict(env),
            timeout=15,
            check=False,
        )
        out = (cp.stdout or cp.stderr or "").strip()
        if out:
            return out.splitlines()[0].strip()
    except Exception:
        pass
    return "1.8.0"


def build_linux_rss_wrapper(
    build_dir: Path,
    explicit_bin: Optional[Path],
    env: Mapping[str, str],
) -> Optional[Path]:
    if explicit_bin is not None:
        if not explicit_bin.is_file():
            raise FileNotFoundError(f"--rss-wrapper-bin not found: {explicit_bin}")
        return explicit_bin.resolve()
    if not RSS_WRAPPER_SRC.is_file():
        return None
    out_bin = build_dir / "measure_rss_exec"
    if out_bin.is_file() and out_bin.stat().st_mtime >= RSS_WRAPPER_SRC.stat().st_mtime:
        return out_bin
    build_dir.mkdir(parents=True, exist_ok=True)
    cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    if cc is None:
        return None
    cp = subprocess.run(
        [cc, "-O2", "-std=c99", "-Wall", "-Wextra", str(RSS_WRAPPER_SRC), "-o", str(out_bin)],
        env=dict(env),
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    if cp.returncode != 0:
        raise RuntimeError(f"Failed to compile {RSS_WRAPPER_SRC}:\n{cp.stderr}")
    return out_bin


# ---------------------------------------------------------------------------
# Output & counter parsing
# ---------------------------------------------------------------------------

def parse_cal_output(
    stdout: str,
    *,
    kernel_name: str,
    expected_samples: int = 1,
    expected_label: Optional[str] = None,
) -> Tuple[int, float, int]:
    """Parse CAL_SAMPLE and RESULT verified=true lines from a calibration kernel.

    Returns (ops, elapsed_ns_median, checksum) across the last `expected_samples`
    CAL_SAMPLE rows emitted by the process.
    """
    allowed_labels = KERNEL_EXPECTED_LABELS.get(kernel_name, ())
    rows: List[Tuple[str, int, float, int]] = []
    verified = False

    for raw_line in stdout.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        m = CAL_SAMPLE_RE.match(line)
        if m:
            lbl = m.group(1)
            ops = int(m.group(2))
            ns = float(m.group(3))
            chk = int(m.group(4))
            if allowed_labels and lbl not in allowed_labels:
                raise RuntimeError(
                    f"{kernel_name}: unexpected CAL_SAMPLE label '{lbl}' "
                    f"(expected one of {allowed_labels})"
                )
            if expected_label is not None and lbl != expected_label:
                raise RuntimeError(
                    f"{kernel_name}: CAL_SAMPLE label '{lbl}' != expected '{expected_label}'"
                )
            if ops <= 0 or ns < 0.0:
                raise RuntimeError(
                    f"{kernel_name}: invalid CAL_SAMPLE ops={ops}, elapsed_ns={ns}"
                )
            rows.append((lbl, ops, ns, chk))
            continue
        if RESULT_VERIFIED_RE.match(line):
            verified = True

    if not verified:
        raise RuntimeError(f"{kernel_name}: stdout missing 'RESULT ... verified=true':\n{stdout}")
    if len(rows) < expected_samples:
        raise RuntimeError(
            f"{kernel_name}: emitted {len(rows)} CAL_SAMPLE lines, expected >= {expected_samples}:\n{stdout}"
        )

    measured = rows[-expected_samples:]
    ops_set = {r[1] for r in measured}
    if len(ops_set) != 1:
        raise RuntimeError(f"{kernel_name}: inconsistent ops across inner samples: {sorted(ops_set)}")
    ops = measured[0][1]
    med_ns = float(statistics.median(r[2] for r in measured))
    checksum = measured[-1][3]
    return ops, med_ns, checksum


def extract_runtime_counters_json(stderr: str) -> Dict[str, object]:
    for line in reversed(stderr.splitlines()):
        stripped = line.strip()
        if stripped.startswith(COUNTERS_PREFIX):
            raw = stripped[len(COUNTERS_PREFIX):].strip()
            parsed = json.loads(raw)
            if not isinstance(parsed, dict):
                raise RuntimeError("RUNTIME_COUNTERS_JSON payload is not a JSON object")
            return parsed
    raise RuntimeError(f"Missing '{COUNTERS_PREFIX}' line in stderr:\n{stderr}")


# ---------------------------------------------------------------------------
# Building & running pinned single processes
# ---------------------------------------------------------------------------

def build_kernel_binary(
    kernel_name: str,
    lane: CalBuildSpec,
    *,
    plat: str,
    build_dir: Path,
    talqor_bin: Path,
    env: Mapping[str, str],
    llvm_opt: str,
    use_thinlto: bool,
    counters: bool,
    timeout_sec: float,
) -> Tuple[Path, bool]:
    """Compile a calibration kernel; returns (exe_path, thinlto_used)."""
    src = resolve_kernel_source(kernel_name)
    build_dir.mkdir(parents=True, exist_ok=True)
    ext = ".exe" if plat == "windows" else ""
    suffix = "_counters" if counters else ""
    exe = build_dir / f"{kernel_name}_{lane.lane_id}{suffix}{ext}"

    def _make_cmd(thinlto: bool) -> List[str]:
        cmd = [
            str(talqor_bin),
            "build",
            str(src),
            "--backend=llvm",
            "-O2",
            f"--llvm-opt={llvm_opt}",
            f"--cycle-collector={lane.cycle_collector}",
            *lane.extra_flags,
        ]
        if thinlto:
            cmd.append("--thinlto")
        cmd.extend(["-o", str(exe)])
        if counters:
            cmd.append("--runtime-counters-json")
        else:
            spci.assert_uninstrumented_cmd(
                cmd, label=f"timed calibration build {kernel_name}/{lane.lane_id}"
            )
        return cmd

    cmd = _make_cmd(use_thinlto)
    cp = subprocess.run(
        cmd,
        cwd=str(REPO_ROOT),
        env=dict(env),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout_sec,
        check=False,
    )
    thinlto_used = use_thinlto
    if cp.returncode != 0 and use_thinlto:
        # Clean fallback if ThinLTO bitcode runtime is unavailable on this toolchain.
        fallback_cmd = _make_cmd(False)
        cp2 = subprocess.run(
            fallback_cmd,
            cwd=str(REPO_ROOT),
            env=dict(env),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_sec,
            check=False,
        )
        if cp2.returncode == 0:
            thinlto_used = False
            cp = cp2
    if cp.returncode != 0 or not exe.is_file():
        raise RuntimeError(
            f"Build failed for {kernel_name}/{lane.lane_id} (counters={counters}, rc={cp.returncode}):\n"
            f"CMD: {' '.join(cmd)}\nSTDOUT:\n{cp.stdout}\nSTDERR:\n{cp.stderr}"
        )
    return exe, thinlto_used


def run_pinned_kernel(
    exe: Path,
    cli_args: Sequence[str],
    *,
    plat: str,
    env: Mapping[str, str],
    timeout_sec: float,
    expect_counters: bool,
    win_cpu_mask: Optional[int],
    linux_cpu_id: Optional[int],
    linux_rss_wrapper: Optional[Path],
) -> Tuple[str, str, Optional[int], bool]:
    """Run one pinned calibration process. Returns (stdout, stderr, peak_rss_kb, affinity_ok)."""
    target_cmd = [str(exe), *cli_args]
    if not expect_counters:
        spci.assert_uninstrumented_cmd(target_cmd, label=f"timed calibration run {exe.name}")

    peak_rss_kb: Optional[int] = None
    affinity_ok = True

    if plat == "windows" and _win_proc is not None:
        res = _win_proc.run_process(
            target_cmd,
            cwd=CAL_DIR,
            env=env,
            timeout_sec=timeout_sec,
            label=f"cal {exe.name}",
            cpu_affinity_mask=win_cpu_mask,
            measure_job_rss=False,
        )
        if res.returncode != 0:
            raise RuntimeError(
                f"Calibration run failed (rc={res.returncode}): {' '.join(target_cmd)}\n"
                f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
            )
        if res.peak_rss_bytes is not None:
            peak_rss_kb = int(round(res.peak_rss_bytes / 1024.0))
        affinity_ok = bool(res.affinity_verified)
        return res.stdout, res.stderr, peak_rss_kb, affinity_ok

    if plat == "linux" and linux_rss_wrapper is not None:
        with tempfile.TemporaryDirectory(prefix="talqor_6d_cal_") as meta_dir:
            meta_path = Path(meta_dir) / "meta.json"
            cmd = [str(linux_rss_wrapper), "--meta-file", str(meta_path)]
            if linux_cpu_id is not None:
                cmd.extend(["--core", str(linux_cpu_id)])
            cmd.extend(["--", *target_cmd])
            cp = subprocess.run(
                cmd,
                cwd=str(CAL_DIR),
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
                    f"Calibration run failed (rc={rc}): {' '.join(target_cmd)}\n"
                    f"STDOUT:\n{cp.stdout}\nSTDERR:\n{cp.stderr}"
                )
            peak_rss_kb = int(rss_meta.get("ru_maxrss_kb", -1))
            return cp.stdout, cp.stderr, peak_rss_kb, True

    cmd = (
        ["taskset", "-c", str(linux_cpu_id), *target_cmd]
        if (plat == "linux" and linux_cpu_id is not None and shutil.which("taskset"))
        else target_cmd
    )
    cp = subprocess.run(
        cmd,
        cwd=str(CAL_DIR),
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
            f"Calibration run failed (rc={cp.returncode}): {' '.join(cmd)}\n"
            f"STDOUT:\n{cp.stdout}\nSTDERR:\n{cp.stderr}"
        )
    return cp.stdout, cp.stderr, peak_rss_kb, affinity_ok


# ---------------------------------------------------------------------------
# Mechanistic counter isolation verification (separate instrumented runs)
# ---------------------------------------------------------------------------

def _ci(counters: Mapping[str, object], key: str, default: int = 0) -> int:
    val = counters.get(key, default)
    return int(val) if isinstance(val, (int, float)) else default


def check_kernel_isolation(
    kernel_name: str,
    lane_counters: Mapping[str, Mapping[str, object]],
    params: Mapping[str, int],
) -> Tuple[bool, List[str], Dict[str, object]]:
    """Verify exact mechanistic isolation & op counts for a calibration kernel.

    Returns (passed, error_messages, summary_dict).
    """
    errs: List[str] = []
    summary: Dict[str, object] = {}

    if kernel_name == "cal_01_d_chk":
        br = lane_counters["br_fixed"]
        ss = lane_counters["sscc"]
        ops = int(params["ops"])
        pool_p = int(params.get("p", 256))
        if _ci(br, "gc_collects") != 0:
            errs.append(f"br_fixed gc_collects={_ci(br, 'gc_collects')} != 0")
        if _ci(ss, "gc_collects") != 0:
            errs.append(f"sscc gc_collects={_ci(ss, 'gc_collects')} != 0")
        if _ci(ss, "purple_enqueued") != 0:
            errs.append(f"sscc purple_enqueued={_ci(ss, 'purple_enqueued')} != 0")
        if _ci(br, "arc_decref_nonzero") < ops:
            errs.append(f"br_fixed arc_decref_nonzero={_ci(br, 'arc_decref_nonzero')} < ops={ops}")
        if _ci(br, "purple_enqueued") < pool_p:
            errs.append(f"br_fixed purple_enqueued={_ci(br, 'purple_enqueued')} < pool_p={pool_p}")
        if _ci(br, "purple_already_buffered") < max(0, ops - pool_p):
            errs.append(
                f"br_fixed purple_already_buffered={_ci(br, 'purple_already_buffered')} "
                f"< {max(0, ops - pool_p)}"
            )
        summary = {
            "ops": ops,
            "br_arc_decref_nonzero": _ci(br, "arc_decref_nonzero"),
            "br_purple_enqueued": _ci(br, "purple_enqueued"),
            "br_purple_already_buffered": _ci(br, "purple_already_buffered"),
            "br_gc_collects": _ci(br, "gc_collects"),
            "sscc_gc_collects": _ci(ss, "gc_collects"),
            "sscc_purple_enqueued": _ci(ss, "purple_enqueued"),
        }

    elif kernel_name == "cal_02_d_buf":
        br = lane_counters["br_fixed"]
        ss = lane_counters["sscc"]
        ops = int(params["ops"])
        if _ci(br, "gc_collects") != 0:
            errs.append(f"br_fixed gc_collects={_ci(br, 'gc_collects')} != 0")
        if _ci(ss, "gc_collects") != 0:
            errs.append(f"sscc gc_collects={_ci(ss, 'gc_collects')} != 0")
        if _ci(ss, "purple_enqueued") != 0:
            errs.append(f"sscc purple_enqueued={_ci(ss, 'purple_enqueued')} != 0")
        if _ci(br, "purple_enqueued") < ops:
            errs.append(f"br_fixed purple_enqueued={_ci(br, 'purple_enqueued')} < ops={ops}")
        summary = {
            "ops": ops,
            "br_purple_enqueued": _ci(br, "purple_enqueued"),
            "br_purple_unbuffered_on_free": _ci(br, "purple_unbuffered_on_free"),
            "br_gc_collects": _ci(br, "gc_collects"),
            "sscc_purple_enqueued": _ci(ss, "purple_enqueued"),
            "sscc_gc_collects": _ci(ss, "gc_collects"),
        }

    elif kernel_name == "cal_03_s_chk":
        none_c = lane_counters["sscc_none"]
        full_c = lane_counters["sscc_full"]
        ops = int(params["ops"])
        for tag, c in (("sscc_none", none_c), ("sscc_full", full_c)):
            if _ci(c, "gc_collects") != 0:
                errs.append(f"{tag} gc_collects={_ci(c, 'gc_collects')} != 0")
            if _ci(c, "purple_enqueued") != 0:
                errs.append(f"{tag} purple_enqueued={_ci(c, 'purple_enqueued')} != 0")
        b_none = _ci(none_c, "sscc_barriers_emitted")
        b_full = _ci(full_c, "sscc_barriers_emitted")
        d_none = _ci(none_c, "sscc_dyn_barriers_executed")
        d_full = _ci(full_c, "sscc_dyn_barriers_executed")
        w_none = _ci(none_c, "sscc_witnesses_inserted")
        w_full = _ci(full_c, "sscc_witnesses_inserted")
        if not (b_none > b_full or d_none > d_full or w_none > w_full):
            errs.append(
                f"cal_03_s_chk failed barrier isolation: emitted({b_none} vs {b_full}), "
                f"dyn({d_none} vs {d_full}), witnesses({w_none} vs {w_full})"
            )
        summary = {
            "ops": ops,
            "none_barriers_emitted": b_none,
            "full_barriers_emitted": b_full,
            "none_dyn_barriers": d_none,
            "full_dyn_barriers": d_full,
            "none_witnesses_inserted": w_none,
            "full_witnesses_inserted": w_full,
        }

    elif kernel_name == "cal_04_s_ins":
        none_c = lane_counters["sscc_none"]
        full_c = lane_counters["sscc_full"]
        ops = int(params["ops"])
        for tag, c in (("sscc_none", none_c), ("sscc_full", full_c)):
            if _ci(c, "gc_collects") != 0:
                errs.append(f"{tag} gc_collects={_ci(c, 'gc_collects')} != 0")
            if _ci(c, "purple_enqueued") != 0:
                errs.append(f"{tag} purple_enqueued={_ci(c, 'purple_enqueued')} != 0")
        w_none = _ci(none_c, "sscc_witnesses_inserted")
        w_full = _ci(full_c, "sscc_witnesses_inserted")
        if w_none < ops:
            errs.append(f"sscc_none sscc_witnesses_inserted={w_none} < ops={ops}")
        if w_full != 0:
            errs.append(f"sscc_full sscc_witnesses_inserted={w_full} != 0")
        summary = {
            "ops": ops,
            "none_witnesses_inserted": w_none,
            "full_witnesses_inserted": w_full,
            "none_unbuffered_on_arc_free": _ci(none_c, "sscc_witness_unbuffered_on_arc_free"),
        }

    elif kernel_name == "cal_05_scan_br":
        br = lane_counters["br_fixed"]
        n = int(params["n"])
        deg = int(params["deg"])
        k = int(params["k"])
        min_nodes = 2 * k * n
        mid_c = _ci(br, "gc_midrun_collects")
        exit_c = _ci(br, "gc_exit_cleanup_collects")
        tot_c = _ci(br, "gc_collects")
        mid_t = _ci(br, "gc_midrun_time_ns")
        exit_t = _ci(br, "gc_exit_cleanup_time_ns")
        tot_t = _ci(br, "gc_time_ns")
        if _ci(br, "gc_cycles_reclaimed") != 0:
            errs.append(f"br_fixed gc_cycles_reclaimed={_ci(br, 'gc_cycles_reclaimed')} != 0")
        if tot_c < k:
            errs.append(f"br_fixed gc_collects={tot_c} < k={k}")
        if mid_c + exit_c != tot_c:
            errs.append(f"br_fixed mid({mid_c}) + exit({exit_c}) != gc_collects({tot_c})")
        if mid_t + exit_t != tot_t:
            errs.append(f"br_fixed mid_ns({mid_t}) + exit_ns({exit_t}) != gc_time_ns({tot_t})")
        if _ci(br, "total_nodes_visited") < min_nodes:
            errs.append(
                f"br_fixed total_nodes_visited={_ci(br, 'total_nodes_visited')} < 2*k*n={min_nodes}"
            )
        summary = {
            "n": n,
            "deg": deg,
            "k": k,
            "expected_min_nodes": min_nodes,
            "total_nodes_visited": _ci(br, "total_nodes_visited"),
            "total_edges_visited": _ci(br, "total_edges_visited"),
            "gc_collects": tot_c,
            "gc_midrun_collects": mid_c,
            "gc_exit_cleanup_collects": exit_c,
            "gc_cycles_reclaimed": _ci(br, "gc_cycles_reclaimed"),
        }

    elif kernel_name == "cal_06_scan_sscc":
        ss = lane_counters["sscc"]
        n = int(params["n"])
        deg = int(params["deg"])
        k = int(params["k"])
        min_nodes = 3 * k * n
        mid_c = _ci(ss, "gc_midrun_collects")
        exit_c = _ci(ss, "gc_exit_cleanup_collects")
        tot_c = _ci(ss, "gc_collects")
        mid_t = _ci(ss, "gc_midrun_time_ns")
        exit_t = _ci(ss, "gc_exit_cleanup_time_ns")
        tot_t = _ci(ss, "gc_time_ns")
        if _ci(ss, "purple_enqueued") != 0:
            errs.append(f"sscc purple_enqueued={_ci(ss, 'purple_enqueued')} != 0")
        if _ci(ss, "gc_cycles_reclaimed") != 0:
            errs.append(f"sscc gc_cycles_reclaimed={_ci(ss, 'gc_cycles_reclaimed')} != 0")
        if tot_c < k:
            errs.append(f"sscc gc_collects={tot_c} < k={k}")
        if mid_c + exit_c != tot_c:
            errs.append(f"sscc mid({mid_c}) + exit({exit_c}) != gc_collects({tot_c})")
        if mid_t + exit_t != tot_t:
            errs.append(f"sscc mid_ns({mid_t}) + exit_ns({exit_t}) != gc_time_ns({tot_t})")
        if _ci(ss, "sscc_s_old_peak") != 1:
            errs.append(f"sscc sscc_s_old_peak={_ci(ss, 'sscc_s_old_peak')} != 1 (pure M_W=1 violated)")
        if _ci(ss, "total_nodes_visited") < min_nodes:
            errs.append(
                f"sscc total_nodes_visited={_ci(ss, 'total_nodes_visited')} < 3*k*n={min_nodes}"
            )
        summary = {
            "n": n,
            "deg": deg,
            "k": k,
            "expected_min_nodes": min_nodes,
            "sscc_s_old_peak": _ci(ss, "sscc_s_old_peak"),
            "total_nodes_visited": _ci(ss, "total_nodes_visited"),
            "total_edges_visited": _ci(ss, "total_edges_visited"),
            "gc_collects": tot_c,
            "gc_midrun_collects": mid_c,
            "gc_exit_cleanup_collects": exit_c,
            "gc_cycles_reclaimed": _ci(ss, "gc_cycles_reclaimed"),
        }

    elif kernel_name == "cal_07_maint":
        dense_c = lane_counters["sscc_dense"]
        sparse_c = lane_counters["sscc_sparse"]
        n = int(params["n"])
        k = int(params["k"])
        for tag, c in (("sscc_dense", dense_c), ("sscc_sparse", sparse_c)):
            if _ci(c, "purple_enqueued") != 0:
                errs.append(f"{tag} purple_enqueued={_ci(c, 'purple_enqueued')} != 0")
            if _ci(c, "gc_cycles_reclaimed") != 0:
                errs.append(f"{tag} gc_cycles_reclaimed={_ci(c, 'gc_cycles_reclaimed')} != 0")
        s_old_sparse = _ci(sparse_c, "sscc_s_old_peak")
        s_old_dense = _ci(dense_c, "sscc_s_old_peak")
        if s_old_sparse != 1:
            errs.append(f"sscc_sparse sscc_s_old_peak={s_old_sparse} != 1")
        if s_old_dense != n:
            errs.append(f"sscc_dense sscc_s_old_peak={s_old_dense} != n={n}")
        v_dense = _ci(dense_c, "total_nodes_visited")
        v_sparse = _ci(sparse_c, "total_nodes_visited")
        if v_dense != v_sparse:
            errs.append(
                f"cal_07_maint exact (V,E) cancellation violated: "
                f"dense total_nodes_visited={v_dense} != sparse={v_sparse}"
            )
        summary = {
            "n": n,
            "k": k,
            "sparse_s_old_peak": s_old_sparse,
            "dense_s_old_peak": s_old_dense,
            "sparse_nodes_visited": v_sparse,
            "dense_nodes_visited": v_dense,
            "dense_witness_maint_ops": _ci(dense_c, "sscc_witness_maint_ops"),
            "sparse_witness_maint_ops": _ci(sparse_c, "sscc_witness_maint_ops"),
        }

    elif kernel_name == "cal_08_gc_fixed":
        br = lane_counters["br_fixed"]
        ss = lane_counters["sscc"]
        k = int(params["k"])
        if _ci(ss, "purple_enqueued") != 0:
            errs.append(f"sscc purple_enqueued={_ci(ss, 'purple_enqueued')} != 0")
        for tag, c in (("br_fixed", br), ("sscc", ss)):
            mid_c = _ci(c, "gc_midrun_collects")
            exit_c = _ci(c, "gc_exit_cleanup_collects")
            tot_c = _ci(c, "gc_collects")
            if tot_c < k:
                errs.append(f"{tag} gc_collects={tot_c} < k={k}")
            if mid_c + exit_c != tot_c:
                errs.append(f"{tag} mid({mid_c}) + exit({exit_c}) != gc_collects({tot_c})")
            mid_t = _ci(c, "gc_midrun_time_ns")
            exit_t = _ci(c, "gc_exit_cleanup_time_ns")
            tot_t = _ci(c, "gc_time_ns")
            if mid_t + exit_t != tot_t:
                errs.append(f"{tag} mid_ns({mid_t}) + exit_ns({exit_t}) != gc_time_ns({tot_t})")
        summary = {
            "k": k,
            "br_gc_collects": _ci(br, "gc_collects"),
            "br_midrun_collects": _ci(br, "gc_midrun_collects"),
            "br_exit_cleanup_collects": _ci(br, "gc_exit_cleanup_collects"),
            "sscc_gc_collects": _ci(ss, "gc_collects"),
            "sscc_midrun_collects": _ci(ss, "gc_midrun_collects"),
            "sscc_exit_cleanup_collects": _ci(ss, "gc_exit_cleanup_collects"),
        }
    else:
        errs.append(f"Unknown kernel for isolation verification: {kernel_name}")

    return (len(errs) == 0), errs, summary


# ---------------------------------------------------------------------------
# Calibration suite execution
# ---------------------------------------------------------------------------

def run_paired_kernel(
    kernel_name: str,
    lane_a_key: str,
    exe_a: Path,
    args_a: Sequence[str],
    label_a: str,
    lane_b_key: str,
    exe_b: Path,
    args_b: Sequence[str],
    label_b: str,
    *,
    repeats: int,
    inner_samples: int,
    plat: str,
    env: Mapping[str, str],
    timeout_sec: float,
    win_cpu_mask: Optional[int],
    linux_cpu_id: Optional[int],
    linux_rss_wrapper: Optional[Path],
) -> Dict[str, List[Dict[str, object]]]:
    """Execute `repeats` counterbalanced paired processes for a differential kernel."""
    schedule = spci.build_paired_schedule(
        ["A", "B"], repeats, order="counterbalanced", allow_underpowered=True
    )
    rows_a: List[Optional[Dict[str, object]]] = [None] * repeats
    rows_b: List[Optional[Dict[str, object]]] = [None] * repeats

    for slot in schedule:
        pair_idx = slot.pair_index
        if slot.config_id == "A":
            stdout, _, rss_kb, aff_ok = run_pinned_kernel(
                exe_a,
                args_a,
                plat=plat,
                env=env,
                timeout_sec=timeout_sec,
                expect_counters=False,
                win_cpu_mask=win_cpu_mask,
                linux_cpu_id=linux_cpu_id,
                linux_rss_wrapper=linux_rss_wrapper,
            )
            ops, med_ns, chk = parse_cal_output(
                stdout,
                kernel_name=kernel_name,
                expected_samples=inner_samples,
                expected_label=label_a,
            )
            rows_a[pair_idx] = {
                "repeat_idx": pair_idx,
                "ops": ops,
                "elapsed_ns": med_ns,
                "checksum": chk,
                "peak_rss_kb": rss_kb,
                "affinity_verified": aff_ok,
            }
        else:
            stdout, _, rss_kb, aff_ok = run_pinned_kernel(
                exe_b,
                args_b,
                plat=plat,
                env=env,
                timeout_sec=timeout_sec,
                expect_counters=False,
                win_cpu_mask=win_cpu_mask,
                linux_cpu_id=linux_cpu_id,
                linux_rss_wrapper=linux_rss_wrapper,
            )
            ops, med_ns, chk = parse_cal_output(
                stdout,
                kernel_name=kernel_name,
                expected_samples=inner_samples,
                expected_label=label_b,
            )
            rows_b[pair_idx] = {
                "repeat_idx": pair_idx,
                "ops": ops,
                "elapsed_ns": med_ns,
                "checksum": chk,
                "peak_rss_kb": rss_kb,
                "affinity_verified": aff_ok,
            }

    final_a = [r for r in rows_a if r is not None]
    final_b = [r for r in rows_b if r is not None]
    if len(final_a) != repeats or len(final_b) != repeats:
        raise RuntimeError(f"{kernel_name}: incomplete paired schedule results")
    return {lane_a_key: final_a, lane_b_key: final_b}


def run_counter_verification_pass(
    *,
    plat: str,
    build_dir: Path,
    talqor_bin: Path,
    env: Mapping[str, str],
    llvm_opt: str,
    use_thinlto: bool,
    timeout_sec: float,
    win_cpu_mask: Optional[int],
    linux_cpu_id: Optional[int],
    linux_rss_wrapper: Optional[Path],
) -> Dict[str, object]:
    """Build & execute separate --runtime-counters-json binaries for all 8 kernels."""
    print("[counters] Building & verifying separate --runtime-counters-json binaries...", flush=True)
    counter_bin_cache: Dict[Tuple[str, str], Path] = {}

    def _get_bin(kname: str, lane_id: str) -> Path:
        key = (kname, lane_id)
        if key not in counter_bin_cache:
            exe, _ = build_kernel_binary(
                kname,
                CAL_LANES[lane_id],
                plat=plat,
                build_dir=build_dir,
                talqor_bin=talqor_bin,
                env=env,
                llvm_opt=llvm_opt,
                use_thinlto=use_thinlto,
                counters=True,
                timeout_sec=timeout_sec,
            )
            counter_bin_cache[key] = exe
        return counter_bin_cache[key]

    def _run_one(kname: str, lane_id: str, cli_args: Sequence[str], expected_label: str) -> Tuple[int, Dict[str, object]]:
        exe = _get_bin(kname, lane_id)
        stdout, stderr, _, _ = run_pinned_kernel(
            exe,
            cli_args,
            plat=plat,
            env=env,
            timeout_sec=timeout_sec,
            expect_counters=True,
            win_cpu_mask=win_cpu_mask,
            linux_cpu_id=linux_cpu_id,
            linux_rss_wrapper=linux_rss_wrapper,
        )
        ops, _, _ = parse_cal_output(
            stdout,
            kernel_name=kname,
            expected_samples=1,
            expected_label=expected_label,
        )
        counters = extract_runtime_counters_json(stderr)
        return ops, counters

    results: Dict[str, object] = {}
    all_passed = True

    # 1. cal_01_d_chk: samples=1, warmup=0, n_iters=4096 -> ops=16384
    ops1_br, c1_br = _run_one("cal_01_d_chk", "br_fixed", ["1", "0", "4096"], "c_d_chk")
    ops1_ss, c1_ss = _run_one("cal_01_d_chk", "sscc", ["1", "0", "4096"], "c_d_chk")
    ok, errs, summ = check_kernel_isolation(
        "cal_01_d_chk", {"br_fixed": c1_br, "sscc": c1_ss}, {"ops": ops1_br, "p": 256}
    )
    if ops1_br != ops1_ss:
        ok = False
        errs.append(f"ops mismatch br({ops1_br}) != sscc({ops1_ss})")
    results["cal_01_d_chk"] = {"passed": ok, "errors": errs, "summary": summ}
    all_passed = all_passed and ok

    # 2. cal_02_d_buf: samples=1, warmup=0, batches=8 -> ops=16384
    ops2_br, c2_br = _run_one("cal_02_d_buf", "br_fixed", ["1", "0", "8"], "c_d_buf")
    ops2_ss, c2_ss = _run_one("cal_02_d_buf", "sscc", ["1", "0", "8"], "c_d_buf")
    ok, errs, summ = check_kernel_isolation(
        "cal_02_d_buf", {"br_fixed": c2_br, "sscc": c2_ss}, {"ops": ops2_br}
    )
    if ops2_br != ops2_ss:
        ok = False
        errs.append(f"ops mismatch br({ops2_br}) != sscc({ops2_ss})")
    results["cal_02_d_buf"] = {"passed": ok, "errors": errs, "summary": summ}
    all_passed = all_passed and ok

    # 3. cal_03_s_chk: samples=1, warmup=0, n_iters=4096 -> ops=16384
    ops3_n, c3_n = _run_one("cal_03_s_chk", "sscc_none", ["1", "0", "4096"], "c_s_chk")
    ops3_f, c3_f = _run_one("cal_03_s_chk", "sscc_full", ["1", "0", "4096"], "c_s_chk")
    ok, errs, summ = check_kernel_isolation(
        "cal_03_s_chk", {"sscc_none": c3_n, "sscc_full": c3_f}, {"ops": ops3_n}
    )
    if ops3_n != ops3_f:
        ok = False
        errs.append(f"ops mismatch none({ops3_n}) != full({ops3_f})")
    results["cal_03_s_chk"] = {"passed": ok, "errors": errs, "summary": summ}
    all_passed = all_passed and ok

    # 4. cal_04_s_ins: samples=1, warmup=0, batches=8 -> ops=8*2049
    ops4_n, c4_n = _run_one("cal_04_s_ins", "sscc_none", ["1", "0", "8"], "c_s_ins")
    ops4_f, c4_f = _run_one("cal_04_s_ins", "sscc_full", ["1", "0", "8"], "c_s_ins")
    ok, errs, summ = check_kernel_isolation(
        "cal_04_s_ins", {"sscc_none": c4_n, "sscc_full": c4_f}, {"ops": ops4_n}
    )
    if ops4_n != ops4_f:
        ok = False
        errs.append(f"ops mismatch none({ops4_n}) != full({ops4_f})")
    results["cal_04_s_ins"] = {"passed": ok, "errors": errs, "summary": summ}
    all_passed = all_passed and ok

    # 5. cal_05_scan_br: samples=1, warmup=0, n=2048, deg=2, k=4
    _, c5_br = _run_one("cal_05_scan_br", "br_fixed", ["1", "0", "2048", "2", "4"], "c_scan_BR")
    ok, errs, summ = check_kernel_isolation(
        "cal_05_scan_br", {"br_fixed": c5_br}, {"n": 2048, "deg": 2, "k": 4}
    )
    results["cal_05_scan_br"] = {"passed": ok, "errors": errs, "summary": summ}
    all_passed = all_passed and ok

    # 6. cal_06_scan_sscc: samples=1, warmup=0, n=2048, deg=2, k=4
    _, c6_ss = _run_one("cal_06_scan_sscc", "sscc", ["1", "0", "2048", "2", "4"], "c_scan_SSCC")
    ok, errs, summ = check_kernel_isolation(
        "cal_06_scan_sscc", {"sscc": c6_ss}, {"n": 2048, "deg": 2, "k": 4}
    )
    results["cal_06_scan_sscc"] = {"passed": ok, "errors": errs, "summary": summ}
    all_passed = all_passed and ok

    # 7. cal_07_maint: samples=1, warmup=0, n=2048, k=4, dense=1 vs dense=0
    _, c7_d = _run_one("cal_07_maint", "sscc", ["1", "0", "2048", "4", "1"], "c_maint_dense")
    _, c7_s = _run_one("cal_07_maint", "sscc", ["1", "0", "2048", "4", "0"], "c_maint_sparse")
    ok, errs, summ = check_kernel_isolation(
        "cal_07_maint", {"sscc_dense": c7_d, "sscc_sparse": c7_s}, {"n": 2048, "k": 4}
    )
    results["cal_07_maint"] = {"passed": ok, "errors": errs, "summary": summ}
    all_passed = all_passed and ok

    # 8. cal_08_gc_fixed: samples=1, warmup=0, k=64
    _, c8_br = _run_one("cal_08_gc_fixed", "br_fixed", ["1", "0", "64"], "c_gc_0")
    _, c8_ss = _run_one("cal_08_gc_fixed", "sscc", ["1", "0", "64"], "c_gc_0")
    ok, errs, summ = check_kernel_isolation(
        "cal_08_gc_fixed", {"br_fixed": c8_br, "sscc": c8_ss}, {"k": 64}
    )
    results["cal_08_gc_fixed"] = {"passed": ok, "errors": errs, "summary": summ}
    all_passed = all_passed and ok

    for kname in ORDERED_KERNELS:
        entry = results[kname]
        assert isinstance(entry, dict)
        status = "PASS" if entry["passed"] else f"FAIL ({'; '.join(entry['errors'])})"
        print(f"  [counters] {kname:18s}: {status}", flush=True)

    return {
        "all_passed": all_passed,
        "kernels": results,
    }


def invoke_fit_constants(raw_output: Path, constants_output: Path) -> Dict[str, object]:
    """Invoke calibration_micros/fit_constants.py as a standalone subprocess."""
    assert_valid_raw_output_path(raw_output)
    cp = subprocess.run(
        [
            sys.executable,
            str(FIT_SCRIPT),
            "--input",
            str(raw_output),
            "--output",
            str(constants_output),
        ],
        cwd=str(CAL_DIR),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=120,
        check=False,
    )
    if cp.returncode != 0 or not constants_output.is_file():
        raise RuntimeError(
            f"fit_constants.py failed (rc={cp.returncode}):\nSTDOUT:\n{cp.stdout}\nSTDERR:\n{cp.stderr}"
        )
    return json.loads(constants_output.read_text(encoding="utf-8"))


def validate_fitted_constants(
    fitted: Mapping[str, object],
    *,
    allow_nonpositive: bool = False,
) -> List[str]:
    """Check physical positivity of calibrated scan/core constants (prevents noisy unpinned fits)."""
    core = fitted.get("core_7_constants_ns")
    if not isinstance(core, dict):
        raise RuntimeError("Fitted constants JSON missing 'core_7_constants_ns'")
    warnings: List[str] = []
    fatal: List[str] = []
    for scan_key in ("c_scan_BR", "c_scan_SSCC"):
        val = float(core.get(scan_key, 0.0))
        if not math.isfinite(val) or val <= 0.0:
            fatal.append(f"{scan_key}={val} ns must be > 0 (otherwise beta=inf downstream)")
    for key in ("c_d_chk", "c_d_buf", "c_s_chk", "c_s_ins", "c_maint"):
        val = float(core.get(key, 0.0))
        if not math.isfinite(val):
            fatal.append(f"{key}={val} is not finite")
        elif val < 0.0:
            warnings.append(f"{key}={val:.4f} ns < 0 (possible noisy/unpinned differential)")
    if fatal and not allow_nonpositive:
        raise RuntimeError(
            "Invalid non-positive calibrated scan constant(s): " + "; ".join(fatal)
            + " (re-run on an idle pinned core, or pass --allow-nonpositive-fit for debugging)"
        )
    return fatal + warnings


def format_constants_summary(fitted: Mapping[str, object], constants_path: Path) -> str:
    core = fitted["core_7_constants_ns"]
    cis = fitted["bootstrap_95_ci_ns"]
    ref = fitted["refined_subconstants_ns"]
    drv = fitted["derived_ratios"]
    assert isinstance(core, dict) and isinstance(cis, dict) and isinstance(ref, dict) and isinstance(drv, dict)

    lines = [
        "",
        "=== Phase 6D Calibrated Machine Constants (Zero Data Leakage) ===",
        f"Platform        : {fitted.get('platform')} ({fitted.get('cpu_model')})",
        f"Output JSON     : {constants_path}",
        f"Output SHA-256  : {sha256_file(constants_path)}",
        f"Input SHA-256   : {fitted.get('calibration_input_sha256')}",
        "",
        "| Constant | Estimate (ns) | 95% Bootstrap CI (ns) |",
        "| --- | ---: | ---: |",
    ]
    for key in ("c_d_chk", "c_d_buf", "c_s_chk", "c_s_ins", "c_scan_BR", "c_scan_SSCC", "c_maint"):
        val = float(core[key])
        if key in cis:
            lo, hi = cis[key]
            ci_str = f"[{float(lo):.4f}, {float(hi):.4f}]"
        else:
            ci_str = "(OLS sweep)"
        lines.append(f"| `{key}` | {val:.4f} | {ci_str} |")

    br_vef = ref["br_scan_vef"]
    ss_vef = ref["sscc_scan_vef"]
    assert isinstance(br_vef, dict) and isinstance(ss_vef, dict)
    lines.extend([
        "",
        f"BR scan OLS     : c_V={br_vef['c_scan_V_ns']:.3f} ns, c_E={br_vef['c_scan_E_ns']:.3f} ns, "
        f"R2_vef={br_vef['r2_vef']:.6f}, R2_comb={br_vef['r2_combined']:.6f}",
        f"SSCC scan OLS   : c_V={ss_vef['c_scan_V_ns']:.3f} ns, c_E={ss_vef['c_scan_E_ns']:.3f} ns, "
        f"R2_vef={ss_vef['r2_vef']:.6f}, R2_comb={ss_vef['r2_combined']:.6f}",
        f"Fixed round c0  : BR={ref['c_gc0_br_from_cal08']:.2f} ns (R2={ref['r2_gc0_br']:.6f}), "
        f"SSCC={ref['c_gc0_sscc_from_cal08']:.2f} ns (R2={ref['r2_gc0_sscc']:.6f})",
        f"Derived ratios  : gamma_c={drv.get('gamma_c')}, "
        f"s_chk/d_chk={drv.get('barrier_to_decref_chk_ratio')}, "
        f"s_ins/d_buf={drv.get('ins_to_buf_ratio')}",
    ])
    fvs_extra = ref.get("sscc_fvs_extra")
    if isinstance(fvs_extra, dict):
        lines.append(
            f"DFS-FVS delta   : c_scan_fvs={fvs_extra['c_scan_sscc_fvs_ns']:.3f} ns, "
            f"delta={fvs_extra['c_fvs_delta_ns']:.3f} ns (R2={fvs_extra['r2_fvs']:.6f})"
        )
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Self-test (no compilation or benchmark execution required)
# ---------------------------------------------------------------------------

def run_self_test() -> int:
    # 1. Verify all 8 synthetic kernels exist inside calibration_micros/ and pass leakage check.
    prov = collect_kernel_provenance(strict_manifest=False)
    assert len(prov["kernels"]) == 8  # type: ignore[arg-type]

    # 2. Verify zero-data-leakage guards reject external/real/scale/AWFY/out-of-dir paths.
    bad_paths = [
        REPO_ROOT / "bench" / "real_app_external" / "quad_edge_delaunay.tq",
        REPO_ROOT / "bench" / "real_app_external" / "jolden_mst.tq",
        REPO_ROOT / "bench" / "scale" / "talqor" / "acyclic_btree.tq",
        REPO_ROOT / "bench" / "awfy" / "list.tq",
        CAL_DIR / "results_jolden_leak.json",
        COST_MODEL_DIR / "results_outside_cal_dir.json",
    ]
    for bp in bad_paths:
        rejected = False
        try:
            assert_valid_raw_output_path(bp)
        except ValueError:
            rejected = True
        assert rejected, f"Zero-leakage guard failed to reject {bp}"

    unknown_rejected = False
    try:
        resolve_kernel_source("quad_edge_delaunay")
    except ValueError:
        unknown_rejected = True
    assert unknown_rejected, "resolve_kernel_source must reject non-calibration names"

    # 3. Verify uninstrumented command guard rejects instrumentation flags.
    inst_rejected = False
    try:
        spci.assert_uninstrumented_cmd(
            ["talqor", "build", "cal_01_d_chk.tq", "--runtime-counters-json"],
            label="selftest",
        )
    except ValueError:
        inst_rejected = True
    assert inst_rejected, "assert_uninstrumented_cmd failed to reject --runtime-counters-json"

    # 4. Verify exact_scan_edges matches cal_05/cal_06 formulas.
    assert exact_scan_edges(16384, 1) == 16384
    assert exact_scan_edges(16384, 2) == 16384 + (16384 - 7)
    assert exact_scan_edges(16384, 4) == 16384 + (16384 - 7) + (16384 - 31) + (16384 - 127)

    # 5. Verify stdout parser across all 8 kernels.
    sample_outputs = [
        ("cal_01_d_chk", "c_d_chk", "CAL_SAMPLE c_d_chk 8000000 12345678 42\nRESULT 1 8000000 256 verified=true\n"),
        ("cal_02_d_buf", "c_d_buf", "CAL_SAMPLE c_d_buf 819200 9876543 99\nRESULT 1 819200 2048 verified=true\n"),
        ("cal_03_s_chk", "c_s_chk", "CAL_SAMPLE c_s_chk 8000000 11111111 7\nRESULT 1 8000000 256 verified=true\n"),
        ("cal_04_s_ins", "c_s_ins", "CAL_SAMPLE c_s_ins 819600 22222222 13\nRESULT 1 819200 2048 verified=true\n"),
        ("cal_05_scan_br", "c_scan_BR", "CAL_SAMPLE c_scan_BR 15728360 33333333 0\nRESULT 1 65536 2 verified=true\n"),
        ("cal_06_scan_sscc", "c_scan_SSCC", "CAL_SAMPLE c_scan_SSCC 23592540 44444444 0\nRESULT 1 65536 2 verified=true\n"),
        ("cal_07_maint", "c_maint_dense", "CAL_SAMPLE c_maint_dense 655360 55555555 0\nRESULT 1 16384 1 verified=true\n"),
        ("cal_08_gc_fixed", "c_gc_0", "CAL_SAMPLE c_gc_0 1024 6666666 1024\nRESULT 1 1024 2 verified=true\n"),
    ]
    for kname, lbl, text in sample_outputs:
        ops, ns, _ = parse_cal_output(text, kernel_name=kname, expected_samples=1, expected_label=lbl)
        assert ops > 0 and ns > 0.0

    # 6. Verify counterbalanced paired schedule (n=30 -> 60 slots: 15 AB, 15 BA).
    sched = spci.build_paired_schedule(["A", "B"], 30, order="counterbalanced")
    assert len(sched) == 60
    pair_orders = [
        (sched[2 * i].config_id, sched[2 * i + 1].config_id) for i in range(30)
    ]
    assert sum(1 for p in pair_orders if p == ("A", "B")) == 15
    assert sum(1 for p in pair_orders if p == ("B", "A")) == 15

    # 7. Verify counter isolation checker (PASS + intentional FAIL detection).
    ok, errs, _ = check_kernel_isolation(
        "cal_01_d_chk",
        {
            "br_fixed": {
                "gc_collects": 0,
                "arc_decref_nonzero": 17408,
                "purple_enqueued": 256,
                "purple_already_buffered": 17152,
            },
            "sscc": {"gc_collects": 0, "purple_enqueued": 0},
        },
        {"ops": 16384, "p": 256},
    )
    assert ok and not errs
    bad_ok, bad_errs, _ = check_kernel_isolation(
        "cal_07_maint",
        {
            "sscc_dense": {"purple_enqueued": 0, "gc_cycles_reclaimed": 0, "sscc_s_old_peak": 2048, "total_nodes_visited": 24576},
            "sscc_sparse": {"purple_enqueued": 0, "gc_cycles_reclaimed": 0, "sscc_s_old_peak": 1, "total_nodes_visited": 20000},
        },
        {"n": 2048, "k": 4},
    )
    assert not bad_ok and any("cancellation" in e for e in bad_errs)

    ok5, errs5, _ = check_kernel_isolation(
        "cal_05_scan_br",
        {
            "br_fixed": {
                "gc_collects": 7,
                "gc_midrun_collects": 0,
                "gc_exit_cleanup_collects": 7,
                "gc_time_ns": 500000,
                "gc_midrun_time_ns": 0,
                "gc_exit_cleanup_time_ns": 500000,
                "gc_cycles_reclaimed": 0,
                "total_nodes_visited": 2 * 4 * 2048,
                "total_edges_visited": 2 * 4 * 4089,
            }
        },
        {"n": 2048, "deg": 2, "k": 4},
    )
    assert ok5 and not errs5, errs5

    ok6, errs6, _ = check_kernel_isolation(
        "cal_06_scan_sscc",
        {
            "sscc": {
                "purple_enqueued": 0,
                "gc_collects": 6,
                "gc_midrun_collects": 0,
                "gc_exit_cleanup_collects": 6,
                "gc_time_ns": 600000,
                "gc_midrun_time_ns": 0,
                "gc_exit_cleanup_time_ns": 600000,
                "gc_cycles_reclaimed": 0,
                "sscc_s_old_peak": 1,
                "total_nodes_visited": 3 * 4 * 2048,
                "total_edges_visited": 3 * 4 * 4089,
            }
        },
        {"n": 2048, "deg": 2, "k": 4},
    )
    assert ok6 and not errs6, errs6

    ok8, errs8, _ = check_kernel_isolation(
        "cal_08_gc_fixed",
        {
            "br_fixed": {
                "gc_collects": 66,
                "gc_midrun_collects": 0,
                "gc_exit_cleanup_collects": 66,
                "gc_time_ns": 100000,
                "gc_midrun_time_ns": 0,
                "gc_exit_cleanup_time_ns": 100000,
            },
            "sscc": {
                "purple_enqueued": 0,
                "gc_collects": 66,
                "gc_midrun_collects": 0,
                "gc_exit_cleanup_collects": 66,
                "gc_time_ns": 120000,
                "gc_midrun_time_ns": 0,
                "gc_exit_cleanup_time_ns": 120000,
            },
        },
        {"k": 64},
    )
    assert ok8 and not errs8, errs8

    # 8. End-to-end subprocess fit_constants.py recovery test with n=30 paired samples.
    truth = {
        "c_d_chk": 1.65,
        "c_d_buf": 19.25,
        "c_s_chk": 1.15,
        "c_s_ins": 17.80,
        "c_scan_br_v": 42.0,
        "c_scan_br_e": 14.0,
        "c_scan_sscc_v": 36.0,
        "c_scan_sscc_e": 12.0,
        "c_fvs_scale": 1.10,
        "c_gc0_br": 950.0,
        "c_gc0_sscc": 1150.0,
        "c_maint": 13.5,
    }
    base_ns = 9.0
    n_rep = 30
    jitter = [(i - (n_rep - 1) / 2.0) * 1e-4 for i in range(n_rep)]  # zero-mean deterministic jitter

    def _mk_paired(ops: int, diff_per_op: float, base_a: float = base_ns) -> Tuple[List[Dict[str, object]], List[Dict[str, object]]]:
        la: List[Dict[str, object]] = []
        lb: List[Dict[str, object]] = []
        for idx, j in enumerate(jitter):
            la.append({"repeat_idx": idx, "ops": ops, "elapsed_ns": (base_a + diff_per_op + j) * ops})
            lb.append({"repeat_idx": idx, "ops": ops, "elapsed_ns": base_a * ops})
        return la, lb

    c1_br, c1_ss = _mk_paired(8_000_000, truth["c_d_chk"])
    c2_br, c2_ss = _mk_paired(819_200, truth["c_d_chk"] + truth["c_d_buf"])
    c3_n, c3_f = _mk_paired(8_000_000, truth["c_s_chk"])
    c4_n, c4_f = _mk_paired(819_600, truth["c_s_chk"] + truth["c_s_ins"])

    scan_br_rows = []
    scan_ss_rows = []
    scan_fvs_rows = []
    for n, deg, k in SCAN_SWEEP_FULL:
        e_g = exact_scan_edges(n, deg)
        v_br, e_br, f_r = 2.0 * k * n, 2.0 * k * e_g, float(k)
        scan_br_rows.append({
            "n": n, "deg": deg, "k": k, "v": v_br, "e": e_br, "f": f_r,
            "elapsed_ns": truth["c_scan_br_v"] * v_br + truth["c_scan_br_e"] * e_br + truth["c_gc0_br"] * f_r,
        })
        v_ss, e_ss = 3.0 * k * n, 3.0 * k * e_g
        t_ss = truth["c_scan_sscc_v"] * v_ss + truth["c_scan_sscc_e"] * e_ss + truth["c_gc0_sscc"] * f_r
        scan_ss_rows.append({"n": n, "deg": deg, "k": k, "v": v_ss, "e": e_ss, "f": f_r, "elapsed_ns": t_ss})
        scan_fvs_rows.append({
            "n": n, "deg": deg, "k": k, "v": v_ss, "e": e_ss, "f": f_r,
            "elapsed_ns": (truth["c_scan_sscc_v"] * truth["c_fvs_scale"]) * v_ss
            + (truth["c_scan_sscc_e"] * truth["c_fvs_scale"]) * e_ss
            + truth["c_gc0_sscc"] * f_r,
        })

    maint_dense = [
        {"repeat_idx": idx, "ops": 40 * 16384, "elapsed_ns": 4_000_000.0 + (truth["c_maint"] + j) * (40 * 16384)}
        for idx, j in enumerate(jitter)
    ]
    maint_sparse = [
        {"repeat_idx": idx, "ops": 40, "elapsed_ns": 4_000_000.0 + truth["c_maint"] * 40}
        for idx in range(n_rep)
    ]

    br_vef_ref = fit_constants.ols_vef(scan_br_rows)
    ss_vef_ref = fit_constants.ols_vef(scan_ss_rows)
    gc0_br_rows = [
        {"ops": k, "elapsed_ns": (truth["c_gc0_br"] + 8.0 * br_vef_ref["c_scan_combined_ns"]) * k}
        for k in GC0_SWEEP_FULL
    ]
    gc0_ss_rows = [
        {"ops": k, "elapsed_ns": (truth["c_gc0_sscc"] + 12.0 * ss_vef_ref["c_scan_combined_ns"]) * k}
        for k in GC0_SWEEP_FULL
    ]

    raw_payload = {
        "schema_version": SCHEMA_VERSION,
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "source_class": "synthetic_calibration_micros_only",
        "contains_real_or_external_data": False,
        "platform": "selftest_dual_arch",
        "cpu_model": "Synthetic SelfTest CPU",
        "talqor_version": "1.8.0",
        "repeats": n_rep,
        "kernels": {
            "cal_01_d_chk": {"samples": {"br_fixed": c1_br, "sscc": c1_ss}},
            "cal_02_d_buf": {"samples": {"br_fixed": c2_br, "sscc": c2_ss}},
            "cal_03_s_chk": {"samples": {"sscc_none": c3_n, "sscc_full": c3_f}},
            "cal_04_s_ins": {"samples": {"sscc_none": c4_n, "sscc_full": c4_f}},
            "cal_05_scan_br": {"sweep_rows": scan_br_rows},
            "cal_06_scan_sscc": {"sweep_rows": scan_ss_rows, "sweep_rows_fvs": scan_fvs_rows},
            "cal_07_maint": {"samples": {"sscc_dense": maint_dense, "sscc_sparse": maint_sparse}},
            "cal_08_gc_fixed": {"sweep_rows_br": gc0_br_rows, "sweep_rows_sscc": gc0_ss_rows},
        },
    }

    tmp_raw = CAL_DIR / "_tmp_run_cal_selftest_raw.json"
    tmp_out = CAL_DIR / "_tmp_run_cal_selftest_consts.json"
    try:
        tmp_raw.write_text(json.dumps(raw_payload, indent=2) + "\n", encoding="utf-8", newline="\n")
        fitted = invoke_fit_constants(tmp_raw, tmp_out)
        assert fitted["zero_data_leakage_verified"] is True
        assert fitted["calibration_input_sha256"] == sha256_file(tmp_raw)
        core = fitted["core_7_constants_ns"]
        cis = fitted["bootstrap_95_ci_ns"]
        ref = fitted["refined_subconstants_ns"]
        for key in ("c_d_chk", "c_d_buf", "c_s_chk", "c_s_ins", "c_maint"):
            assert math.isclose(core[key], truth[key], rel_tol=1e-6), f"{key}: {core[key]} != {truth[key]}"
            lo, hi = cis[key]
            assert lo <= core[key] <= hi, f"CI invalid for {key}: [{lo}, {hi}] vs {core[key]}"
        assert math.isclose(ref["br_scan_vef"]["c_scan_V_ns"], truth["c_scan_br_v"], rel_tol=1e-6)
        assert math.isclose(ref["br_scan_vef"]["c_scan_E_ns"], truth["c_scan_br_e"], rel_tol=1e-6)
        assert math.isclose(ref["sscc_scan_vef"]["c_scan_V_ns"], truth["c_scan_sscc_v"], rel_tol=1e-6)
        assert math.isclose(ref["sscc_scan_vef"]["c_scan_E_ns"], truth["c_scan_sscc_e"], rel_tol=1e-6)
        assert math.isclose(ref["c_gc0_br_from_cal08"], truth["c_gc0_br"], rel_tol=1e-6)
        assert math.isclose(ref["c_gc0_sscc_from_cal08"], truth["c_gc0_sscc"], rel_tol=1e-6)
        assert ref["sscc_fvs_extra"] is not None and ref["sscc_fvs_extra"]["c_fvs_delta_ns"] > 0.0
        assert validate_fitted_constants(fitted) == []
        # Negative guard: non-positive c_scan_BR must raise unless allow_nonpositive=True.
        bad_fit = {"core_7_constants_ns": dict(core, c_scan_BR=-0.002)}
        bad_caught = False
        try:
            validate_fitted_constants(bad_fit)
        except RuntimeError:
            bad_caught = True
        assert bad_caught, "validate_fitted_constants failed to reject non-positive c_scan_BR"
    finally:
        for p in (tmp_raw, tmp_out):
            if p.exists():
                p.unlink()

    print(
        "SELF_TEST_OK "
        "(kernels=8/8, leakage_guard=PASS, uninst_guard=PASS, parser=8/8, "
        "counter_isolation=PASS, paired_n30=PASS, fit_constants_cli=PASS)"
    )
    return 0


# ---------------------------------------------------------------------------
# Main CLI orchestrator
# ---------------------------------------------------------------------------

def parse_args(argv: Optional[Sequence[str]] = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--platform",
        choices=("auto", "windows", "linux"),
        default="auto",
        help="Target OS platform (default: auto).",
    )
    ap.add_argument(
        "--platform-tag",
        type=str,
        default=None,
        help="Short platform tag for output filenames & JSON metadata (default: auto-detected).",
    )
    ap.add_argument(
        "--repeats",
        type=int,
        default=DEFAULT_REPEATS,
        help=f"Independent counterbalanced process repeats per paired kernel (default: {DEFAULT_REPEATS}).",
    )
    ap.add_argument(
        "--sweep-repeats",
        type=int,
        default=None,
        help="Process repeats per sweep grid cell in cal_05/06/08 (default: min(repeats, 5) in full, or repeats if explicitly set).",
    )
    ap.add_argument(
        "--allow-underpowered",
        action="store_true",
        help="Allow --repeats < 30 for quick smoke runs.",
    )
    ap.add_argument(
        "--quick",
        action="store_true",
        help="Use reduced iteration/graph sizes for rapid smoke calibration (implies --allow-underpowered).",
    )
    ap.add_argument(
        "--inner-samples",
        type=int,
        default=1,
        help="Inner timed samples per kernel process (default: 1; median taken per process).",
    )
    ap.add_argument(
        "--warmup",
        type=int,
        default=1,
        help="Inner warmup iterations per kernel process (default: 1).",
    )
    ap.add_argument(
        "--with-fvs",
        action="store_true",
        help="Also sweep cal_06_scan_sscc under --sscc-compress-fvs to calibrate c_fvs.",
    )
    ap.add_argument(
        "--cpu",
        type=int,
        default=None,
        help=f"Explicit logical CPU ID to pin processes to (default: {DEFAULT_WINDOWS_CPU} Windows / {DEFAULT_LINUX_CPU} Linux).",
    )
    ap.add_argument(
        "--core-profile",
        choices=("ecore", "pcore", "auto"),
        default="ecore",
        help="Windows core selection hint when --cpu is omitted (default: ecore -> CPU 18).",
    )
    ap.add_argument(
        "--talqor-bin",
        type=Path,
        default=None,
        help="Explicit path to talqor CLI binary.",
    )
    ap.add_argument(
        "--vcvars",
        type=Path,
        default=DEFAULT_WINDOWS_VCVARS,
        help="Windows vcvars64.bat path for LLVM/MSVC linking.",
    )
    ap.add_argument(
        "--llvm-opt",
        choices=("O2", "O3"),
        default="O2",
        help="LLVM backend optimization level matching Phase 6C evaluation (default: O2).",
    )
    ap.add_argument(
        "--no-thinlto",
        action="store_true",
        help="Disable --thinlto when compiling calibration kernels.",
    )
    ap.add_argument(
        "--rss-wrapper-bin",
        type=Path,
        default=None,
        help="Prebuilt Linux measure_rss_exec binary.",
    )
    ap.add_argument(
        "--no-rss-wrapper",
        action="store_true",
        help="Disable measure_rss_exec on Linux and fall back to taskset.",
    )
    ap.add_argument(
        "--build-dir",
        type=Path,
        default=DEFAULT_BUILD_DIR,
        help="Scratch directory for compiled calibration binaries.",
    )
    ap.add_argument(
        "--raw-output",
        type=Path,
        default=None,
        help="Raw calibration JSON path (MUST be inside calibration_micros/).",
    )
    ap.add_argument(
        "--constants-output",
        type=Path,
        default=None,
        help="Fitted constants JSON path written by fit_constants.py.",
    )
    ap.add_argument(
        "--no-counters",
        action="store_true",
        help="Skip separate --runtime-counters-json isolation verification pass.",
    )
    ap.add_argument(
        "--strict-counters",
        action="store_true",
        help="Abort calibration if any counter isolation check reports a failure.",
    )
    ap.add_argument(
        "--strict-manifest",
        action="store_true",
        help="Abort if any calibration kernel SHA-256 differs from preregistration_manifest.json.",
    )
    ap.add_argument(
        "--allow-nonpositive-fit",
        action="store_true",
        help="Do not fail when noisy/unpinned runs produce non-positive c_scan_BR/c_scan_SSCC.",
    )
    ap.add_argument(
        "--timeout-sec",
        type=float,
        default=600.0,
        help="Per-build / per-process timeout in seconds (default: 600).",
    )
    ap.add_argument(
        "--self-test",
        action="store_true",
        help="Run built-in zero-leakage, parser, counter, and fit_constants.py self-tests and exit.",
    )
    return ap.parse_args(argv)


def main(argv: Optional[Sequence[str]] = None) -> int:
    args = parse_args(argv)
    if args.self_test:
        return run_self_test()

    if args.repeats < 1:
        raise ValueError("--repeats must be >= 1")
    if args.repeats < DEFAULT_REPEATS and not (args.allow_underpowered or args.quick):
        raise ValueError(
            f"Paper-grade calibration requires --repeats >= {DEFAULT_REPEATS} "
            f"(got {args.repeats}); pass --allow-underpowered or --quick for smoke runs."
        )

    plat = detect_platform(args.platform)
    cpu_model = detect_cpu_model(plat)
    plat_tag = args.platform_tag or default_platform_tag(plat, cpu_model)

    raw_output = assert_valid_raw_output_path(
        args.raw_output or (CAL_DIR / f"results_{plat_tag}.json")
    )
    constants_output = (
        args.constants_output or (CAL_DIR / f"calibrated_constants_{plat_tag}.json")
    ).resolve()

    provenance = collect_kernel_provenance(strict_manifest=args.strict_manifest)

    env = load_windows_msvc_llvm_env(args.vcvars) if plat == "windows" else dict(os.environ)
    talqor_bin = resolve_talqor_bin(plat, args.talqor_bin)
    talqor_ver = query_talqor_version(talqor_bin, env)

    win_cpu_mask: Optional[int] = None
    linux_cpu_id: Optional[int] = None
    pinned_cpu_info: Dict[str, object] = {}

    if plat == "windows":
        profile_map = {"ecore": "e_core", "pcore": "p_core", "auto": "e_core"}
        win_profile = profile_map[args.core_profile]
        explicit_cpu = int(args.cpu) if args.cpu is not None else (
            DEFAULT_WINDOWS_CPU if args.core_profile == "ecore" else None
        )
        sel = spci.select_pinned_core(core_profile=win_profile, explicit_cpu=explicit_cpu)
        cpu_idx = sel.get("cpu_index")
        if isinstance(cpu_idx, int):
            cpu_id = cpu_idx
            win_cpu_mask = int(sel["mask"]) if sel.get("mask") is not None else (1 << cpu_id)
        else:
            cpu_id = int(args.cpu) if args.cpu is not None else DEFAULT_WINDOWS_CPU
            win_cpu_mask = 1 << cpu_id
        pinned_cpu_info = dict(sel)
        pinned_cpu_info["cpu_id"] = cpu_id
        pinned_cpu_info.pop("mask", None)
    else:
        cpu_id = int(args.cpu) if args.cpu is not None else DEFAULT_LINUX_CPU
        linux_cpu_id = cpu_id
        pinned_cpu_info = {"cpu_id": cpu_id, "source": "explicit" if args.cpu is not None else "default_xeon_206"}

    linux_rss_wrapper: Optional[Path] = None
    if plat == "linux" and not args.no_rss_wrapper:
        linux_rss_wrapper = build_linux_rss_wrapper(args.build_dir, args.rss_wrapper_bin, env)

    use_thinlto = not args.no_thinlto
    sweep_repeats = (
        int(args.sweep_repeats)
        if args.sweep_repeats is not None
        else (min(args.repeats, 3) if args.quick else min(args.repeats, 5))
    )
    sweep_repeats = max(1, sweep_repeats)

    cal01_iters = 200_000 if args.quick else 2_000_000
    cal02_batches = 40 if args.quick else 400
    cal03_iters = 200_000 if args.quick else 2_000_000
    cal04_batches = 40 if args.quick else 400
    scan_grid = SCAN_SWEEP_QUICK if args.quick else SCAN_SWEEP_FULL
    cal07_n, cal07_k = (4096, 10) if args.quick else (16384, 40)
    gc0_ks = GC0_SWEEP_QUICK if args.quick else GC0_SWEEP_FULL

    print(
        f"[calibration] platform={plat} ({plat_tag}) cpu={pinned_cpu_info.get('cpu_id')} "
        f"repeats={args.repeats} sweep_repeats={sweep_repeats} quick={args.quick} "
        f"thinlto={use_thinlto} llvm_opt={args.llvm_opt}",
        flush=True,
    )

    # ------------------------------------------------------------------
    # Phase A: Compile all uninstrumented timing binaries upfront
    # ------------------------------------------------------------------
    build_plan: List[Tuple[str, str]] = [
        ("cal_01_d_chk", "br_fixed"),
        ("cal_01_d_chk", "sscc"),
        ("cal_02_d_buf", "br_fixed"),
        ("cal_02_d_buf", "sscc"),
        ("cal_03_s_chk", "sscc_none"),
        ("cal_03_s_chk", "sscc_full"),
        ("cal_04_s_ins", "sscc_none"),
        ("cal_04_s_ins", "sscc_full"),
        ("cal_05_scan_br", "br_fixed"),
        ("cal_06_scan_sscc", "sscc"),
        ("cal_07_maint", "sscc"),
        ("cal_08_gc_fixed", "br_fixed"),
        ("cal_08_gc_fixed", "sscc"),
    ]
    if args.with_fvs:
        build_plan.append(("cal_06_scan_sscc", "sscc_fvs"))

    timed_bins: Dict[Tuple[str, str], Path] = {}
    thinlto_active = True
    print(f"[build] Compiling {len(build_plan)} uninstrumented calibration binaries...", flush=True)
    for kname, lane_id in build_plan:
        exe, used_lto = build_kernel_binary(
            kname,
            CAL_LANES[lane_id],
            plat=plat,
            build_dir=args.build_dir,
            talqor_bin=talqor_bin,
            env=env,
            llvm_opt=args.llvm_opt,
            use_thinlto=use_thinlto,
            counters=False,
            timeout_sec=args.timeout_sec,
        )
        timed_bins[(kname, lane_id)] = exe
        thinlto_active = thinlto_active and used_lto

    # ------------------------------------------------------------------
    # Phase B: Execute uninstrumented pinned timing sweeps
    # ------------------------------------------------------------------
    t_start = time.perf_counter()
    s_str = str(args.inner_samples)
    w_str = str(args.warmup)

    print(f"[run 1/8] cal_01_d_chk (n={args.repeats} paired br_fixed vs sscc, iters={cal01_iters})", flush=True)
    cal01_samples = run_paired_kernel(
        "cal_01_d_chk",
        "br_fixed", timed_bins[("cal_01_d_chk", "br_fixed")], [s_str, w_str, str(cal01_iters)], "c_d_chk",
        "sscc", timed_bins[("cal_01_d_chk", "sscc")], [s_str, w_str, str(cal01_iters)], "c_d_chk",
        repeats=args.repeats,
        inner_samples=args.inner_samples,
        plat=plat,
        env=env,
        timeout_sec=args.timeout_sec,
        win_cpu_mask=win_cpu_mask,
        linux_cpu_id=linux_cpu_id,
        linux_rss_wrapper=linux_rss_wrapper,
    )

    print(f"[run 2/8] cal_02_d_buf (n={args.repeats} paired br_fixed vs sscc, batches={cal02_batches})", flush=True)
    cal02_samples = run_paired_kernel(
        "cal_02_d_buf",
        "br_fixed", timed_bins[("cal_02_d_buf", "br_fixed")], [s_str, w_str, str(cal02_batches)], "c_d_buf",
        "sscc", timed_bins[("cal_02_d_buf", "sscc")], [s_str, w_str, str(cal02_batches)], "c_d_buf",
        repeats=args.repeats,
        inner_samples=args.inner_samples,
        plat=plat,
        env=env,
        timeout_sec=args.timeout_sec,
        win_cpu_mask=win_cpu_mask,
        linux_cpu_id=linux_cpu_id,
        linux_rss_wrapper=linux_rss_wrapper,
    )

    print(f"[run 3/8] cal_03_s_chk (n={args.repeats} paired sscc_none vs sscc_full, iters={cal03_iters})", flush=True)
    cal03_samples = run_paired_kernel(
        "cal_03_s_chk",
        "sscc_none", timed_bins[("cal_03_s_chk", "sscc_none")], [s_str, w_str, str(cal03_iters)], "c_s_chk",
        "sscc_full", timed_bins[("cal_03_s_chk", "sscc_full")], [s_str, w_str, str(cal03_iters)], "c_s_chk",
        repeats=args.repeats,
        inner_samples=args.inner_samples,
        plat=plat,
        env=env,
        timeout_sec=args.timeout_sec,
        win_cpu_mask=win_cpu_mask,
        linux_cpu_id=linux_cpu_id,
        linux_rss_wrapper=linux_rss_wrapper,
    )

    print(f"[run 4/8] cal_04_s_ins (n={args.repeats} paired sscc_none vs sscc_full, batches={cal04_batches})", flush=True)
    cal04_samples = run_paired_kernel(
        "cal_04_s_ins",
        "sscc_none", timed_bins[("cal_04_s_ins", "sscc_none")], [s_str, w_str, str(cal04_batches)], "c_s_ins",
        "sscc_full", timed_bins[("cal_04_s_ins", "sscc_full")], [s_str, w_str, str(cal04_batches)], "c_s_ins",
        repeats=args.repeats,
        inner_samples=args.inner_samples,
        plat=plat,
        env=env,
        timeout_sec=args.timeout_sec,
        win_cpu_mask=win_cpu_mask,
        linux_cpu_id=linux_cpu_id,
        linux_rss_wrapper=linux_rss_wrapper,
    )

    # Interleave cal_05_scan_br and cal_06_scan_sscc across the identical (n, deg, k) sweep
    # so thermal/frequency state cancels across BR and SSCC scan measurements.
    print(
        f"[run 5-6/8] cal_05_scan_br & cal_06_scan_sscc "
        f"({len(scan_grid)} cells x {sweep_repeats} interleaved repeats, with_fvs={args.with_fvs})",
        flush=True,
    )
    cal05_rows: List[Dict[str, object]] = []
    cal06_rows: List[Dict[str, object]] = []
    cal06_fvs_rows: List[Dict[str, object]] = []
    scan_sched = spci.build_paired_schedule(
        ["A", "B"], sweep_repeats, order="counterbalanced", allow_underpowered=True
    )
    scan_pairs: List[Tuple[str, str]] = [
        (scan_sched[2 * i].config_id, scan_sched[2 * i + 1].config_id)
        for i in range(sweep_repeats)
    ]

    for n, deg, k in scan_grid:
        e_g = exact_scan_edges(n, deg)
        cli = [s_str, w_str, str(n), str(deg), str(k)]
        v_br, e_br, f_r = 2.0 * k * n, 2.0 * k * e_g, float(k)
        v_ss, e_ss = 3.0 * k * n, 3.0 * k * e_g
        w_br_expected = int(round(v_br + e_br))
        w_ss_expected = int(round(v_ss + e_ss))

        for rep_idx, pair_order in enumerate(scan_pairs):
            for slot in pair_order:
                if slot == "A":
                    stdout, _, rss_kb, aff_ok = run_pinned_kernel(
                        timed_bins[("cal_05_scan_br", "br_fixed")],
                        cli,
                        plat=plat,
                        env=env,
                        timeout_sec=args.timeout_sec,
                        expect_counters=False,
                        win_cpu_mask=win_cpu_mask,
                        linux_cpu_id=linux_cpu_id,
                        linux_rss_wrapper=linux_rss_wrapper,
                    )
                    ops, med_ns, chk = parse_cal_output(
                        stdout,
                        kernel_name="cal_05_scan_br",
                        expected_samples=args.inner_samples,
                        expected_label="c_scan_BR",
                    )
                    if ops != w_br_expected:
                        raise RuntimeError(
                            f"cal_05_scan_br(n={n}, deg={deg}, k={k}): ops={ops} != expected {w_br_expected}"
                        )
                    cal05_rows.append({
                        "repeat_idx": rep_idx,
                        "n": n,
                        "deg": deg,
                        "k": k,
                        "v": v_br,
                        "e": e_br,
                        "f": f_r,
                        "ops": ops,
                        "elapsed_ns": med_ns,
                        "checksum": chk,
                        "peak_rss_kb": rss_kb,
                        "affinity_verified": aff_ok,
                    })
                else:
                    stdout, _, rss_kb, aff_ok = run_pinned_kernel(
                        timed_bins[("cal_06_scan_sscc", "sscc")],
                        cli,
                        plat=plat,
                        env=env,
                        timeout_sec=args.timeout_sec,
                        expect_counters=False,
                        win_cpu_mask=win_cpu_mask,
                        linux_cpu_id=linux_cpu_id,
                        linux_rss_wrapper=linux_rss_wrapper,
                    )
                    ops, med_ns, chk = parse_cal_output(
                        stdout,
                        kernel_name="cal_06_scan_sscc",
                        expected_samples=args.inner_samples,
                        expected_label="c_scan_SSCC",
                    )
                    if ops != w_ss_expected:
                        raise RuntimeError(
                            f"cal_06_scan_sscc(n={n}, deg={deg}, k={k}): ops={ops} != expected {w_ss_expected}"
                        )
                    cal06_rows.append({
                        "repeat_idx": rep_idx,
                        "n": n,
                        "deg": deg,
                        "k": k,
                        "v": v_ss,
                        "e": e_ss,
                        "f": f_r,
                        "ops": ops,
                        "elapsed_ns": med_ns,
                        "checksum": chk,
                        "peak_rss_kb": rss_kb,
                        "affinity_verified": aff_ok,
                    })
            if args.with_fvs:
                stdout, _, rss_kb, aff_ok = run_pinned_kernel(
                    timed_bins[("cal_06_scan_sscc", "sscc_fvs")],
                    cli,
                    plat=plat,
                    env=env,
                    timeout_sec=args.timeout_sec,
                    expect_counters=False,
                    win_cpu_mask=win_cpu_mask,
                    linux_cpu_id=linux_cpu_id,
                    linux_rss_wrapper=linux_rss_wrapper,
                )
                ops, med_ns, chk = parse_cal_output(
                    stdout,
                    kernel_name="cal_06_scan_sscc",
                    expected_samples=args.inner_samples,
                    expected_label="c_scan_SSCC",
                )
                cal06_fvs_rows.append({
                    "repeat_idx": rep_idx,
                    "n": n,
                    "deg": deg,
                    "k": k,
                    "v": v_ss,
                    "e": e_ss,
                    "f": f_r,
                    "ops": ops,
                    "elapsed_ns": med_ns,
                    "checksum": chk,
                    "peak_rss_kb": rss_kb,
                    "affinity_verified": aff_ok,
                })

    print(
        f"[run 7/8] cal_07_maint (n={args.repeats} paired sscc_dense vs sscc_sparse, N={cal07_n}, k={cal07_k})",
        flush=True,
    )
    cal07_exe = timed_bins[("cal_07_maint", "sscc")]
    cal07_samples = run_paired_kernel(
        "cal_07_maint",
        "sscc_dense", cal07_exe, [s_str, w_str, str(cal07_n), str(cal07_k), "1"], "c_maint_dense",
        "sscc_sparse", cal07_exe, [s_str, w_str, str(cal07_n), str(cal07_k), "0"], "c_maint_sparse",
        repeats=args.repeats,
        inner_samples=args.inner_samples,
        plat=plat,
        env=env,
        timeout_sec=args.timeout_sec,
        win_cpu_mask=win_cpu_mask,
        linux_cpu_id=linux_cpu_id,
        linux_rss_wrapper=linux_rss_wrapper,
    )

    print(
        f"[run 8/8] cal_08_gc_fixed (k in {list(gc0_ks)} x {sweep_repeats} interleaved br_fixed & sscc)",
        flush=True,
    )
    cal08_br_rows: List[Dict[str, object]] = []
    cal08_ss_rows: List[Dict[str, object]] = []
    for k in gc0_ks:
        cli = [s_str, w_str, str(k)]
        paired8 = run_paired_kernel(
            "cal_08_gc_fixed",
            "br_fixed", timed_bins[("cal_08_gc_fixed", "br_fixed")], cli, "c_gc_0",
            "sscc", timed_bins[("cal_08_gc_fixed", "sscc")], cli, "c_gc_0",
            repeats=sweep_repeats,
            inner_samples=args.inner_samples,
            plat=plat,
            env=env,
            timeout_sec=args.timeout_sec,
            win_cpu_mask=win_cpu_mask,
            linux_cpu_id=linux_cpu_id,
            linux_rss_wrapper=linux_rss_wrapper,
        )
        cal08_br_rows.extend(paired8["br_fixed"])
        cal08_ss_rows.extend(paired8["sscc"])

    timing_wall_sec = round(time.perf_counter() - t_start, 3)
    if plat == "windows":
        pinned_cpu_info = spci.sample_post_sibling_idle(pinned_cpu_info)

    # ------------------------------------------------------------------
    # Phase C: Separate --runtime-counters-json isolation verification
    # ------------------------------------------------------------------
    counter_report: Optional[Dict[str, object]] = None
    if not args.no_counters:
        counter_report = run_counter_verification_pass(
            plat=plat,
            build_dir=args.build_dir,
            talqor_bin=talqor_bin,
            env=env,
            llvm_opt=args.llvm_opt,
            use_thinlto=use_thinlto,
            timeout_sec=args.timeout_sec,
            win_cpu_mask=win_cpu_mask,
            linux_cpu_id=linux_cpu_id,
            linux_rss_wrapper=linux_rss_wrapper,
        )
        if args.strict_counters and not counter_report["all_passed"]:
            raise RuntimeError("Counter isolation verification failed under --strict-counters")

    cal06_entry: Dict[str, object] = {"sweep_rows": cal06_rows}
    if args.with_fvs:
        cal06_entry["sweep_rows_fvs"] = cal06_fvs_rows

    raw_payload: Dict[str, object] = {
        "schema_version": SCHEMA_VERSION,
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "source_class": "synthetic_calibration_micros_only",
        "contains_real_or_external_data": False,
        "platform": plat_tag,
        "os_family": plat,
        "hostname": socket.gethostname(),
        "cpu_model": cpu_model,
        "talqor_version": talqor_ver,
        "build_config": {
            "backend": "llvm",
            "opt_level": "O2",
            "llvm_opt": args.llvm_opt,
            "thinlto_requested": use_thinlto,
            "thinlto_active": thinlto_active,
        },
        "execution_config": {
            "repeats": args.repeats,
            "sweep_repeats": sweep_repeats,
            "inner_samples": args.inner_samples,
            "warmup": args.warmup,
            "quick_mode": bool(args.quick),
            "with_fvs": bool(args.with_fvs),
            "pinned_cpu": pinned_cpu_info,
            "timing_wall_sec": timing_wall_sec,
        },
        "kernel_provenance": provenance,
        "counter_verification": counter_report,
        "kernels": {
            "cal_01_d_chk": {"samples": cal01_samples},
            "cal_02_d_buf": {"samples": cal02_samples},
            "cal_03_s_chk": {"samples": cal03_samples},
            "cal_04_s_ins": {"samples": cal04_samples},
            "cal_05_scan_br": {"sweep_rows": cal05_rows},
            "cal_06_scan_sscc": cal06_entry,
            "cal_07_maint": {"samples": cal07_samples},
            "cal_08_gc_fixed": {
                "sweep_rows_br": cal08_br_rows,
                "sweep_rows_sscc": cal08_ss_rows,
            },
        },
    }

    raw_output.parent.mkdir(parents=True, exist_ok=True)
    raw_output.write_text(json.dumps(raw_payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"[output] Wrote raw calibration JSON: {raw_output} (sha256={sha256_file(raw_output)})", flush=True)

    # ------------------------------------------------------------------
    # Phase D: Invoke fit_constants.py to emit calibrated constants + 95% CIs
    # ------------------------------------------------------------------
    fitted = invoke_fit_constants(raw_output, constants_output)
    fit_notes = validate_fitted_constants(fitted, allow_nonpositive=args.allow_nonpositive_fit)
    for note in fit_notes:
        print(f"[fit-warning] {note}", flush=True)
    print(format_constants_summary(fitted, constants_output), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
