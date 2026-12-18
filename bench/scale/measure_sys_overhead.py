#!/usr/bin/env python3
"""Milestone 3D System Overhead 3-Metric Gate Evaluator.

Measures and enforces the Talqor v1.8 system-overhead gates
(`docs/v18/AI_BETTER_PLAN.md` & `multilang_empirical_calibration.md §2`):
  1. Standalone AOT binary size (`<= 1.0 MB`)
  2. Empty-program kernel `PeakWorkingSetSize` RSS (`<= 8.0 MB`)
  3. `Storage x20` and `Storage x60` kernel `PeakWorkingSetSize` RSS (`<= 10.0 MB`
     + zero-leak growth check `x60 - x20 <= max_rss_growth_mb`)
  4. `Sieve x1` cold-start wall-clock latency (fresh process launch median)

Runs across selected Talqor AOT backends (`llvm`, `cranelift`) with optional
`--talqor-extra-flags` (e.g. `--cycle-collector=sscc`) and writes
`bench/scale/results/sys_overhead_latest.{json,md}`.
"""
from __future__ import annotations

import argparse
import json
import platform
import shlex
import statistics
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

SCALE_DIR = Path(__file__).resolve().parent
AWFY_DIR = SCALE_DIR.parent / "awfy"
for _p in (str(SCALE_DIR), str(AWFY_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from run_awfy import (  # noqa: E402
    DEFAULT_LLVM_BIN_DIR,
    DEFAULT_TALQOR_BIN,
    DEFAULT_VCVARS,
    FALLBACK_FROZEN_TALQOR_BIN,
    RESULT_RE,
    has_thinlto_runtime,
    load_msvc_llvm_env,
    query_version,
    resolve_binary,
    run_checked,
)
from run_scale import run_with_peak_rss  # noqa: E402


BUILD_DIR = SCALE_DIR / "build" / "sys_overhead"
RESULTS_DIR = SCALE_DIR / "results"

BYTES_PER_KB = 1024.0
BYTES_PER_MB = 1024.0 * 1024.0

EMPTY_PROGRAM_SOURCE = """// Minimal empty Talqor program for standalone binary size & idle RSS gating.
fn run_empty() -> int {
    return 0
}

let _rc = run_empty()
"""


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Measure Talqor AOT binary size, PeakWorkingSetSize RSS, and cold-start latency."
    )
    parser.add_argument(
        "--backends",
        default="llvm,cranelift",
        help="Comma-separated backends to measure from llvm,cranelift (default: llvm,cranelift).",
    )
    parser.add_argument(
        "--runs",
        type=int,
        default=5,
        help="Process launches per RSS/cold-start metric (median reported, default: 5).",
    )
    parser.add_argument(
        "--cold-runs",
        type=int,
        default=7,
        help="Fresh process launches for Sieve x1 cold-start latency (default: 7).",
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
        help="Optional extra flags passed to `talqor build` (e.g. '--cycle-collector=sscc').",
    )
    parser.add_argument(
        "--vcvars",
        default=str(DEFAULT_VCVARS),
        help=f"MSVC vcvars64.bat path on Windows (default: {DEFAULT_VCVARS}).",
    )
    parser.add_argument(
        "--max-binary-mb",
        type=float,
        default=1.0,
        help="Standalone binary size gate in MiB (default: 1.0).",
    )
    parser.add_argument(
        "--max-empty-rss-mb",
        type=float,
        default=8.0,
        help="Empty-program peak RSS gate in MiB (default: 8.0).",
    )
    parser.add_argument(
        "--max-storage60-rss-mb",
        type=float,
        default=10.0,
        help="Storage x60 peak RSS gate in MiB (default: 10.0).",
    )
    parser.add_argument(
        "--max-rss-growth-mb",
        type=float,
        default=1.5,
        help="Maximum allowed Storage x60 - x20 RSS growth in MiB (default: 1.5).",
    )
    parser.add_argument(
        "--enforce-gates",
        action="store_true",
        help="Exit non-zero if any system-overhead gate fails.",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=120.0,
        help="Per-process timeout in seconds (default: 120).",
    )
    parser.add_argument(
        "--json-out",
        default=str(RESULTS_DIR / "sys_overhead_latest.json"),
        help="Output JSON report path.",
    )
    parser.add_argument(
        "--md-out",
        default=str(RESULTS_DIR / "sys_overhead_latest.md"),
        help="Output Markdown report path.",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run gate-evaluation & Markdown formatting self-test without invoking talqor.",
    )
    return parser.parse_args()


def _verify_awfy_result(stdout: str, label: str) -> None:
    for raw_line in stdout.splitlines():
        m = RESULT_RE.match(raw_line.strip())
        if m:
            fields = dict(
                kv.split("=", 1) for kv in m.group(1).split() if "=" in kv
            )
            if fields.get("verified") == "true":
                return
    raise RuntimeError(f"{label} did not emit verified=true:\n{stdout}")


def _build_aot(
    *,
    talqor_bin: Path,
    src: Path,
    cwd: Path,
    out_dir: Path,
    name: str,
    backend: str,
    thinlto_active: bool,
    extra_flags: Sequence[str],
    env: Mapping[str, str],
) -> Tuple[Path, float, int]:
    exe_suffix = ".exe" if platform.system() == "Windows" else ""
    out_dir.mkdir(parents=True, exist_ok=True)
    stem = out_dir / f"{name}_{backend}"
    exe = out_dir / f"{name}_{backend}{exe_suffix}"

    cmd = [str(talqor_bin), "build", str(src), "-O2", f"--backend={backend}"]
    if backend == "llvm":
        cmd.append("--llvm-opt=O2")
        if thinlto_active:
            cmd.append("--thinlto")
    cmd.extend(extra_flags)
    cmd.extend(["-o", str(stem)])

    try:
        _, _, build_sec = run_checked(
            cmd,
            cwd=cwd,
            env=env,
            timeout_sec=240.0,
            label=f"Build {name} ({backend})",
        )
    except RuntimeError as err:
        if backend == "llvm" and thinlto_active and "ThinLTO runtime" in str(err):
            fb = [c for c in cmd if c != "--thinlto"]
            _, _, build_sec = run_checked(
                fb,
                cwd=cwd,
                env=env,
                timeout_sec=240.0,
                label=f"Build {name} ({backend} non-LTO)",
            )
        else:
            raise

    size_bytes = exe.stat().st_size if exe.is_file() else 0
    return exe, round(build_sec, 4), size_bytes


def _measure_rss_runs(
    cmd: Sequence[str],
    *,
    cwd: Path,
    env: Mapping[str, str],
    runs: int,
    timeout_sec: float,
    label: str,
    require_verified: bool,
) -> Dict[str, object]:
    rss_bytes: List[int] = []
    wall_ms: List[float] = []
    for idx in range(runs):
        stdout, _, elapsed_sec, peak_rss = run_with_peak_rss(
            cmd,
            cwd=cwd,
            env=env,
            timeout_sec=timeout_sec,
            label=f"{label} run {idx + 1}/{runs}",
        )
        if require_verified:
            _verify_awfy_result(stdout, f"{label} run {idx + 1}/{runs}")
        wall_ms.append(round(elapsed_sec * 1000.0, 3))
        if peak_rss is not None:
            rss_bytes.append(peak_rss)

    med_wall_ms = round(float(statistics.median(wall_ms)), 3) if wall_ms else 0.0
    med_rss_b = int(round(statistics.median(rss_bytes))) if rss_bytes else None
    max_rss_b = max(rss_bytes) if rss_bytes else None
    return {
        "runs": runs,
        "wall_ms_samples": wall_ms,
        "median_wall_ms": med_wall_ms,
        "min_wall_ms": min(wall_ms) if wall_ms else 0.0,
        "max_wall_ms": max(wall_ms) if wall_ms else 0.0,
        "rss_bytes_samples": rss_bytes,
        "median_rss_bytes": med_rss_b,
        "median_rss_mb": round(med_rss_b / BYTES_PER_MB, 3) if med_rss_b is not None else None,
        "max_rss_mb": round(max_rss_b / BYTES_PER_MB, 3) if max_rss_b is not None else None,
    }


def evaluate_gates(
    entry: Mapping[str, object],
    *,
    max_binary_mb: float,
    max_empty_rss_mb: float,
    max_storage60_rss_mb: float,
    max_rss_growth_mb: float,
) -> Dict[str, object]:
    max_bin_bytes = max(
        int(entry["binary_bytes"]["empty"]),
        int(entry["binary_bytes"]["sieve"]),
        int(entry["binary_bytes"]["storage"]),
    )
    max_bin_mb = max_bin_bytes / BYTES_PER_MB
    empty_rss = entry["empty"]["median_rss_mb"]
    s20_rss = entry["storage_x20"]["median_rss_mb"]
    s60_rss = entry["storage_x60"]["median_rss_mb"]

    bin_ok = max_bin_mb <= max_binary_mb
    empty_ok = (empty_rss <= max_empty_rss_mb) if empty_rss is not None else None
    s60_ok = (s60_rss <= max_storage60_rss_mb) if s60_rss is not None else None
    growth_mb = (
        round(float(s60_rss) - float(s20_rss), 3)
        if (s20_rss is not None and s60_rss is not None)
        else None
    )
    growth_ok = (growth_mb <= max_rss_growth_mb) if growth_mb is not None else None

    checks = [bin_ok]
    for flag in (empty_ok, s60_ok, growth_ok):
        if flag is not None:
            checks.append(flag)

    return {
        "max_binary_mb": round(max_bin_mb, 4),
        "binary_le_gate": bin_ok,
        "empty_rss_le_gate": empty_ok,
        "storage_x60_rss_le_gate": s60_ok,
        "storage_rss_growth_mb": growth_mb,
        "storage_rss_growth_le_gate": growth_ok,
        "all_passed": all(checks),
    }


def render_markdown(payload: Mapping[str, object]) -> str:
    meta = payload["meta"]
    backends = payload["backends"]
    lines: List[str] = [
        "# Talqor System Overhead 3-Metric Gate Report",
        "",
        f"- **Generated (UTC)**: `{meta['timestamp_utc']}`",
        f"- **Talqor**: `{meta['talqor_version']}` (ThinLTO=`{meta['thinlto_active']}`, extra=`{meta['talqor_extra_flags'] or '(default)'}`)",
        f"- **Gates**: Binary `<= {meta['gates']['max_binary_mb']:.1f} MB` | Empty RSS `<= {meta['gates']['max_empty_rss_mb']:.1f} MB` | `Storage x60` RSS `<= {meta['gates']['max_storage60_rss_mb']:.1f} MB` | `x60 - x20` Growth `<= {meta['gates']['max_rss_growth_mb']:.1f} MB`",
        "",
        "| Backend | Cold Start `Sieve x1` (ms) | Empty RSS (MB) | `Storage x20` RSS (MB) | `Storage x60` RSS (MB) | Growth (MB) | Standalone Binary (KB: empty / sieve / storage) | Gate |",
        "|---|---:|---:|---:|---:|---:|---:|---|",
    ]
    for be_name, entry in backends.items():
        cold = entry["sieve_x1_cold"]["median_wall_ms"]
        e_rss = entry["empty"]["median_rss_mb"]
        s20 = entry["storage_x20"]["median_rss_mb"]
        s60 = entry["storage_x60"]["median_rss_mb"]
        g = entry["gates"]
        b = entry["binary_bytes"]
        bins = (
            f"{b['empty'] / BYTES_PER_KB:.1f} / "
            f"{b['sieve'] / BYTES_PER_KB:.1f} / "
            f"{b['storage'] / BYTES_PER_KB:.1f}"
        )
        fmt_mb = lambda v: f"{v:.2f}" if v is not None else "n/a"
        status = "**PASS**" if g["all_passed"] else "**FAIL**"
        lines.append(
            f"| `{be_name}` | {cold:.1f} | {fmt_mb(e_rss)} | {fmt_mb(s20)} | "
            f"{fmt_mb(s60)} | {fmt_mb(g['storage_rss_growth_mb'])} | {bins} | {status} |"
        )
    lines.append("")
    return "\n".join(lines)


def run_self_test() -> int:
    dummy_entry = {
        "binary_bytes": {"empty": 240_000, "sieve": 245_000, "storage": 250_000},
        "empty": {"median_rss_mb": 5.2},
        "storage_x20": {"median_rss_mb": 5.8},
        "storage_x60": {"median_rss_mb": 5.8},
        "sieve_x1_cold": {"median_wall_ms": 50.5},
    }
    gates = evaluate_gates(
        dummy_entry,
        max_binary_mb=1.0,
        max_empty_rss_mb=8.0,
        max_storage60_rss_mb=10.0,
        max_rss_growth_mb=1.5,
    )
    assert gates["all_passed"] is True
    assert gates["storage_rss_growth_mb"] == 0.0
    dummy_entry["gates"] = gates
    md = render_markdown(
        {
            "meta": {
                "timestamp_utc": "2026-12-18T00:00:00Z",
                "talqor_version": "Talqor v1.7.0",
                "thinlto_active": True,
                "talqor_extra_flags": [],
                "gates": {
                    "max_binary_mb": 1.0,
                    "max_empty_rss_mb": 8.0,
                    "max_storage60_rss_mb": 10.0,
                    "max_rss_growth_mb": 1.5,
                },
            },
            "backends": {"llvm": dummy_entry},
        }
    )
    assert "**PASS**" in md and "| `llvm` |" in md
    print("[sys-overhead] SELF_TEST_OK")
    return 0


def main() -> int:
    args = parse_args()
    if args.self_test:
        return run_self_test()

    backends = [b.strip() for b in args.backends.split(",") if b.strip()]
    unknown = [b for b in backends if b not in ("llvm", "cranelift")]
    if unknown:
        raise ValueError(f"Unknown backend(s): {', '.join(unknown)}")

    extra_flags = (
        shlex.split(args.talqor_extra_flags)
        if args.talqor_extra_flags.strip()
        else []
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

    empty_src = BUILD_DIR / "empty_overhead.tq"
    empty_src.write_text(EMPTY_PROGRAM_SOURCE, encoding="utf-8", newline="\n")
    awfy_tq_dir = AWFY_DIR / "talqor"
    sieve_src = awfy_tq_dir / "sieve.tq"
    storage_src = awfy_tq_dir / "storage.tq"

    backend_results: Dict[str, Dict[str, object]] = {}
    all_passed = True

    for backend in backends:
        print(f"[sys-overhead] Measuring backend `{backend}`...")
        empty_exe, empty_bsec, empty_bytes = _build_aot(
            talqor_bin=talqor_bin,
            src=empty_src,
            cwd=BUILD_DIR,
            out_dir=BUILD_DIR,
            name="empty_overhead",
            backend=backend,
            thinlto_active=thinlto_active,
            extra_flags=extra_flags,
            env=msvc_llvm_env,
        )
        sieve_exe, sieve_bsec, sieve_bytes = _build_aot(
            talqor_bin=talqor_bin,
            src=sieve_src,
            cwd=awfy_tq_dir,
            out_dir=BUILD_DIR,
            name="sieve_overhead",
            backend=backend,
            thinlto_active=thinlto_active,
            extra_flags=extra_flags,
            env=msvc_llvm_env,
        )
        storage_exe, storage_bsec, storage_bytes = _build_aot(
            talqor_bin=talqor_bin,
            src=storage_src,
            cwd=awfy_tq_dir,
            out_dir=BUILD_DIR,
            name="storage_overhead",
            backend=backend,
            thinlto_active=thinlto_active,
            extra_flags=extra_flags,
            env=msvc_llvm_env,
        )

        empty_stats = _measure_rss_runs(
            [str(empty_exe)],
            cwd=BUILD_DIR,
            env=msvc_llvm_env,
            runs=args.runs,
            timeout_sec=args.timeout,
            label=f"Empty ({backend})",
            require_verified=False,
        )
        sieve_cold_stats = _measure_rss_runs(
            [str(sieve_exe), "1", "0", "1", "1"],
            cwd=awfy_tq_dir,
            env=msvc_llvm_env,
            runs=args.cold_runs,
            timeout_sec=args.timeout,
            label=f"Sieve x1 cold ({backend})",
            require_verified=True,
        )
        storage_x20_stats = _measure_rss_runs(
            [str(storage_exe), "1", "0", "20", "1"],
            cwd=awfy_tq_dir,
            env=msvc_llvm_env,
            runs=args.runs,
            timeout_sec=args.timeout,
            label=f"Storage x20 ({backend})",
            require_verified=True,
        )
        storage_x60_stats = _measure_rss_runs(
            [str(storage_exe), "1", "0", "60", "1"],
            cwd=awfy_tq_dir,
            env=msvc_llvm_env,
            runs=args.runs,
            timeout_sec=args.timeout,
            label=f"Storage x60 ({backend})",
            require_verified=True,
        )

        entry: Dict[str, object] = {
            "build_sec": {
                "empty": empty_bsec,
                "sieve": sieve_bsec,
                "storage": storage_bsec,
            },
            "binary_bytes": {
                "empty": empty_bytes,
                "sieve": sieve_bytes,
                "storage": storage_bytes,
            },
            "empty": empty_stats,
            "sieve_x1_cold": sieve_cold_stats,
            "storage_x20": storage_x20_stats,
            "storage_x60": storage_x60_stats,
        }
        gates = evaluate_gates(
            entry,
            max_binary_mb=args.max_binary_mb,
            max_empty_rss_mb=args.max_empty_rss_mb,
            max_storage60_rss_mb=args.max_storage60_rss_mb,
            max_rss_growth_mb=args.max_rss_growth_mb,
        )
        entry["gates"] = gates
        if not gates["all_passed"]:
            all_passed = False
        backend_results[backend] = entry

    payload: Dict[str, object] = {
        "meta": {
            "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "talqor_bin": str(talqor_bin),
            "talqor_version": tq_ver,
            "thinlto_active": thinlto_active,
            "talqor_extra_flags": extra_flags,
            "runs": args.runs,
            "cold_runs": args.cold_runs,
            "gates": {
                "max_binary_mb": args.max_binary_mb,
                "max_empty_rss_mb": args.max_empty_rss_mb,
                "max_storage60_rss_mb": args.max_storage60_rss_mb,
                "max_rss_growth_mb": args.max_rss_growth_mb,
            },
        },
        "all_passed": all_passed,
        "backends": backend_results,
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

    print("\n" + md_text, end="")
    print(f"[sys-overhead] Wrote JSON:     {json_out}")
    print(f"[sys-overhead] Wrote Markdown: {md_out}")

    if args.enforce_gates and not all_passed:
        print("[FAIL] One or more system-overhead gates failed.", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
