#!/usr/bin/env python3
"""Automated runner & cross-language checksum verifier for Milestone 4D(1).

Builds and runs the SSA IR Optimization & Incremental CFG/Dominator/GVN Rewriting
Engine across:
  - C++17 reference baseline (`clang++ -O2 -std=c++17 -Wall -Wextra -Werror`)
  - Talqor Cranelift `-O2` (`br-fixed`)
  - Talqor LLVM `-O2` (`br-fixed`, `br-adaptive`, `sscc`)

Verifies bit-for-bit `CHECKSUM` and `STATS` parity across `(N, rho_write_pct,
survival_pct, epochs)` sweeps and optionally captures separate unmixed
`--runtime-counters-json` GC/SSCC counters when `--with-counters` is passed.
"""
from __future__ import annotations

import argparse
import json
import re
import statistics
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

REAL_APP_DIR = Path(__file__).resolve().parent
REPO_ROOT = REAL_APP_DIR.parent.parent
BUILD_DIR = REAL_APP_DIR / "build"
RESULTS_DIR = REAL_APP_DIR / "results"
AWFY_DIR = REAL_APP_DIR.parent / "awfy"

if str(AWFY_DIR) not in sys.path:
    sys.path.insert(0, str(AWFY_DIR))
try:
    import win_proc as _win_proc  # type: ignore[import-not-found]
except Exception:
    _win_proc = None

DEFAULT_TQ_SRC = REAL_APP_DIR / "ir_opt_engine.tq"
DEFAULT_CPP_SRC = REAL_APP_DIR / "ir_opt_engine.cpp"
DEFAULT_TALQOR_BIN = REPO_ROOT / "target" / "release" / "talqor.exe"
DEFAULT_CLANG_BIN = Path(r"G:\Programs\LLVM\bin\clang++.exe")

PHASE_RE = re.compile(
    r"^PHASE_US\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s*$"
)
STATS_RE = re.compile(r"^STATS\s+([0-9 ]+)\s*$")
CHECKSUM_RE = re.compile(r"^CHECKSUM\s+([0-9]+)\s*$")
RESULT_VERIFIED_RE = re.compile(r"^RESULT\b.*\bverified=true\b")

ALL_LANES = (
    "cpp_clang_o2",
    "talqor_cranelift_br_fixed",
    "talqor_llvm_br_fixed",
    "talqor_llvm_br_adaptive",
    "talqor_llvm_sscc",
)

DEFAULT_LANES = (
    "cpp_clang_o2",
    "talqor_cranelift_br_fixed",
    "talqor_llvm_br_adaptive",
    "talqor_llvm_sscc",
)

LANE_BUILD_SPECS: Dict[str, Tuple[str, str]] = {
    "talqor_cranelift_br_fixed": ("cranelift", "br-fixed"),
    "talqor_llvm_br_fixed": ("llvm", "br-fixed"),
    "talqor_llvm_br_adaptive": ("llvm", "br-adaptive"),
    "talqor_llvm_sscc": ("llvm", "sscc"),
}


def parse_csv_ints(raw: str) -> List[int]:
    vals = [x.strip() for x in raw.split(",") if x.strip()]
    return [int(x) for x in vals]


def parse_csv_strs(raw: str) -> List[str]:
    return [x.strip() for x in raw.split(",") if x.strip()]


def build_lane(
    lane: str,
    *,
    talqor_bin: Path,
    clang_bin: Path,
    tq_src: Path,
    cpp_src: Path,
    counters: bool,
    timeout_sec: float,
) -> Tuple[Path, float, int]:
    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    suffix = "_counters" if counters else ""
    if lane == "cpp_clang_o2":
        if counters:
            raise ValueError("C++17 lane does not support --runtime-counters-json")
        exe = BUILD_DIR / "ir_opt_cpp_clang_o2.exe"
        cmd = [
            str(clang_bin),
            "-O2",
            "-std=c++17",
            "-Wall",
            "-Wextra",
            "-Werror",
            str(cpp_src),
            "-o",
            str(exe),
        ]
    else:
        backend, cc = LANE_BUILD_SPECS[lane]
        exe = BUILD_DIR / f"ir_opt_{lane}{suffix}.exe"
        cmd = [
            str(talqor_bin),
            "build",
            str(tq_src),
            f"--backend={backend}",
            f"--cycle-collector={cc}",
            "-O2",
            "-o",
            str(exe),
        ]
        if counters:
            cmd.append("--runtime-counters-json")

    t0 = time.perf_counter()
    proc = subprocess.run(
        cmd,
        cwd=str(REAL_APP_DIR),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout_sec,
    )
    elapsed = time.perf_counter() - t0
    if proc.returncode != 0:
        raise RuntimeError(
            f"Build failed for {lane} (exit={proc.returncode}):\n"
            f"CMD: {' '.join(cmd)}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return exe, elapsed, exe.stat().st_size


def parse_counters_line(stderr: str) -> Optional[Dict[str, object]]:
    for line in reversed(stderr.splitlines()):
        s = line.strip()
        if s.startswith("RUNTIME_COUNTERS_JSON "):
            s = s[len("RUNTIME_COUNTERS_JSON "):].strip()
        if s.startswith("{") and s.endswith("}"):
            try:
                obj = json.loads(s)
            except json.JSONDecodeError:
                continue
            if isinstance(obj, dict):
                return obj
    return None


def run_point(
    exe: Path,
    *,
    samples: int,
    warmup: int,
    n: int,
    rho: int,
    survival: int,
    epochs: int,
    timeout_sec: float,
    expect_counters: bool,
    cpu_affinity_mask: Optional[int] = None,
) -> Dict[str, object]:
    cmd = [
        str(exe),
        str(samples),
        str(warmup),
        str(n),
        str(rho),
        str(survival),
        str(epochs),
    ]
    peak_rss_bytes: Optional[int] = None
    affinity_verified = cpu_affinity_mask is None
    if _win_proc is not None and cpu_affinity_mask is not None:
        res = _win_proc.run_process(
            cmd,
            cwd=REAL_APP_DIR,
            env=None,
            timeout_sec=timeout_sec,
            label=f"run {exe.name}",
            cpu_affinity_mask=cpu_affinity_mask,
            measure_job_rss=False,
        )
        stdout = res.stdout
        stderr = res.stderr
        peak_rss_bytes = res.peak_rss_bytes
        affinity_verified = res.affinity_verified
    else:
        proc = subprocess.run(
            cmd,
            cwd=str(REAL_APP_DIR),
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
    stats_count = 0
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
            cur_stats = [int(tok) for tok in ms.group(1).split()]
            if stats_line is None:
                stats_line = cur_stats
            elif cur_stats != stats_line:
                raise RuntimeError(
                    f"Non-deterministic STATS across samples for {' '.join(cmd)}: "
                    f"got={cur_stats} expected={stats_line}"
                )
            stats_count += 1
            continue
        mc = CHECKSUM_RE.match(line)
        if mc:
            checksum = int(mc.group(1))
            continue
        if RESULT_VERIFIED_RE.match(line):
            verified = True

    if (
        not verified
        or checksum is None
        or stats_line is None
        or len(phases) != samples
        or stats_count != samples
    ):
        raise RuntimeError(
            f"Malformed output for {' '.join(cmd)}:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
        )

    out: Dict[str, object] = {
        "n": n,
        "rho_write_pct": rho,
        "survival_pct": survival,
        "epochs": epochs,
        "checksum": checksum,
        "stats": stats_line,
        "build_median_ms": round(statistics.median(p[0] for p in phases) / 1000.0, 3),
        "work_median_ms": round(statistics.median(p[1] for p in phases) / 1000.0, 3),
        "drop_median_ms": round(statistics.median(p[2] for p in phases) / 1000.0, 3),
        "total_median_ms": round(statistics.median(p[3] for p in phases) / 1000.0, 3),
        "samples_total_us": [round(p[3], 3) for p in phases],
        "peak_rss_mb": round(peak_rss_bytes / (1024 * 1024), 2) if peak_rss_bytes is not None else None,
        "affinity_verified": affinity_verified,
    }
    if expect_counters:
        out["counters"] = parse_counters_line(stderr)
    return out


def build_points(args: argparse.Namespace) -> List[Tuple[int, int, int, int]]:
    if args.quick:
        pts = [
            (10000, 0, 50, args.epochs),
            (10000, 10, 50, args.epochs),
            (10000, 50, 10, args.epochs),
            (10000, 50, 50, args.epochs),
            (10000, 50, 90, args.epochs),
            (10000, 100, 50, args.epochs),
            (50000, 50, 50, min(args.epochs, 3)),
        ]
        return pts
    scales = parse_csv_ints(args.scales)
    rhos = parse_csv_ints(args.rhos)
    survivals = parse_csv_ints(args.survivals)
    return [(n, rho, surv, args.epochs) for n in scales for rho in rhos for surv in survivals]


def render_markdown(report: Dict[str, object]) -> str:
    cpu_info = report.get("cpu_selection") or {}
    pin_desc = cpu_info.get("profile", "none")
    if cpu_info.get("cpu_index") is not None:
        pin_desc = f"{pin_desc} (cpu={cpu_info['cpu_index']}, mask={cpu_info.get('mask_hex')}, sib_idle_ok={cpu_info.get('sibling_idle_ok')})"
    lines = [
        "# Milestone 4D(1) Real Mutable Object-Graph Benchmark (`ir_opt_engine`)",
        "",
        f"- Generated: `{report['generated_utc']}`",
        f"- Talqor binary: `{report['talqor_bin']}`",
        f"- Clang++ binary: `{report['clang_bin']}`",
        f"- CPU pinning: `{pin_desc}`",
        f"- Checksum parity: `{'PASS' if report['parity_ok'] else 'FAIL'}`",
        "",
        "## Compile Summary",
        "",
        "| Lane | Build (s) | Binary (MB) |",
        "| --- | ---: | ---: |",
    ]
    for lane, meta in report["compile"].items():
        lines.append(
            f"| `{lane}` | {meta['build_sec']:.3f} | {meta['binary_bytes'] / (1024 * 1024):.2f} |"
        )

    lines.extend(
        [
            "",
            "## Timing Matrix (Uninstrumented Median ms)",
            "",
            "| N | rho% | survival% | epochs | Lane | build_ms | work_ms | drop_ms | total_ms | checksum |",
            "| ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: |",
        ]
    )
    for row in report["timing_rows"]:
        lines.append(
            f"| {row['n']} | {row['rho_write_pct']} | {row['survival_pct']} | {row['epochs']} | "
            f"`{row['lane']}` | {row['build_median_ms']:.2f} | {row['work_median_ms']:.2f} | "
            f"{row['drop_median_ms']:.2f} | {row['total_median_ms']:.2f} | `{row['checksum']}` |"
        )

    counter_rows = report.get("counter_rows", [])
    if counter_rows:
        lines.extend(
            [
                "",
                "## Runtime Counters (`--runtime-counters-json`, separate binaries, samples=1, warmup=0)",
                "",
                "| N | rho% | survival% | Lane | arc_alloc | arc_dealloc | gc_collects | cycles_reclaimed | purple_enq | sscc_minor | sscc_major | s_old_peak | sscc_dyn_barriers | gc_ms | max_pause_ms |",
                "| ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
            ]
        )
        for row in counter_rows:
            c = row.get("counters") or {}
            gc_ms = (float(c["gc_time_ns"]) / 1e6) if "gc_time_ns" in c else None
            pause_ms = (float(c["gc_max_pause_ns"]) / 1e6) if "gc_max_pause_ns" in c else None
            lines.append(
                f"| {row['n']} | {row['rho_write_pct']} | {row['survival_pct']} | `{row['lane']}` | "
                f"{c.get('allocation_count', '?')} | {c.get('arc_deallocations', '?')} | "
                f"{c.get('gc_collects', '?')} | {c.get('gc_cycles_reclaimed', '?')} | "
                f"{c.get('purple_enqueued', '?')} | {c.get('sscc_minor_collects', '?')} | "
                f"{c.get('sscc_major_collects', '?')} | {c.get('sscc_s_old_peak', '?')} | "
                f"{c.get('sscc_dyn_barriers_executed', '?')} | "
                f"{f'{gc_ms:.1f}' if gc_ms is not None else '?'} | "
                f"{f'{pause_ms:.1f}' if pause_ms is not None else '?'} |"
            )

        causal_keys = (
            "total_nodes_visited",
            "max_scan_nodes",
            "trial_time_ns",
            "tarjan_time_ns",
            "rescue_time_ns",
            "cascade_free_time_ns",
        )
        if any(any(k in (r.get("counters") or {}) for k in causal_keys) for r in counter_rows):
            lines.extend(
                [
                    "",
                    "### Milestone 4.0d Causal Collector Counters",
                    "",
                    "| N | rho% | survival% | Lane | total_nodes_visited | max_scan_nodes | trial_ms | tarjan_ms | rescue_ms | cascade_free_ms |",
                    "| ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |",
                ]
            )
            for row in counter_rows:
                c = row.get("counters") or {}
                def _ms(key: str) -> str:
                    return f"{float(c[key]) / 1e6:.2f}" if key in c else "?"
                lines.append(
                    f"| {row['n']} | {row['rho_write_pct']} | {row['survival_pct']} | `{row['lane']}` | "
                    f"{c.get('total_nodes_visited', '?')} | {c.get('max_scan_nodes', '?')} | "
                    f"{_ms('trial_time_ns')} | {_ms('tarjan_time_ns')} | "
                    f"{_ms('rescue_time_ns')} | {_ms('cascade_free_time_ns')} |"
                )

    lines.append("")
    return "\n".join(lines)


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Run Milestone 4D(1) ir_opt_engine benchmark suite.")
    p.add_argument("--lanes", default=",".join(DEFAULT_LANES))
    p.add_argument("--scales", default="10000,50000,200000")
    p.add_argument("--rhos", default="0,10,50,100")
    p.add_argument("--survivals", default="10,50,90")
    p.add_argument("--epochs", type=int, default=4)
    p.add_argument("--samples", type=int, default=3)
    p.add_argument("--warmup", type=int, default=1)
    p.add_argument("--quick", action="store_true", help="Run representative 7-point parity sweep.")
    p.add_argument("--with-counters", action="store_true", help="Run separate --runtime-counters-json binaries.")
    p.add_argument(
        "--pin-core",
        default="none",
        choices=("none", "p_core", "e_core"),
        help="Optional Windows CPU affinity pinning via bench/awfy/win_proc.py (default: none).",
    )
    p.add_argument("--timeout", type=float, default=300.0)
    p.add_argument("--talqor-bin", default=str(DEFAULT_TALQOR_BIN))
    p.add_argument("--clang-bin", default=str(DEFAULT_CLANG_BIN))
    p.add_argument("--out-json", default=str(RESULTS_DIR / "real_app_latest.json"))
    p.add_argument("--out-md", default=str(RESULTS_DIR / "real_app_latest.md"))
    return p.parse_args()


def main() -> int:
    args = parse_args()
    lanes = parse_csv_strs(args.lanes)
    for lane in lanes:
        if lane not in ALL_LANES:
            raise ValueError(f"Unknown lane '{lane}'. Available: {', '.join(ALL_LANES)}")

    talqor_bin = Path(args.talqor_bin)
    clang_bin = Path(args.clang_bin)
    points = build_points(args)

    cpu_sel_dict: Dict[str, object] = {"profile": "none"}
    cpu_mask: Optional[int] = None
    if args.pin_core != "none":
        if _win_proc is None:
            raise RuntimeError("--pin-core requested but bench/awfy/win_proc.py could not be imported")
        sel = _win_proc.select_core_for_profile(args.pin_core)
        cpu_mask = sel.mask
        cpu_sel_dict = sel.to_dict()
        print(f"[pin] {cpu_sel_dict}")

    compile_meta: Dict[str, Dict[str, object]] = {}
    timed_exes: Dict[str, Path] = {}
    counter_exes: Dict[str, Path] = {}

    for lane in lanes:
        exe, bsec, bbytes = build_lane(
            lane,
            talqor_bin=talqor_bin,
            clang_bin=clang_bin,
            tq_src=DEFAULT_TQ_SRC,
            cpp_src=DEFAULT_CPP_SRC,
            counters=False,
            timeout_sec=args.timeout,
        )
        timed_exes[lane] = exe
        compile_meta[lane] = {"build_sec": round(bsec, 4), "binary_bytes": bbytes}
        print(f"[build] {lane}: {bsec:.2f}s ({bbytes / (1024 * 1024):.2f} MB)")

        if args.with_counters and lane != "cpp_clang_o2":
            cexe, cbsec, cbbytes = build_lane(
                lane,
                talqor_bin=talqor_bin,
                clang_bin=clang_bin,
                tq_src=DEFAULT_TQ_SRC,
                cpp_src=DEFAULT_CPP_SRC,
                counters=True,
                timeout_sec=args.timeout,
            )
            counter_exes[lane] = cexe
            print(f"[build-counters] {lane}: {cbsec:.2f}s ({cbbytes / (1024 * 1024):.2f} MB)")

    timing_rows: List[Dict[str, object]] = []
    counter_rows: List[Dict[str, object]] = []
    parity_ok = True
    ref_map: Dict[Tuple[int, int, int, int], Tuple[int, List[int]]] = {}

    for n, rho, surv, ep in points:
        key = (n, rho, surv, ep)
        for lane in lanes:
            row = run_point(
                timed_exes[lane],
                samples=args.samples,
                warmup=args.warmup,
                n=n,
                rho=rho,
                survival=surv,
                epochs=ep,
                timeout_sec=args.timeout,
                expect_counters=False,
                cpu_affinity_mask=cpu_mask,
            )
            row["lane"] = lane
            timing_rows.append(row)
            chk = int(row["checksum"])
            sts = list(row["stats"])
            if key not in ref_map:
                ref_map[key] = (chk, sts)
            elif (chk, sts) != ref_map[key]:
                parity_ok = False
                print(
                    f"[MISMATCH] {key} lane={lane}: got=({chk}, {sts}) expected={ref_map[key]}",
                    file=sys.stderr,
                )
            print(
                f"[run] N={n} rho={rho} surv={surv} ep={ep} {lane}: "
                f"total={row['total_median_ms']:.2f}ms (work={row['work_median_ms']:.2f}ms, "
                f"drop={row['drop_median_ms']:.2f}ms) chk={chk}"
            )

        if args.with_counters:
            for lane, cexe in counter_exes.items():
                crow = run_point(
                    cexe,
                    samples=1,
                    warmup=0,
                    n=n,
                    rho=rho,
                    survival=surv,
                    epochs=ep,
                    timeout_sec=args.timeout,
                    expect_counters=True,
                    cpu_affinity_mask=cpu_mask,
                )
                crow["lane"] = lane
                c_chk = int(crow["checksum"])
                c_sts = list(crow["stats"])
                if key not in ref_map:
                    ref_map[key] = (c_chk, c_sts)
                elif (c_chk, c_sts) != ref_map[key]:
                    parity_ok = False
                    print(
                        f"[MISMATCH-COUNTERS] {key} lane={lane}: got=({c_chk}, {c_sts}) "
                        f"expected={ref_map[key]}",
                        file=sys.stderr,
                    )
                if not isinstance(crow.get("counters"), dict):
                    parity_ok = False
                    print(
                        f"[MISSING-COUNTERS] {key} lane={lane}: missing RUNTIME_COUNTERS_JSON",
                        file=sys.stderr,
                    )
                counter_rows.append(crow)

    report: Dict[str, object] = {
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "talqor_bin": str(talqor_bin),
        "clang_bin": str(clang_bin),
        "cpu_selection": cpu_sel_dict,
        "parity_ok": parity_ok,
        "compile": compile_meta,
        "timing_rows": timing_rows,
        "counter_rows": counter_rows,
    }

    out_json = Path(args.out_json)
    out_md = Path(args.out_md)
    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_md.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    out_md.write_text(render_markdown(report), encoding="utf-8", newline="\n")
    print(f"[done] parity_ok={parity_ok} json={out_json} md={out_md}")
    return 0 if parity_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
