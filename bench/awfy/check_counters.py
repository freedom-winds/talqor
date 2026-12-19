#!/usr/bin/env python3
"""Milestone 3B+ runtime-counter regression & same-compiler ablation checker.

Builds selected AWFY Talqor benchmarks with `--runtime-counters-json`, executes
a fixed deterministic workload (`samples=1, warmup=0, batch=<N>`), verifies
mandatory checksums (`verified=true`), parses `RUNTIME_COUNTERS_JSON` from
stderr/stdout, checks leak invariance, and optionally compares against a
same-compiler baseline flag set (e.g. `--baseline-flags "--no-layer2"`).
"""
from __future__ import annotations

import argparse
import json
import platform
import re
import shlex
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

AWFY_DIR = Path(__file__).resolve().parent
if str(AWFY_DIR) not in sys.path:
    sys.path.insert(0, str(AWFY_DIR))

from run_awfy import (  # noqa: E402
    BUILD_DIR,
    DEFAULT_LLVM_BIN_DIR,
    DEFAULT_TALQOR_BIN,
    DEFAULT_VCVARS,
    FALLBACK_FROZEN_TALQOR_BIN,
    RESULTS_DIR,
    RESULT_RE,
    has_thinlto_runtime,
    load_msvc_llvm_env,
    query_version,
    resolve_binary,
    run_checked,
)
from suite import BenchmarkSpec, select_suite, source_path  # noqa: E402


COUNTERS_PREFIX = "RUNTIME_COUNTERS_JSON "
DEFAULT_BENCHMARKS = "towers,list,storage"

TRACKED_KEYS = (
    "allocation_count",
    "allocation_bytes",
    "arc_retain_calls",
    "arc_release_calls",
    "arc_deallocations",
    "bounds_checks",
    "list_capacity_grows",
    "gc_collects",
    "gc_cycles_reclaimed",
    "gc_time_ns",
    "purple_enqueued",
    "sscc_witnesses_inserted",
    "sscc_barriers_emitted",
    "sscc_barriers_eliminated_diffscc",
    "sscc_barriers_eliminated_fresh",
    "sscc_barriers_eliminated_unique",
    "sscc_barriers_eliminated_leaf",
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


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description=(
            "AWFY Talqor --runtime-counters-json regression & ablation checker "
            "(Towers / List / Storage by default)."
        )
    )
    parser.add_argument(
        "--benchmarks",
        default=DEFAULT_BENCHMARKS,
        help=(
            f"Comma-separated AWFY benchmark slugs or 'all' for all 9 microbenchmarks "
            f"(default: {DEFAULT_BENCHMARKS})."
        ),
    )
    parser.add_argument(
        "--batch",
        type=int,
        default=10,
        help="Deterministic inner batch count for counter runs (default: 10).",
    )
    parser.add_argument(
        "--backend",
        choices=("llvm", "cranelift", "both"),
        default="llvm",
        help="Talqor backend(s) to check (default: llvm).",
    )
    parser.add_argument(
        "--no-lto",
        action="store_true",
        help="Disable --thinlto when building with --backend=llvm.",
    )
    parser.add_argument(
        "--talqor-bin",
        default="",
        help="Path to talqor executable (default: target/release/talqor.exe).",
    )
    parser.add_argument(
        "--vcvars",
        default=str(DEFAULT_VCVARS),
        help=f"MSVC vcvars64.bat path on Windows (default: {DEFAULT_VCVARS}).",
    )
    parser.add_argument(
        "--flags",
        default="",
        help="Extra flags passed to candidate `talqor build` (e.g. '--cycle-collector=sscc').",
    )
    parser.add_argument(
        "--baseline-flags",
        default="",
        help=(
            "Optional same-compiler baseline flags to diff against "
            "(e.g. '--no-layer2' or '--no-layer1')."
        ),
    )
    parser.add_argument(
        "--min-towers-arc-drop-pct",
        type=float,
        default=None,
        help=(
            "If set alongside --baseline-flags, assert Towers total ARC calls "
            "(retain+release) drop by at least this percentage."
        ),
    )
    parser.add_argument(
        "--max-static-residual",
        type=int,
        default=32,
        help=(
            "Maximum allowed O(1) process-static/CLI-arg residual "
            "(allocation_count - arc_deallocations, default: 32)."
        ),
    )
    parser.add_argument(
        "--check-leak-invariance",
        action="store_true",
        help=(
            "Also execute each candidate binary at 2*batch and assert the "
            "residual (allocation_count - arc_deallocations) is batch-invariant."
        ),
    )
    parser.add_argument(
        "--assert-sscc-zero-purple",
        action="store_true",
        help="Assert purple_enqueued == 0 on candidate runs (for 3C+ SSCC mode).",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=300.0,
        help="Per-process execution timeout in seconds (default: 300).",
    )
    parser.add_argument(
        "--json-out",
        default=str(RESULTS_DIR / "counters_latest.json"),
        help="Output JSON report path.",
    )
    parser.add_argument(
        "--md-out",
        default="",
        help="Optional Markdown report path.",
    )
    return parser.parse_args()


def parse_counters_output(
    stdout: str, stderr: str, label: str
) -> Dict[str, int]:
    verified = False
    for raw_line in stdout.splitlines():
        line = raw_line.strip()
        m_res = RESULT_RE.match(line)
        if m_res:
            fields = dict(
                kv.split("=", 1) for kv in m_res.group(1).split() if "=" in kv
            )
            if fields.get("verified") == "true":
                verified = True
    if not verified:
        raise RuntimeError(
            f"{label} did not report verified=true:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
        )

    payload: Optional[Dict[str, object]] = None
    for stream in (stderr, stdout):
        for raw_line in stream.splitlines():
            line = raw_line.strip()
            if line.startswith(COUNTERS_PREFIX):
                json_str = line[len(COUNTERS_PREFIX) :].strip()
                payload = json.loads(json_str)
                break
        if payload is not None:
            break

    if payload is None:
        raise RuntimeError(
            f"{label} did not emit `{COUNTERS_PREFIX}{{...}}` on stderr/stdout:\n"
            f"STDOUT:\n{stdout}\nSTDERR:\n{stderr}"
        )

    return {k: int(v) for k, v in payload.items() if isinstance(v, (int, float))}


def summarize_counters(counters: Mapping[str, int]) -> Dict[str, object]:
    allocs = int(counters.get("allocation_count", 0))
    deallocs = int(counters.get("arc_deallocations", 0))
    retains = int(counters.get("arc_retain_calls", 0))
    releases = int(counters.get("arc_release_calls", 0))

    emitted = int(counters.get("sscc_barriers_emitted", 0))
    elim_diff = int(counters.get("sscc_barriers_eliminated_diffscc", 0))
    elim_fresh = int(counters.get("sscc_barriers_eliminated_fresh", 0))
    elim_unique = int(counters.get("sscc_barriers_eliminated_unique", 0))
    elim_leaf = int(counters.get("sscc_barriers_eliminated_leaf", 0))
    elim_total = elim_diff + elim_fresh + elim_unique + elim_leaf
    sites_total = emitted + elim_total
    elision_pct = (
        round((100.0 * elim_total) / sites_total, 2) if sites_total > 0 else None
    )

    out: Dict[str, object] = {k: int(counters.get(k, 0)) for k in TRACKED_KEYS}
    out["arc_total_calls"] = retains + releases
    out["static_residual"] = allocs - deallocs
    out["sscc_barriers_eliminated_total"] = elim_total
    out["sscc_static_sites_total"] = sites_total
    out["sscc_static_elision_pct"] = elision_pct
    return out


def pct_delta(base: int, cand: int) -> Optional[float]:
    if base == 0:
        return 0.0 if cand == 0 else None
    return round(((cand - base) / float(base)) * 100.0, 2)


def build_and_run_counters(
    *,
    talqor_bin: Path,
    spec: BenchmarkSpec,
    backend: str,
    thinlto_active: bool,
    extra_flags: Sequence[str],
    tag: str,
    batch: int,
    env: Mapping[str, str],
    timeout_sec: float,
) -> Tuple[Path, Dict[str, object], float]:
    exe_suffix = ".exe" if platform.system() == "Windows" else ""
    tq_dir = AWFY_DIR / "talqor"
    src = source_path("talqor", spec.slug)
    out_dir = BUILD_DIR / "counters" / f"{backend}_{tag}"
    out_dir.mkdir(parents=True, exist_ok=True)
    stem = out_dir / f"{spec.slug}_{backend}_{tag}"
    exe = out_dir / f"{spec.slug}_{backend}_{tag}{exe_suffix}"

    build_cmd = [
        str(talqor_bin),
        "build",
        str(src),
        "-O2",
        f"--backend={backend}",
        "--runtime-counters-json",
    ]
    if backend == "llvm":
        build_cmd.append("--llvm-opt=O2")
        if thinlto_active:
            build_cmd.append("--thinlto")
    build_cmd.extend(extra_flags)
    build_cmd.extend(["-o", str(stem)])

    try:
        _, _, build_sec = run_checked(
            build_cmd,
            cwd=tq_dir,
            env=env,
            timeout_sec=240.0,
            label=f"Build {spec.name} ({backend}/{tag})",
        )
    except RuntimeError as err:
        if backend == "llvm" and thinlto_active and "ThinLTO runtime" in str(err):
            fallback_cmd = [c for c in build_cmd if c != "--thinlto"]
            _, _, build_sec = run_checked(
                fallback_cmd,
                cwd=tq_dir,
                env=env,
                timeout_sec=240.0,
                label=f"Build {spec.name} ({backend}/{tag} non-LTO)",
            )
        else:
            raise

    stdout, stderr, _ = run_checked(
        [str(exe), "1", "0", str(batch), str(spec.inner_param)],
        cwd=tq_dir,
        env=env,
        timeout_sec=timeout_sec,
        label=f"Run {spec.name} ({backend}/{tag} batch={batch})",
    )
    raw = parse_counters_output(stdout, stderr, f"{spec.name} ({backend}/{tag})")
    return exe, summarize_counters(raw), round(build_sec, 4)


def render_markdown(report: Mapping[str, object]) -> str:
    meta = report["meta"]
    rows = report["results"]
    has_base = bool(meta["baseline_flags"])

    lines: List[str] = [
        "# AWFY Talqor `--runtime-counters-json` Report",
        "",
        f"- **Generated (UTC)**: `{meta['timestamp_utc']}`",
        f"- **Talqor**: `{meta['talqor_version']}` (`{meta['talqor_bin']}`)",
        f"- **Workload**: `samples=1, warmup=0, batch={meta['batch']}`",
        f"- **Candidate flags**: `{meta['candidate_flags'] or '(default)'}`",
    ]
    if has_base:
        lines.append(f"- **Baseline flags**: `{meta['baseline_flags']}`")
    lines.append("")

    if has_base:
        lines.extend(
            [
                "| Benchmark | Backend | Retain (`base -> cand`) | Release (`base -> cand`) | Total ARC Delta | Bounds (`base -> cand`) | Residual | GC Collects / Purple | SSCC Static Elision |",
                "|---|---|---:|---:|---:|---:|---:|---:|---:|",
            ]
        )
        for r in rows:
            b = r["baseline"]
            c = r["candidate"]
            d_arc = pct_delta(b["arc_total_calls"], c["arc_total_calls"])
            d_arc_s = f"{d_arc:+.1f}%" if d_arc is not None else "n/a"
            elision = (
                f"{c['sscc_static_elision_pct']:.1f}% ({c['sscc_barriers_eliminated_total']}/{c['sscc_static_sites_total']})"
                if c["sscc_static_elision_pct"] is not None
                else "0/0"
            )
            lines.append(
                f"| {r['benchmark']} | `{r['backend']}` | "
                f"{b['arc_retain_calls']:,} -> {c['arc_retain_calls']:,} | "
                f"{b['arc_release_calls']:,} -> {c['arc_release_calls']:,} | "
                f"**{d_arc_s}** | "
                f"{b['bounds_checks']:,} -> {c['bounds_checks']:,} | "
                f"{c['static_residual']} | "
                f"{c['gc_collects']} / {c['purple_enqueued']:,} | "
                f"{elision} |"
            )
    else:
        lines.extend(
            [
                "| Benchmark | Backend | Retains | Releases | Allocs / Deallocs (Residual) | Bounds | Grows | GC Collects / Purple | SSCC Witnesses | SSCC Static Elision |",
                "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|",
            ]
        )
        for r in rows:
            c = r["candidate"]
            elision = (
                f"{c['sscc_static_elision_pct']:.1f}% ({c['sscc_barriers_eliminated_total']}/{c['sscc_static_sites_total']})"
                if c["sscc_static_elision_pct"] is not None
                else "0/0"
            )
            lines.append(
                f"| {r['benchmark']} | `{r['backend']}` | "
                f"{c['arc_retain_calls']:,} | {c['arc_release_calls']:,} | "
                f"{c['allocation_count']:,} / {c['arc_deallocations']:,} ({c['static_residual']}) | "
                f"{c['bounds_checks']:,} | {c['list_capacity_grows']:,} | "
                f"{c['gc_collects']} / {c['purple_enqueued']:,} | "
                f"{c['sscc_witnesses_inserted']:,} | {elision} |"
            )
    lines.append("")
    return "\n".join(lines)


def main() -> int:
    args = parse_args()
    only = "" if args.benchmarks.strip().lower() == "all" else args.benchmarks
    specs = select_suite("micro", only)
    backends = ("llvm", "cranelift") if args.backend == "both" else (args.backend,)

    cand_flags = shlex.split(args.flags) if args.flags.strip() else []
    base_flags = (
        shlex.split(args.baseline_flags) if args.baseline_flags.strip() else []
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

    results: List[Dict[str, object]] = []
    failures: List[str] = []

    for spec in specs:
        for backend in backends:
            exe_cand, cand_sum, cand_build_sec = build_and_run_counters(
                talqor_bin=talqor_bin,
                spec=spec,
                backend=backend,
                thinlto_active=thinlto_active,
                extra_flags=cand_flags,
                tag="cand",
                batch=args.batch,
                env=msvc_llvm_env,
                timeout_sec=args.timeout,
            )

            residual = int(cand_sum["static_residual"])
            if residual < 0 or residual > args.max_static_residual:
                failures.append(
                    f"{spec.name} ({backend}): static_residual={residual} "
                    f"outside [0, {args.max_static_residual}]"
                )

            batch2_residual: Optional[int] = None
            if args.check_leak_invariance:
                stdout2, stderr2, _ = run_checked(
                    [
                        str(exe_cand),
                        "1",
                        "0",
                        str(args.batch * 2),
                        str(spec.inner_param),
                    ],
                    cwd=AWFY_DIR / "talqor",
                    env=msvc_llvm_env,
                    timeout_sec=args.timeout,
                    label=f"Run {spec.name} ({backend}/cand batch={args.batch * 2})",
                )
                sum2 = summarize_counters(
                    parse_counters_output(
                        stdout2, stderr2, f"{spec.name} ({backend}/cand 2x)"
                    )
                )
                batch2_residual = int(sum2["static_residual"])
                if batch2_residual != residual:
                    failures.append(
                        f"{spec.name} ({backend}): leak detected — residual grew "
                        f"from {residual} (batch={args.batch}) to "
                        f"{batch2_residual} (batch={args.batch * 2})"
                    )

            if args.assert_sscc_zero_purple and int(cand_sum["purple_enqueued"]) != 0:
                failures.append(
                    f"{spec.name} ({backend}): purple_enqueued="
                    f"{cand_sum['purple_enqueued']} (expected 0 under SSCC)"
                )

            row: Dict[str, object] = {
                "benchmark": spec.name,
                "slug": spec.slug,
                "backend": backend,
                "batch": args.batch,
                "candidate_build_sec": cand_build_sec,
                "candidate": cand_sum,
            }
            if batch2_residual is not None:
                row["batch2_static_residual"] = batch2_residual

            if base_flags:
                _, base_sum, base_build_sec = build_and_run_counters(
                    talqor_bin=talqor_bin,
                    spec=spec,
                    backend=backend,
                    thinlto_active=thinlto_active,
                    extra_flags=base_flags,
                    tag="base",
                    batch=args.batch,
                    env=msvc_llvm_env,
                    timeout_sec=args.timeout,
                )
                row["baseline_build_sec"] = base_build_sec
                row["baseline"] = base_sum
                row["delta_pct"] = {
                    "arc_retain_calls": pct_delta(
                        int(base_sum["arc_retain_calls"]),
                        int(cand_sum["arc_retain_calls"]),
                    ),
                    "arc_release_calls": pct_delta(
                        int(base_sum["arc_release_calls"]),
                        int(cand_sum["arc_release_calls"]),
                    ),
                    "arc_total_calls": pct_delta(
                        int(base_sum["arc_total_calls"]),
                        int(cand_sum["arc_total_calls"]),
                    ),
                    "bounds_checks": pct_delta(
                        int(base_sum["bounds_checks"]),
                        int(cand_sum["bounds_checks"]),
                    ),
                }
                if (
                    spec.slug == "towers"
                    and args.min_towers_arc_drop_pct is not None
                ):
                    base_tot = int(base_sum["arc_total_calls"])
                    cand_tot = int(cand_sum["arc_total_calls"])
                    drop_pct = (
                        ((base_tot - cand_tot) / float(base_tot)) * 100.0
                        if base_tot > 0
                        else 0.0
                    )
                    if drop_pct < args.min_towers_arc_drop_pct:
                        failures.append(
                            f"Towers ({backend}): ARC total call drop "
                            f"{drop_pct:.2f}% < required {args.min_towers_arc_drop_pct:.2f}% "
                            f"({base_tot:,} -> {cand_tot:,})"
                        )

            results.append(row)

    report = {
        "meta": {
            "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "talqor_bin": str(talqor_bin),
            "talqor_version": tq_ver,
            "thinlto_active": thinlto_active,
            "backends": list(backends),
            "batch": args.batch,
            "candidate_flags": args.flags.strip(),
            "baseline_flags": args.baseline_flags.strip(),
            "max_static_residual": args.max_static_residual,
            "check_leak_invariance": args.check_leak_invariance,
        },
        "failures": failures,
        "results": results,
    }

    md = render_markdown(report)
    print(md, end="")

    json_out = Path(args.json_out)
    json_out.parent.mkdir(parents=True, exist_ok=True)
    with json_out.open("w", encoding="utf-8", newline="\n") as fh:
        json.dump(report, fh, indent=2)
        fh.write("\n")

    if args.md_out:
        md_out = Path(args.md_out)
        md_out.parent.mkdir(parents=True, exist_ok=True)
        with md_out.open("w", encoding="utf-8", newline="\n") as fh:
            fh.write(md)

    if failures:
        print("\n[FAIL] Counter regression check failures:", file=sys.stderr)
        for msg in failures:
            print(f"  - {msg}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
