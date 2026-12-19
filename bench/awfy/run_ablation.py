#!/usr/bin/env python3
"""Three-layer ablation orchestrator for Talqor v1.8 (ADR 0014 §5.3).

Upgrades for Milestone 4.0f:
  1. Compiles all reference lanes (`clang_o2`, `clang_o2_lto`,
     `clang_strong_o2_lto` by default) and all selected Talqor configs ONCE
     up front with cold compile wall-time + Windows Job Object peak compiler RSS
     + binary size tracking.
  2. Executes cyclic-interleaved per-benchmark rounds across ALL lanes/configs
     (eliminating sequential config-by-config thermal/drift bias).
  3. Runs P-core (HT sibling idle verified) and E-core (non-HT) independently
     and reports strictly separate tables & geomeans (never mixed-core averages).
"""
from __future__ import annotations

import argparse
import json
import math
import platform
import shlex
import statistics
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

AWFY_DIR = Path(__file__).resolve().parent
if str(AWFY_DIR) not in sys.path:
    sys.path.insert(0, str(AWFY_DIR))

from run_awfy import (  # noqa: E402
    BUILD_DIR,
    CPP_STRONG_DIR,
    DEFAULT_CLANG_BIN,
    DEFAULT_LLVM_BIN_DIR,
    DEFAULT_TALQOR_BIN,
    DEFAULT_VCVARS,
    FALLBACK_FROZEN_TALQOR_BIN,
    RESULTS_DIR,
    BuildArtifact,
    _format_mb,
    build_lane_binary,
    format_us,
    has_thinlto_runtime,
    load_msvc_llvm_env,
    parse_benchmark_output,
    query_version,
    resolve_binary,
    resolve_profile_selections,
)
from suite import select_suite  # noqa: E402
from tokens import geomean  # noqa: E402
import win_proc  # noqa: E402


# Exact ADR 0014 §5.3 3-layer ablation table + 3A Layer-1 convenience configs.
ABLATION_CONFIGS: Dict[str, Tuple[str, str]] = {
    "C0": (
        "--no-layer1 --no-layer2 --cycle-collector=br-fixed",
        "Phase 2D same-compiler baseline",
    ),
    "C1a": (
        "--allocator=system --no-layer2 --cycle-collector=br-fixed",
        "Layer 1a: compact TalqorList + inline TAG_LIST release",
    ),
    "C1b": (
        "--no-layer2 --cycle-collector=br-fixed",
        "Layer 1b: + bounded thread-local slab allocator",
    ),
    "C2": (
        "--cycle-collector=br-fixed",
        "Layer 2: + MidMIR opt + unified Move/Borrowed + SROA",
    ),
    "C2-adapt": (
        "--cycle-collector=br-adaptive",
        "Layer 2 + adaptive Bacon-Rajan baseline",
    ),
    "C3-raw": (
        "--cycle-collector=sscc --no-sscc-elision",
        "Layer 3 raw: SSCC without static barrier elision",
    ),
    "C3-typescc": (
        "--cycle-collector=sscc --sscc-elision=type-scc",
        "Layer 3 ablation (Config G): SSCC with DiffScc type-SCC elision only",
    ),
    "C3": (
        "--cycle-collector=sscc",
        "Headline: Layer 1 + Layer 2 + SSCC full static witnesses",
    ),
    "C3-fvs": (
        "--cycle-collector=sscc --sscc-compress-fvs",
        "Optional (Config E): SSCC + Major-GC 3-color DFS-FVS compression",
    ),
    "C3-comp": (
        "--cycle-collector=sscc --sscc-compress-scc",
        "Optional: SSCC + SCC single-witness compression",
    ),
    "L1-off": (
        "--no-layer1 --cycle-collector=br-fixed",
        "3A baseline: Layer 1 off (system malloc + non-compact list + no inline list rel)",
    ),
    "L1-compact": (
        "--allocator=system --cycle-collector=br-fixed",
        "3A + compact TalqorList + inline TAG_LIST release (system malloc)",
    ),
    "L1-full": (
        "--allocator=slab --cycle-collector=br-fixed",
        "3A full Layer 1 (compact list + inline list rel + slab)",
    ),
    "L1-adapt": (
        "--allocator=slab --cycle-collector=br-adaptive",
        "3A full Layer 1 + br-adaptive",
    ),
}

PRESETS: Dict[str, Tuple[str, ...]] = {
    "layer1": ("L1-off", "L1-compact", "L1-full", "L1-adapt"),
    "phase3b": ("C0", "C1a", "C1b", "C2", "C2-adapt"),
    "phase3d": ("C0", "C1a", "C1b", "C2", "C2-adapt", "C3-raw", "C3"),
    "full": ("C0", "C1a", "C1b", "C2", "C2-adapt", "C3-raw", "C3-typescc", "C3", "C3-fvs", "C3-comp"),
}

ALLOWED_REF_LANES = ("clang_o2", "clang_o2_lto", "clang_strong_o2", "clang_strong_o2_lto")


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="AWFY Talqor 3-layer ablation orchestrator (dual-core interleaved)."
    )
    parser.add_argument(
        "--preset",
        choices=tuple(PRESETS.keys()),
        default="phase3d",
        help="Named ablation preset (overridden by --configs, default: phase3d).",
    )
    parser.add_argument(
        "--configs",
        default="",
        help=(
            "Optional comma-separated config keys from "
            f"{','.join(ABLATION_CONFIGS.keys())}."
        ),
    )
    parser.add_argument(
        "--benchmarks",
        default="",
        help="Optional comma-separated AWFY benchmark subset (default: all 9 microbenchmarks).",
    )
    parser.add_argument(
        "--lane",
        choices=("talqor_llvm_o2", "talqor_cranelift_o2"),
        default="talqor_llvm_o2",
        help="Talqor lane to sweep across configs (default: talqor_llvm_o2).",
    )
    parser.add_argument(
        "--ref-lanes",
        default="clang_o2,clang_o2_lto,clang_strong_o2_lto",
        help=(
            "Comma-separated reference lanes compiled once & interleaved per benchmark "
            "(default: clang_o2,clang_o2_lto,clang_strong_o2_lto; empty to skip)."
        ),
    )
    parser.add_argument(
        "--samples",
        type=int,
        default=9,
        help="Measured in-process samples per native benchmark per round (default: 9).",
    )
    parser.add_argument(
        "--warmup",
        type=int,
        default=1,
        help="Warmup batches before timed measurement (default: 1).",
    )
    parser.add_argument(
        "--rounds",
        type=int,
        default=1,
        help="Interleaved rounds per benchmark (alternating direction; default: 1).",
    )
    parser.add_argument(
        "--no-lto",
        action="store_true",
        help="Disable --thinlto on Talqor LLVM.",
    )
    parser.add_argument(
        "--warm-build",
        action="store_true",
        help="Skip cleaning prior build artifacts before compile (default: cold clean compile).",
    )
    parser.add_argument(
        "--talqor-bin",
        default="",
        help="Optional explicit path to talqor executable.",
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
        "--core-profile",
        choices=("both", "p_core", "e_core", "auto", "none"),
        default=None,
        help="Independent core pinning profile(s) to measure (default: both on Windows; mutually exclusive with explicit --cpu-affinity).",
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
        default="auto",
        help="Optional legacy single-CPU override (integer index, hex mask, or 'none').",
    )
    parser.add_argument(
        "--cooldown-sec",
        type=float,
        default=1.5,
        help="Cooldown pause between P-core and E-core passes (default: 1.5).",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=600.0,
        help="Per-process execution timeout in seconds (default: 600).",
    )
    parser.add_argument(
        "--json-out",
        default=str(RESULTS_DIR / "ablation_latest.json"),
        help="Unified ablation JSON report path.",
    )
    parser.add_argument(
        "--md-out",
        default=str(RESULTS_DIR / "ablation_latest.md"),
        help="Unified ablation Markdown report path.",
    )
    return parser.parse_args()


def _summarize_compile(
    arts_by_subject: Mapping[str, List[BuildArtifact]]
) -> Dict[str, Dict[str, object]]:
    out: Dict[str, Dict[str, object]] = {}
    for subj, arts in arts_by_subject.items():
        if not arts:
            continue
        secs = [a.build_sec for a in arts]
        bins = [a.binary_bytes for a in arts]
        directs = [a.build_peak_rss_bytes for a in arts if a.build_peak_rss_bytes is not None]
        jobs = [a.build_peak_job_mem_bytes for a in arts if a.build_peak_job_mem_bytes is not None]
        out[subj] = {
            "count": len(arts),
            "total_build_sec": round(sum(secs), 4),
            "median_build_sec": round(float(statistics.median(secs)), 4),
            "max_direct_rss_bytes": max(directs) if directs else None,
            "max_job_mem_bytes": max(jobs) if jobs else None,
            "median_binary_bytes": int(statistics.median(bins)),
        }
    return out


def _render_profile_markdown(
    profile_name: str,
    profile_data: Mapping[str, object],
    ref_lanes: Sequence[str],
    configs: Sequence[str],
) -> List[str]:
    aff = profile_data["cpu_affinity"]
    rows = profile_data["benchmarks"]
    summary = profile_data["summary"]

    title_map = {
        "p_core": "P-Core (HT Sibling Idle Verification)",
        "e_core": "E-Core (Non-HT)",
    }
    sib_note = (
        f", sibling `{aff['sibling_cpus']}` util pre/post=`{aff['sibling_util_pct']}%`/`{aff.get('sibling_util_pct_post')}%` idle_ok=`{aff.get('sibling_idle_ok_combined')}`"
        if aff.get("sibling_cpus")
        else ", non-HT"
    )
    ref_labels = {
        "clang_o2": "Clang `-O2`",
        "clang_o2_lto": "Clang `-flto`",
        "clang_strong_o2": "Strong `-O2`",
        "clang_strong_o2_lto": "Strong `-flto`",
    }

    header = ["| Benchmark"] + [f"{ref_labels.get(r, r)} (us)" for r in ref_lanes]
    align = ["|---"] + ["---:" for _ in ref_lanes]
    for cfg in configs:
        header.append(f"`{cfg}` (us)")
        align.append("---:")
    if len(configs) >= 2:
        header.append(f"`{configs[0]} -> {configs[-1]}`")
        align.append("---:")

    lines: List[str] = [
        f"### {title_map.get(profile_name, profile_name)} — CPU `{aff['cpu_index']}` (`{aff['mask_hex']}`{sib_note})",
        "",
        " | ".join(header) + " |",
        " | ".join(align) + " |",
    ]
    for row in rows:
        cells = [f"| {row['benchmark']}"]
        for rl in ref_lanes:
            cells.append(format_us(row["refs"].get(rl)))
        for cfg in configs:
            cells.append(format_us(row["configs"].get(cfg)))
        if len(configs) >= 2:
            first_us = row["configs"].get(configs[0])
            last_us = row["configs"].get(configs[-1])
            cells.append(f"**{first_us / last_us:.2f}x**" if (first_us and last_us and last_us > 0) else "—")
        lines.append(" | ".join(cells) + " |")

    for ref_key, gm_field, label_txt in (
        ("clang_o2", "geomean_vs_clang", "Geomean vs Clang `-O2`"),
        ("clang_o2_lto", "geomean_vs_clang_lto", "Geomean vs Clang `-flto`"),
        ("clang_strong_o2_lto", "geomean_vs_clang_strong_lto", "Geomean vs Strong `-flto`"),
    ):
        if ref_key not in ref_lanes:
            continue
        gm_map = summary.get(gm_field, {})
        gcells = [f"| **{label_txt}**"]
        for rl in ref_lanes:
            gcells.append("1.00x" if rl == ref_key else "—")
        for cfg in configs:
            val = gm_map.get(cfg)
            gcells.append(f"**{val:.3f}x**" if val is not None else "—")
        if len(configs) >= 2:
            g0 = gm_map.get(configs[0])
            gn = gm_map.get(configs[-1])
            gcells.append(f"**{g0 / gn:.2f}x**" if (g0 and gn and gn > 0) else "—")
        lines.append(" | ".join(gcells) + " |")

    lines.append("")
    return lines


def render_markdown(payload: Mapping[str, object]) -> str:
    meta = payload["meta"]
    configs: Sequence[str] = meta["configs"]
    ref_lanes: Sequence[str] = meta["ref_lanes"]
    profiles: Mapping[str, Mapping[str, object]] = payload["profiles"]
    compile_summary: Mapping[str, Mapping[str, object]] = payload["compile_summary"]

    lines: List[str] = [
        "# Talqor v1.8 Three-Layer Ablation Report (AWFY, Dual-Core Interleaved)",
        "",
        f"- **Generated (UTC)**: `{meta['timestamp_utc']}`",
        f"- **Talqor**: `{meta['talqor_version']}` (`lane={meta['lane']}`, ThinLTO=`{meta['thinlto_active']}`, `cold_build={meta['cold_build']}`)",
        f"- **Protocol**: cyclic-interleaved per benchmark (`rounds={meta['rounds']}`, `samples={meta['samples']}`, `warmup={meta['warmup']}`), independent P-core vs E-core reporting.",
        "",
        "## 1. Configurations",
        "",
        "| Config | Flags | Role |",
        "|---|---|---|",
    ]
    for cfg in configs:
        flags, role = ABLATION_CONFIGS[cfg]
        lines.append(f"| `{cfg}` | `{flags}` | {role} |")

    lines.extend(["", "## 2. Independent Per-Core Median Latency (us) & Geomeans", ""])
    for pname, pdata in profiles.items():
        lines.extend(_render_profile_markdown(pname, pdata, ref_lanes, configs))

    lines.extend(
        [
            "## 3. Cold Compile Wall-Time & Peak Compiler RSS",
            "",
            "| Subject | Total Cold Build (s) | Median Build (s) | Max Direct RSS (MB) | Max Job Peak Mem (MB) | Median Binary (KB) |",
            "|---|---:|---:|---:|---:|---:|",
        ]
    )
    for subj, info in compile_summary.items():
        lines.append(
            f"| `{subj}` | {info['total_build_sec']:.2f} | {info['median_build_sec']:.2f} | "
            f"{_format_mb(info.get('max_direct_rss_bytes'))} | "
            f"{_format_mb(info.get('max_job_mem_bytes'))} | "
            f"{info['median_binary_bytes'] / 1024.0:.1f} |"
        )
    lines.append("")
    return "\n".join(lines)


def main() -> int:
    args = parse_args()
    configs = (
        [c.strip() for c in args.configs.split(",") if c.strip()]
        if args.configs.strip()
        else list(PRESETS[args.preset])
    )
    unknown = [c for c in configs if c not in ABLATION_CONFIGS]
    if unknown:
        raise ValueError(f"Unknown ablation config(s): {', '.join(unknown)}")

    ref_lanes = [r.strip() for r in args.ref_lanes.split(",") if r.strip()]
    bad_refs = [r for r in ref_lanes if r not in ALLOWED_REF_LANES]
    if bad_refs:
        raise ValueError(f"Unknown reference lane(s): {', '.join(bad_refs)}")

    # Validate --core-profile vs explicit --cpu-affinity BEFORE compiling
    aff_raw = args.cpu_affinity.strip().lower()
    if aff_raw not in ("", "auto"):
        if args.core_profile is not None:
            raise ValueError(
                "Pass either --core-profile or explicit --cpu-affinity, not both."
            )
        effective_core_profile = "auto"
    else:
        effective_core_profile = (
            ("both" if sys.platform == "win32" else "none")
            if args.core_profile is None
            else args.core_profile
        )

    specs = select_suite("micro", args.benchmarks)
    msvc_llvm_env = load_msvc_llvm_env(Path(args.vcvars), DEFAULT_LLVM_BIN_DIR)
    clang_bin = resolve_binary(args.clang_bin, DEFAULT_CLANG_BIN, "clang++") if ref_lanes else None
    talqor_bin = resolve_binary(
        args.talqor_bin,
        DEFAULT_TALQOR_BIN,
        "talqor",
        fallbacks=(FALLBACK_FROZEN_TALQOR_BIN,),
    )
    tq_ver = query_version([str(talqor_bin), "version"], env=msvc_llvm_env)
    has_lto, _ = has_thinlto_runtime(talqor_bin)
    thinlto_active = (args.lane == "talqor_llvm_o2") and (not args.no_lto) and has_lto
    cold_build = not args.warm_build

    ablation_build_dir = BUILD_DIR / "ablation"
    ablation_build_dir.mkdir(parents=True, exist_ok=True)
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)

    # 1. Cold-compile ALL reference lanes and ALL configs up front
    subjects: List[str] = list(ref_lanes) + list(configs)
    built_artifacts: Dict[Tuple[str, str], BuildArtifact] = {}
    arts_by_subject: Dict[str, List[BuildArtifact]] = {s: [] for s in subjects}

    print(
        f"[ablation] Building {len(specs)} benchmarks across {len(ref_lanes)} ref lane(s) "
        f"+ {len(configs)} config(s) (cold_build={cold_build})..."
    )
    for rl in ref_lanes:
        for spec in specs:
            art, _ = build_lane_binary(
                lane=rl,
                spec=spec,
                out_dir=ablation_build_dir / f"ref_{rl}",
                cold_build=cold_build,
                clang_bin=clang_bin,
                msvc_llvm_env=msvc_llvm_env,
                timeout_sec=240.0,
            )
            built_artifacts[(spec.slug, rl)] = art
            arts_by_subject[rl].append(art)

    for cfg in configs:
        flags_str, _ = ABLATION_CONFIGS[cfg]
        cfg_flags = shlex.split(flags_str)
        safe_cfg = cfg.replace("-", "_").lower()
        for spec in specs:
            art, eff_lto = build_lane_binary(
                lane=args.lane,
                spec=spec,
                out_dir=ablation_build_dir / f"cfg_{safe_cfg}",
                cold_build=cold_build,
                talqor_bin=talqor_bin,
                msvc_llvm_env=msvc_llvm_env,
                thinlto_active=thinlto_active,
                talqor_extra_flags=cfg_flags,
                timeout_sec=240.0,
                tag_suffix=f"_{safe_cfg}",
            )
            if args.lane == "talqor_llvm_o2" and eff_lto != thinlto_active:
                thinlto_active = eff_lto
            built_artifacts[(spec.slug, cfg)] = art
            arts_by_subject[cfg].append(art)

    compile_summary = _summarize_compile(arts_by_subject)

    # 2. Resolve independent core profile(s) after compilation finishes
    selections = resolve_profile_selections(
        effective_core_profile,
        args.cpu_affinity,
        args.p_core,
        args.e_core,
        args.max_sibling_util,
    )

    cpp_dir = AWFY_DIR / "cpp"
    tq_dir = AWFY_DIR / "talqor"
    profiles_out: Dict[str, Dict[str, object]] = {}

    for s_idx, sel in enumerate(selections):
        if s_idx > 0 and args.cooldown_sec > 0:
            time.sleep(args.cooldown_sec)
        pkey = sel.profile if sel.profile not in profiles_out else f"{sel.profile}_{sel.cpu_index}"
        print(
            f"\n[ablation] Profile={pkey} CPU={sel.cpu_index} mask={sel.mask_hex} "
            f"siblings={list(sel.sibling_cpus)} sib_util={sel.sibling_util_pct}% "
            f"idle_ok={sel.sibling_idle_ok}"
        )

        merged_rows: List[Dict[str, object]] = []
        ratios_by_ref: Dict[str, Dict[str, List[float]]] = {
            rl: {cfg: [] for cfg in configs} for rl in ref_lanes
        }

        for idx, spec in enumerate(specs, start=1):
            all_samples: Dict[str, List[float]] = {s: [] for s in subjects}
            aff_ok_map: Dict[str, bool] = {s: True for s in subjects}

            # Cyclic rotation per benchmark + alternating forward/reverse per round
            shift = (idx - 1) % max(1, len(subjects))
            base_order = subjects[shift:] + subjects[:shift]
            for rnd in range(max(1, args.rounds)):
                order = base_order if (rnd % 2 == 0) else list(reversed(base_order))
                for subj in order:
                    art = built_artifacts[(spec.slug, subj)]
                    if subj in ("clang_o2", "clang_o2_lto"):
                        cwd = cpp_dir
                    elif subj in ("clang_strong_o2", "clang_strong_o2_lto"):
                        cwd = CPP_STRONG_DIR
                    else:
                        cwd = tq_dir
                    res = win_proc.run_process(
                        [str(art.exe), str(args.samples), str(args.warmup), str(spec.default_batch), str(spec.inner_param)],
                        cwd=cwd,
                        env=msvc_llvm_env,
                        timeout_sec=args.timeout,
                        label=f"Ablation {pkey} {spec.name} ({subj})",
                        cpu_affinity_mask=sel.mask,
                    )
                    samples_us = parse_benchmark_output(res.stdout, args.samples, f"{spec.name} ({subj})")
                    all_samples[subj].extend(samples_us)
                    aff_ok_map[subj] = aff_ok_map[subj] and res.affinity_verified

            ref_medians: Dict[str, float] = {}
            cfg_medians: Dict[str, float] = {}
            for rl in ref_lanes:
                ref_medians[rl] = round(float(statistics.median(all_samples[rl])), 4)
            for cfg in configs:
                med = round(float(statistics.median(all_samples[cfg])), 4)
                cfg_medians[cfg] = med
                for rl in ref_lanes:
                    rmed = ref_medians[rl]
                    if rmed > 0:
                        ratios_by_ref[rl][cfg].append(med / rmed)

            merged_rows.append(
                {
                    "benchmark": spec.name,
                    "slug": spec.slug,
                    "clang_o2_us": ref_medians.get("clang_o2"),
                    "refs": ref_medians,
                    "configs": cfg_medians,
                    "affinity_verified": all(aff_ok_map.values()),
                }
            )
            print(f"  [{idx}/{len(specs)}] {spec.name:12s} done  aff_ok={all(aff_ok_map.values())}")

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

        def _gm_map(ref_key: str) -> Dict[str, Optional[float]]:
            out_m: Dict[str, Optional[float]] = {}
            if ref_key not in ratios_by_ref:
                return out_m
            for cfg in configs:
                vals = ratios_by_ref[ref_key][cfg]
                gm = geomean(vals) if vals else float("nan")
                out_m[cfg] = round(gm, 4) if not math.isnan(gm) else None
            return out_m

        profiles_out[pkey] = {
            "cpu_affinity": aff_dict,
            "summary": {
                "geomean_vs_clang": _gm_map("clang_o2"),
                "geomean_vs_clang_lto": _gm_map("clang_o2_lto"),
                "geomean_vs_clang_strong_lto": _gm_map("clang_strong_o2_lto"),
            },
            "benchmarks": merged_rows,
        }

    primary_key = next(iter(profiles_out.keys()))
    primary_data = profiles_out[primary_key]

    payload: Dict[str, object] = {
        "meta": {
            "schema_version": 2,
            "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "talqor_bin": str(talqor_bin),
            "talqor_version": tq_ver,
            "lane": args.lane,
            "thinlto_active": thinlto_active,
            "cold_build": cold_build,
            "ref_lanes": ref_lanes,
            "configs": configs,
            "samples": args.samples,
            "warmup": args.warmup,
            "rounds": args.rounds,
            "primary_profile": primary_key,
            "cpu_profiles": {k: v["cpu_affinity"] for k, v in profiles_out.items()},
            "has_clang": "clang_o2" in ref_lanes,
        },
        "compile_summary": compile_summary,
        "profiles": profiles_out,
        "summary": primary_data["summary"],
        "benchmarks": primary_data["benchmarks"],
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

    print(f"\n[ablation] Wrote JSON:     {json_out}")
    print(f"[ablation] Wrote Markdown: {md_out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
