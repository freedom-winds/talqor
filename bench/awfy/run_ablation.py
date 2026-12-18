#!/usr/bin/env python3
"""Three-layer ablation orchestrator for Talqor v1.8 Phase 3 (ADR 0014 §5.3).

Drives `bench/awfy/run_awfy.py` across same-compiler Talqor configurations:
  - Phase 3 full matrix: C0, C1a, C1b, C2, C2-adapt, C3-raw, C3, C3-comp
  - Milestone 3A Layer-1 matrix (`--preset layer1`): L1-off, L1-compact, L1-full, L1-adapt

Runs reference baseline lane(s) (Clang -O2 by default) ONCE, sweeps each
selected Talqor configuration via `--talqor-extra-flags`, and produces unified
`bench/awfy/results/ablation_latest.{json,md}` reports with incremental deltas.
"""
from __future__ import annotations

import argparse
import json
import math
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

AWFY_DIR = Path(__file__).resolve().parent
if str(AWFY_DIR) not in sys.path:
    sys.path.insert(0, str(AWFY_DIR))

from run_awfy import RESULTS_DIR, format_us  # noqa: E402
from tokens import geomean  # noqa: E402


# Exact ADR 0014 §5.3 3-layer ablation table + 3A Layer-1 convenience configs.
ABLATION_CONFIGS: Dict[str, Tuple[str, str]] = {
    # Full Phase 3D 3-layer matrix (requires 3B --no-layer2 & 3C --no-sscc-elision):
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
    "C3": (
        "--cycle-collector=sscc",
        "Headline: Layer 1 + Layer 2 + SSCC full static witnesses",
    ),
    "C3-comp": (
        "--cycle-collector=sscc --sscc-compress-scc",
        "Optional: SSCC + SCC single-witness compression",
    ),
    # Milestone 3A Layer-1-only matrix (zero 3B/3C flag dependencies):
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
    "full": ("C0", "C1a", "C1b", "C2", "C2-adapt", "C3-raw", "C3", "C3-comp"),
}


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="AWFY Talqor 3-layer ablation orchestrator (ADR 0014 §5.3)."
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
        default="clang_o2",
        help="Reference baseline lane(s) run once up front (default: clang_o2; empty to skip).",
    )
    parser.add_argument(
        "--samples",
        type=int,
        default=9,
        help="Measured in-process samples per native benchmark (default: 9).",
    )
    parser.add_argument(
        "--warmup",
        type=int,
        default=1,
        help="Warmup batches before timed measurement (default: 1).",
    )
    parser.add_argument(
        "--no-lto",
        action="store_true",
        help="Pass --no-lto to run_awfy.py.",
    )
    parser.add_argument(
        "--talqor-bin",
        default="",
        help="Optional explicit path to talqor executable.",
    )
    parser.add_argument(
        "--cpu-affinity",
        default="auto",
        help="Pin all ablation runs to the same CPU affinity (default: probe once up front).",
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


def invoke_run_awfy(
    *,
    lanes: str,
    benchmarks: str,
    samples: int,
    warmup: int,
    no_lto: bool,
    talqor_bin: str,
    cpu_affinity: str,
    extra_flags: str,
    json_out: Path,
    md_out: Path,
) -> Dict[str, object]:
    cmd: List[str] = [
        sys.executable,
        str(AWFY_DIR / "run_awfy.py"),
        "--lanes",
        lanes,
        "--samples",
        str(samples),
        "--warmup",
        str(warmup),
        "--cpu-affinity",
        cpu_affinity,
        "--skip-plot",
        "--json-out",
        str(json_out),
        "--md-out",
        str(md_out),
    ]
    if benchmarks:
        cmd.extend(["--benchmarks", benchmarks])
    if no_lto:
        cmd.append("--no-lto")
    if talqor_bin:
        cmd.extend(["--talqor-bin", talqor_bin])
    if extra_flags:
        # Use `=` form so Python argparse never misparses leading `--` flags as separate options.
        cmd.append(f"--talqor-extra-flags={extra_flags}")

    proc = subprocess.run(cmd, cwd=str(AWFY_DIR))
    if proc.returncode != 0:
        raise RuntimeError(
            f"run_awfy.py failed (exit {proc.returncode}) for lanes={lanes} flags={extra_flags!r}"
        )
    return json.loads(json_out.read_text(encoding="utf-8"))


def render_markdown(payload: Mapping[str, object]) -> str:
    meta = payload["meta"]
    configs: Sequence[str] = meta["configs"]
    rows = payload["benchmarks"]
    summary = payload["summary"]

    header = ["| Benchmark", "Clang `-O2` (us)"]
    align = ["|---", "---:"]
    for cfg in configs:
        header.append(f"`{cfg}` (us)")
        align.append("---:")
    if len(configs) >= 2:
        header.append(f"`{configs[0]} -> {configs[-1]}`")
        align.append("---:")

    lines: List[str] = [
        "# Talqor v1.8 Three-Layer Ablation Report (AWFY)",
        "",
        f"- **Generated (UTC)**: `{meta['timestamp_utc']}`",
        f"- **Lane**: `{meta['lane']}` (`samples={meta['samples']}`, `warmup={meta['warmup']}`)",
        "",
        "## 1. Configurations",
        "",
        "| Config | Flags | Role |",
        "|---|---|---|",
    ]
    for cfg in configs:
        flags, role = ABLATION_CONFIGS[cfg]
        lines.append(f"| `{cfg}` | `{flags}` | {role} |")

    lines.extend(
        [
            "",
            "## 2. Per-Benchmark Median Latency (us) & Geomean vs Clang `-O2`",
            "",
            " | ".join(header) + " |",
            " | ".join(align) + " |",
        ]
    )

    for row in rows:
        clang_us = row.get("clang_o2_us")
        cells = [f"| {row['benchmark']}", format_us(clang_us)]
        for cfg in configs:
            cells.append(format_us(row["configs"].get(cfg)))
        if len(configs) >= 2:
            first_us = row["configs"].get(configs[0])
            last_us = row["configs"].get(configs[-1])
            if first_us and last_us and last_us > 0:
                cells.append(f"**{first_us / last_us:.2f}x**")
            else:
                cells.append("—")
        lines.append(" | ".join(cells) + " |")

    gm_cells = ["| **Geomean vs Clang `-O2`**", "1.00x" if meta["has_clang"] else "—"]
    gm_map = summary["geomean_vs_clang"]
    for cfg in configs:
        val = gm_map.get(cfg)
        gm_cells.append(f"**{val:.3f}x**" if val is not None else "—")
    if len(configs) >= 2:
        g0 = gm_map.get(configs[0])
        gn = gm_map.get(configs[-1])
        gm_cells.append(f"**{g0 / gn:.2f}x**" if (g0 and gn and gn > 0) else "—")
    lines.append(" | ".join(gm_cells) + " |")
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

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    ablation_dir = RESULTS_DIR / "ablation"
    ablation_dir.mkdir(parents=True, exist_ok=True)

    from run_awfy import resolve_cpu_affinity_mask

    pinned_affinity = args.cpu_affinity.strip() or "none"
    if pinned_affinity.lower() == "auto":
        mask, cpu_idx = resolve_cpu_affinity_mask("auto")
        if cpu_idx is not None:
            pinned_affinity = str(cpu_idx)
        elif mask is not None:
            pinned_affinity = hex(mask)
        else:
            pinned_affinity = "none"
    print(f"[ablation] Using consistent CPU affinity across all configs: {pinned_affinity}")

    ref_by_slug: Dict[str, Dict[str, float]] = {}
    has_clang = False
    if args.ref_lanes.strip():
        print(f"[ablation] Running reference lane(s): {args.ref_lanes}")
        ref_payload = invoke_run_awfy(
            lanes=args.ref_lanes.strip(),
            benchmarks=args.benchmarks,
            samples=args.samples,
            warmup=args.warmup,
            no_lto=args.no_lto,
            talqor_bin=args.talqor_bin,
            cpu_affinity=pinned_affinity,
            extra_flags="",
            json_out=ablation_dir / "ref.json",
            md_out=ablation_dir / "ref.md",
        )
        for row in ref_payload["benchmarks"]:
            slug = row["slug"]
            ref_by_slug[slug] = {
                lk: float(lv["median_us"]) for lk, lv in row["lanes"].items()
            }
            if "clang_o2" in ref_by_slug[slug]:
                has_clang = True

    cfg_payloads: Dict[str, Dict[str, object]] = {}
    for cfg in configs:
        flags, role = ABLATION_CONFIGS[cfg]
        print(f"\n[ablation] Running config `{cfg}` ({role}): {flags}")
        safe_name = cfg.replace("-", "_").lower()
        cfg_payloads[cfg] = invoke_run_awfy(
            lanes=args.lane,
            benchmarks=args.benchmarks,
            samples=args.samples,
            warmup=args.warmup,
            no_lto=args.no_lto,
            talqor_bin=args.talqor_bin,
            cpu_affinity=pinned_affinity,
            extra_flags=flags,
            json_out=ablation_dir / f"{safe_name}.json",
            md_out=ablation_dir / f"{safe_name}.md",
        )

    first_rows = cfg_payloads[configs[0]]["benchmarks"]
    merged_rows: List[Dict[str, object]] = []
    ratios_by_cfg: Dict[str, List[float]] = {cfg: [] for cfg in configs}

    for base_row in first_rows:
        slug = base_row["slug"]
        clang_us = ref_by_slug.get(slug, {}).get("clang_o2")
        cfg_medians: Dict[str, float] = {}
        for cfg in configs:
            match = next(
                r for r in cfg_payloads[cfg]["benchmarks"] if r["slug"] == slug
            )
            med = float(match["lanes"][args.lane]["median_us"])
            cfg_medians[cfg] = med
            if clang_us and clang_us > 0:
                ratios_by_cfg[cfg].append(med / clang_us)
        merged_rows.append(
            {
                "benchmark": base_row["benchmark"],
                "slug": slug,
                "clang_o2_us": clang_us,
                "configs": cfg_medians,
            }
        )

    gm_vs_clang: Dict[str, Optional[float]] = {}
    for cfg in configs:
        vals = ratios_by_cfg[cfg]
        gm = geomean(vals) if vals else float("nan")
        gm_vs_clang[cfg] = round(gm, 4) if not math.isnan(gm) else None

    payload: Dict[str, object] = {
        "meta": {
            "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "lane": args.lane,
            "configs": configs,
            "samples": args.samples,
            "warmup": args.warmup,
            "has_clang": has_clang,
        },
        "summary": {
            "geomean_vs_clang": gm_vs_clang,
        },
        "benchmarks": merged_rows,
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
