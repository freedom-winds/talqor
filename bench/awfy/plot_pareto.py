#!/usr/bin/env python3
"""Generate the 3-panel AWFY Performance x LLM Token Pareto Frontier chart.

Layout matches `docs/v18/baseline_awfy_v17.png`:
  - Panel A (left): Token Efficiency vs Performance Pareto Frontier with
    shaded `AI Superiority Target Zone` (fewer tokens than C++ & >10x CPython),
    per-benchmark scatter diamonds, suite geomean markers, empirical Pareto
    frontier, and callout boxes.
  - Panel B (top-right): Per-Benchmark Performance (log speedup over CPython 3.10).
  - Panel C (bottom-right): Per-Benchmark Core Code Token Count (o200k_base).
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.ticker as mticker
from matplotlib.gridspec import GridSpec
from matplotlib.patches import Rectangle


def compute_pareto_frontier(points: Sequence[Tuple[float, float]]) -> List[Tuple[float, float]]:
    """Return non-dominated points where smaller X (tokens) and larger Y (speedup) dominate."""
    sorted_pts = sorted(points, key=lambda p: (p[0], -p[1]))
    frontier: List[Tuple[float, float]] = []
    best_y = -math.inf
    for x, y in sorted_pts:
        if y > best_y:
            frontier.append((x, y))
            best_y = y
    return frontier


def render_pareto_chart(results_data: Dict[str, object], out_path: Path, title_tag: str = "") -> None:
    benchmarks: List[Dict[str, object]] = results_data["benchmarks"]
    tokens_report: Dict[str, object] = results_data["tokens"]
    summary: Dict[str, object] = results_data["summary"]

    tok_by_slug = {row["slug"]: row for row in tokens_report["benchmarks"]}
    tok_geomean = tokens_report["summary"]["geomean_ratios_o200k"]

    names = [b["benchmark"] for b in benchmarks]
    slugs = [b["slug"] for b in benchmarks]
    n_bench = len(benchmarks)
    tier_label = results_data.get("meta", {}).get("suite_label", f"{n_bench} Microbenchmarks")
    talqor_ver = title_tag or results_data.get("meta", {}).get("talqor_short_version", "Talqor")

    plt.rcParams.update(
        {
            "font.family": "sans-serif",
            "font.sans-serif": ["DejaVu Sans", "Arial", "Segoe UI"],
            "axes.edgecolor": "#cbd5e1",
            "axes.linewidth": 0.9,
        }
    )

    fig = plt.figure(figsize=(16, 9), dpi=180, facecolor="white")
    gs = GridSpec(
        2,
        2,
        figure=fig,
        width_ratios=[1.16, 1.0],
        height_ratios=[1.0, 1.0],
        wspace=0.19,
        hspace=0.33,
        left=0.055,
        right=0.98,
        top=0.885,
        bottom=0.09,
    )

    fig.suptitle(
        f"Are We Fast Yet? ({tier_label}): {talqor_ver} vs C++ (GCC / Clang -O2) vs CPython — Performance & LLM Token Usage",
        fontsize=13.5,
        fontweight="bold",
        y=0.962,
        color="#0f172a",
    )

    # ------------------------------------------------------------------
    # Extract per-benchmark speedups over CPython and relative tokens
    # ------------------------------------------------------------------
    py_rel_toks: List[float] = []
    tq_rel_toks: List[float] = []
    gcc_speedups: List[float] = []
    clang_speedups: List[float] = []
    tq_llvm_speedups: List[float] = []

    for b in benchmarks:
        slug = b["slug"]
        t_row = tok_by_slug[slug]
        py_rel_toks.append(float(t_row["ratios_o200k"]["python_vs_cpp"]))
        tq_rel_toks.append(float(t_row["ratios_o200k"]["talqor_vs_cpp"]))

        lanes = b["lanes"]
        py_us = float(lanes.get("cpython", {}).get("median_us", 0.0))
        gcc_us = float(lanes.get("gcc_o2", {}).get("median_us", 0.0))
        clang_us = float(lanes.get("clang_o2", {}).get("median_us", 0.0))
        tq_llvm_us = float(lanes.get("talqor_llvm_o2", {}).get("median_us", 0.0))

        gcc_speedups.append(py_us / gcc_us if py_us > 0 and gcc_us > 0 else float("nan"))
        clang_speedups.append(py_us / clang_us if py_us > 0 and clang_us > 0 else float("nan"))
        tq_llvm_speedups.append(py_us / tq_llvm_us if py_us > 0 and tq_llvm_us > 0 else float("nan"))

    gm_speedups: Dict[str, float] = summary.get("geomean_speedup_vs_cpython", {})
    py_gm_tok = float(tok_geomean["python_vs_cpp"])
    tq_gm_tok = float(tok_geomean["talqor_vs_cpp"])
    cpp_gm_tok = 1.0

    gcc_gm_spd = float(gm_speedups.get("gcc_o2", float("nan")))
    clang_gm_spd = float(gm_speedups.get("clang_o2", float("nan")))
    tq_llvm_gm_spd = float(gm_speedups.get("talqor_llvm_o2", float("nan")))
    tq_cl_gm_spd = float(gm_speedups.get("talqor_cranelift_o2", float("nan")))

    # ------------------------------------------------------------------
    # Panel A: Pareto Frontier
    # ------------------------------------------------------------------
    ax_a = fig.add_subplot(gs[:, 0])
    ax_a.set_facecolor("#fbfdff")

    all_x = py_rel_toks + tq_rel_toks + [1.0, py_gm_tok, tq_gm_tok]
    x_min = min(0.45, min(all_x) - 0.08)
    x_max = max(1.55, max(all_x) + 0.16)

    valid_spds = [
        v for v in (gcc_speedups + clang_speedups + tq_llvm_speedups + [1.0])
        if not math.isnan(v) and v > 0
    ]
    y_min = 0.68
    y_max = max(480.0, max(valid_spds) * 1.9)

    ax_a.set_yscale("log")
    ax_a.set_xlim(x_min, x_max)
    ax_a.set_ylim(y_min, y_max)

    # Shaded AI Superiority Target Zone: x <= 1.0, y >= 10.0
    zone = Rectangle(
        (x_min, 10.0),
        1.0 - x_min,
        y_max - 10.0,
        facecolor="#22c55e",
        alpha=0.11,
        edgecolor="none",
        zorder=1,
    )
    ax_a.add_patch(zone)
    # Soft tint for x <= 1.0, y < 10.0
    zone_low = Rectangle(
        (x_min, y_min),
        1.0 - x_min,
        10.0 - y_min,
        facecolor="#22c55e",
        alpha=0.04,
        edgecolor="none",
        zorder=1,
    )
    ax_a.add_patch(zone_low)

    ax_a.text(
        x_min + 0.02,
        y_max * 0.68,
        "AI Superiority Target Zone\n(Fewer tokens than C++ & >10x CPython)",
        fontsize=9.2,
        fontweight="bold",
        color="#15803d",
        va="top",
        ha="left",
        bbox=dict(
            boxstyle="round,pad=0.4",
            facecolor="#f0fdf4",
            edgecolor="#86efac",
            linewidth=1.0,
        ),
        zorder=5,
    )

    ax_a.axvline(1.0, color="#64748b", linestyle="--", linewidth=1.15, alpha=0.8, zorder=2)
    ax_a.axhline(1.0, color="#64748b", linestyle=":", linewidth=1.0, alpha=0.7, zorder=2)
    ax_a.text(
        0.992,
        y_max * 0.72,
        "C++ token baseline (1.0x)",
        rotation=90,
        va="top",
        ha="right",
        fontsize=8.3,
        color="#475569",
    )

    # Per-benchmark background points
    ax_a.scatter(
        py_rel_toks,
        [1.0] * len(py_rel_toks),
        s=22,
        color="#22c55e",
        alpha=0.45,
        zorder=3,
    )
    cpp_pts = [s for s in clang_speedups if not math.isnan(s)]
    ax_a.scatter(
        [1.0] * len(cpp_pts),
        cpp_pts,
        s=22,
        marker="s",
        color="#3b82f6",
        alpha=0.35,
        zorder=3,
    )

    # Per-benchmark Talqor LLVM diamonds + smart label offsets
    label_offsets = {
        "Mandelbrot": (-36, 4, "right"),
        "NBody": (0, 9, "center"),
        "Sieve": (-8, 0, "right"),
        "Permute": (7, 3, "left"),
        "Queens": (7, 0, "left"),
        "Towers": (-8, 9, "right"),
        "Bounce": (7, 5, "left"),
        "List": (7, 0, "left"),
        "Storage": (-8, 0, "right"),
    }
    for name, rx, spd in zip(names, tq_rel_toks, tq_llvm_speedups):
        if math.isnan(spd):
            continue
        ax_a.scatter(
            [rx],
            [spd],
            s=36,
            marker="D",
            facecolor="#f97316",
            edgecolor="#9a3412",
            linewidth=0.8,
            alpha=0.85,
            zorder=4,
        )
        dx, dy, ha = label_offsets.get(name, (6, 4, "left"))
        if 0.85 <= spd <= 1.25 and abs(dy) < 9:
            dy = 10
        bold = name in ("Mandelbrot", "NBody", "Towers")
        arrow_cfg = (
            dict(arrowstyle="-", color="#9a3412", lw=0.75, alpha=0.65)
            if abs(dx) >= 20
            else None
        )
        ax_a.annotate(
            name,
            xy=(rx, spd),
            xytext=(dx, dy),
            textcoords="offset points",
            fontsize=8.0,
            fontweight="bold" if bold else "normal",
            color="#7c2d12",
            ha=ha,
            va="center",
            arrowprops=arrow_cfg,
            zorder=5,
        )

    # Empirical Pareto Frontier across geomean points
    gm_candidates: List[Tuple[float, float]] = [(py_gm_tok, 1.0)]
    if not math.isnan(gcc_gm_spd):
        gm_candidates.append((cpp_gm_tok, gcc_gm_spd))
    if not math.isnan(clang_gm_spd):
        gm_candidates.append((cpp_gm_tok, clang_gm_spd))
    if not math.isnan(tq_llvm_gm_spd):
        gm_candidates.append((tq_gm_tok, tq_llvm_gm_spd))
    if not math.isnan(tq_cl_gm_spd):
        gm_candidates.append((tq_gm_tok, tq_cl_gm_spd))

    frontier = compute_pareto_frontier(gm_candidates)
    if len(frontier) >= 2:
        fx = [p[0] for p in frontier]
        fy = [p[1] for p in frontier]
        ax_a.plot(
            fx,
            fy,
            linestyle="--",
            linewidth=1.6,
            color="#475569",
            label="Empirical Pareto Frontier (Geomean)",
            zorder=4,
        )

    # Suite Geomean markers
    ax_a.scatter(
        [py_gm_tok],
        [1.0],
        s=95,
        marker="o",
        facecolor="#16a34a",
        edgecolor="#052e16",
        linewidth=1.3,
        label="CPython 3.10.6 (Geomean)",
        zorder=6,
    )
    if not math.isnan(gcc_gm_spd):
        ax_a.scatter(
            [cpp_gm_tok],
            [gcc_gm_spd],
            s=95,
            marker="s",
            facecolor="#1d4ed8",
            edgecolor="#0f172a",
            linewidth=1.3,
            label="C++ GCC 16.2 -O2 (Geomean)",
            zorder=6,
        )
    if not math.isnan(clang_gm_spd):
        ax_a.scatter(
            [cpp_gm_tok],
            [clang_gm_spd],
            s=95,
            marker="^",
            facecolor="#0ea5e9",
            edgecolor="#0f172a",
            linewidth=1.3,
            label="C++ Clang 18.1 -O2 (Geomean)",
            zorder=7,
        )
    if not math.isnan(tq_llvm_gm_spd):
        lto_tag = " + ThinLTO" if results_data.get("meta", {}).get("thinlto_active", True) else ""
        ax_a.scatter(
            [tq_gm_tok],
            [tq_llvm_gm_spd],
            s=165,
            marker="*",
            facecolor="#ea580c",
            edgecolor="#431407",
            linewidth=1.3,
            label=f"{talqor_ver} LLVM -O2{lto_tag} (Geomean)",
            zorder=8,
        )
    if not math.isnan(tq_cl_gm_spd):
        ax_a.scatter(
            [tq_gm_tok],
            [tq_cl_gm_spd],
            s=110,
            marker="P",
            facecolor="#f59e0b",
            edgecolor="#451a03",
            linewidth=1.2,
            label=f"{talqor_ver} Cranelift -O2 (Geomean)",
            zorder=7,
        )

    # Callout boxes
    ax_a.annotate(
        f"CPython 3.10\n({py_gm_tok:.2f}x tok, 1.0x)",
        xy=(py_gm_tok, 1.0),
        xytext=(-52, 26),
        textcoords="offset points",
        fontsize=8.4,
        fontweight="bold",
        color="#166534",
        bbox=dict(boxstyle="round,pad=0.32", facecolor="white", edgecolor="#16a34a", lw=1.1),
        arrowprops=dict(arrowstyle="-", color="#16a34a", lw=1.1),
        zorder=9,
    )
    if not math.isnan(gcc_gm_spd) and not math.isnan(clang_gm_spd):
        top_cpp = max(gcc_gm_spd, clang_gm_spd)
        ax_a.annotate(
            f"C++ GCC -O2: 1.00x tok, {gcc_gm_spd:.1f}x\nC++ Clang -O2: 1.00x tok, {clang_gm_spd:.1f}x",
            xy=(1.0, top_cpp),
            xytext=(18, -8),
            textcoords="offset points",
            fontsize=8.3,
            fontweight="bold",
            color="#1e3a8a",
            bbox=dict(boxstyle="round,pad=0.35", facecolor="white", edgecolor="#2563eb", lw=1.1),
            arrowprops=dict(arrowstyle="-", color="#2563eb", lw=1.1),
            zorder=9,
        )
    def pick_callout_dx(rel_tok: float, right_dx: int, left_dx: int) -> int:
        if rel_tok < 0.78:
            return 20
        if rel_tok < 0.95:
            return left_dx
        return right_dx

    if not math.isnan(tq_llvm_gm_spd):
        dx_box = pick_callout_dx(tq_gm_tok, 26, -115)
        ax_a.annotate(
            f"Talqor LLVM -O2\n({tq_gm_tok:.2f}x tok, {tq_llvm_gm_spd:.1f}x)",
            xy=(tq_gm_tok, tq_llvm_gm_spd),
            xytext=(dx_box, 26),
            textcoords="offset points",
            fontsize=8.5,
            fontweight="bold",
            color="#9a3412",
            bbox=dict(boxstyle="round,pad=0.35", facecolor="white", edgecolor="#ea580c", lw=1.2),
            arrowprops=dict(arrowstyle="-", color="#ea580c", lw=1.2),
            zorder=9,
        )
    if not math.isnan(tq_cl_gm_spd):
        cl_dx = pick_callout_dx(tq_gm_tok, 24, -120)
        ax_a.annotate(
            f"Talqor Cranelift -O2\n({tq_gm_tok:.2f}x tok, {tq_cl_gm_spd:.1f}x)",
            xy=(tq_gm_tok, tq_cl_gm_spd),
            xytext=(cl_dx, -62),
            textcoords="offset points",
            fontsize=8.0,
            color="#b45309",
            bbox=dict(boxstyle="round,pad=0.32", facecolor="white", edgecolor="#f59e0b", lw=1.0),
            arrowprops=dict(arrowstyle="-", color="#f59e0b", lw=1.0),
            zorder=9,
        )

    ax_a.set_title(
        f"A. Token Efficiency vs Performance Pareto Frontier (AWFY {tier_label})",
        fontsize=11.0,
        fontweight="bold",
        pad=10,
        color="#0f172a",
    )
    ax_a.set_xlabel(
        "Relative LLM Token Count vs C++ (o200k_base)  [← Fewer Tokens / Better]",
        fontsize=9.8,
        fontweight="bold",
        color="#0f172a",
    )
    ax_a.set_ylabel(
        "Performance: Speedup over CPython 3.10 (log scale)  [↑ Faster / Better]",
        fontsize=9.8,
        fontweight="bold",
        color="#0f172a",
    )
    ax_a.grid(True, which="major", linestyle="-", alpha=0.22, color="#94a3b8")
    ax_a.grid(True, which="minor", linestyle=":", alpha=0.14, color="#cbd5e1")
    ax_a.legend(loc="upper right", fontsize=8.0, framealpha=0.94, edgecolor="#cbd5e1")

    # ------------------------------------------------------------------
    # Panel B: Per-Benchmark Speedup over CPython (log bars)
    # ------------------------------------------------------------------
    ax_b = fig.add_subplot(gs[0, 1])
    ax_b.set_facecolor("#fbfdff")
    xs = list(range(n_bench))
    w = 0.26

    ax_b.axhline(
        1.0,
        color="#16a34a",
        linestyle="--",
        linewidth=1.15,
        label="CPython 3.10 (1.0x)",
        zorder=2,
    )
    ax_b.bar(
        [x - w for x in xs],
        [0.0 if math.isnan(v) else v for v in gcc_speedups],
        width=w,
        color="#1d4ed8",
        label="GCC 16.2 -O2",
        zorder=3,
    )
    ax_b.bar(
        xs,
        [0.0 if math.isnan(v) else v for v in clang_speedups],
        width=w,
        color="#0ea5e9",
        label="Clang 18.1 -O2",
        zorder=3,
    )
    tq_bars_b = ax_b.bar(
        [x + w for x in xs],
        [0.0 if math.isnan(v) else v for v in tq_llvm_speedups],
        width=w,
        color="#ea580c",
        label=f"{talqor_ver} LLVM -O2",
        zorder=3,
    )

    ax_b.set_yscale("log")
    max_b = max(valid_spds) if valid_spds else 300.0
    ax_b.set_ylim(0.75, max_b * 2.8)
    for bar, val in zip(tq_bars_b, tq_llvm_speedups):
        if math.isnan(val) or val <= 0:
            continue
        y_pos = max(val, 1.05) * 1.12
        ax_b.text(
            bar.get_x() + bar.get_width() * 0.62,
            y_pos,
            f"{val:.1f}x",
            ha="left",
            va="bottom",
            rotation=60,
            rotation_mode="anchor",
            fontsize=7.3,
            fontweight="bold",
            color="#9a3412",
        )

    ax_b.set_xticks(xs)
    ax_b.set_xticklabels(names, rotation=22, ha="right", fontsize=8.4)
    ax_b.set_ylabel("Speedup vs CPython (log)", fontsize=9.3, fontweight="bold")
    ax_b.set_title(
        "B. Per-Benchmark Performance (Speedup over CPython 3.10)",
        fontsize=10.8,
        fontweight="bold",
        pad=8,
        color="#0f172a",
    )
    ax_b.grid(axis="y", which="major", linestyle="-", alpha=0.22, color="#94a3b8")
    ax_b.legend(loc="upper right", ncol=2, fontsize=7.8, framealpha=0.94, edgecolor="#cbd5e1")

    # ------------------------------------------------------------------
    # Panel C: Per-Benchmark Core Code Token Count (o200k_base)
    # ------------------------------------------------------------------
    ax_c = fig.add_subplot(gs[1, 1])
    ax_c.set_facecolor("#fbfdff")

    py_toks = [int(tok_by_slug[s]["languages"]["python"]["o200k_base"]) for s in slugs]
    tq_toks = [int(tok_by_slug[s]["languages"]["talqor"]["o200k_base"]) for s in slugs]
    cpp_toks = [int(tok_by_slug[s]["languages"]["cpp"]["o200k_base"]) for s in slugs]

    ax_c.bar([x - w for x in xs], py_toks, width=w, color="#16a34a", label="Python", zorder=3)
    tq_bars_c = ax_c.bar(xs, tq_toks, width=w, color="#ea580c", label="Talqor", zorder=3)
    ax_c.bar([x + w for x in xs], cpp_toks, width=w, color="#1d4ed8", label="C++", zorder=3)

    max_tok = max(py_toks + tq_toks + cpp_toks) if tq_toks else 1000
    ax_c.set_ylim(0, max_tok * 1.24)
    ax_c.yaxis.set_major_locator(mticker.MaxNLocator(nbins=8, integer=True))

    for slug, bar, val in zip(slugs, tq_bars_c, tq_toks):
        label_txt = f"{val}\n(unrolled*)" if (slug == "nbody" and val > 2600) else f"{val}"
        ax_c.text(
            bar.get_x() + bar.get_width() / 2.0,
            val + max_tok * 0.02,
            label_txt,
            ha="center",
            va="bottom",
            fontsize=7.4,
            fontweight="bold",
            color="#9a3412",
        )

    ax_c.set_xticks(xs)
    ax_c.set_xticklabels(names, rotation=22, ha="right", fontsize=8.4)
    ax_c.set_ylabel("LLM Tokens (o200k_base)", fontsize=9.3, fontweight="bold")
    ax_c.set_title(
        "C. Per-Benchmark Core Code Token Count (Lower = Better)",
        fontsize=10.8,
        fontweight="bold",
        pad=8,
        color="#0f172a",
    )
    ax_c.grid(axis="y", linestyle="-", alpha=0.22, color="#94a3b8")
    ax_c.legend(loc="upper right", ncol=3, fontsize=8.0, framealpha=0.94, edgecolor="#cbd5e1")

    native_samples = results_data.get("meta", {}).get("native_samples", 9)
    python_samples = results_data.get("meta", {}).get("python_samples", 5)
    footnote = (
        f"Official AWFY C++17 & Python sources; faithful Talqor ports passing identical in-process checksums "
        f"(median of {native_samples} native / {python_samples} Python runs after warmup).\n"
        "Token counts use tiktoken o200k_base on core code (comments, license headers, som::Random & shared harness excluded; self. preserved)."
    )
    if any(s == "nbody" and int(tok_by_slug[s]["languages"]["talqor"]["o200k_base"]) > 2600 for s in slugs):
        footnote += " *Talqor v1.7 NBody enumerates 5-body pairs pre-Phase-1."

    fig.text(
        0.5,
        0.015,
        footnote,
        ha="center",
        va="bottom",
        fontsize=8.0,
        color="#475569",
    )

    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path, dpi=180)
    plt.close(fig)


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Render 3-panel AWFY Performance x LLM Token Pareto chart from results JSON."
    )
    parser.add_argument(
        "--input",
        default=str(Path(__file__).resolve().parent / "results" / "latest.json"),
        help="Path to AWFY benchmark results JSON.",
    )
    parser.add_argument(
        "--output",
        default=str(Path(__file__).resolve().parent / "results" / "pareto_latest.png"),
        help="Output PNG chart path.",
    )
    parser.add_argument(
        "--title-tag",
        default="",
        help="Optional short Talqor version label for titles (e.g. 'Talqor v1.7').",
    )
    return parser.parse_args()


def main() -> int:
    args = parse_args()
    in_path = Path(args.input)
    data = json.loads(in_path.read_text(encoding="utf-8"))
    out_path = Path(args.output)
    render_pareto_chart(data, out_path, title_tag=args.title_tag)
    print(f"Wrote Pareto chart: {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
