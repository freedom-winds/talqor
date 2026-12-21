#!/usr/bin/env python3
"""Phase 7D RQ7 Pre-Specified Statistical Analyzer (2D Mechanism Grid).

Implements the exact frozen statistical protocol from
`docs/research/2026-12-21-phase6-ecoop-audit/kit/Talqor-Audit.md` (p. 18) and `kit/README.md`:
  1. Per-platform, per-schedule paired comparisons within `block_id`:
       - Primary: `UC/UB` (`common_per_epoch`) and `AC/AB` (`adaptive`)
       - Auxiliary: `UF/UB`, `AF/AB`, `UC/UF`, `AC/AF`
     Never pools across platforms or schedules; never substitutes 0 for missing/timeout/unreachable.
  2. Synchronized 2-level hierarchical bootstrap (`B = 10,000`, fixed seed `20261221`):
       - Level 1: resample workload seeds (`1201..1206`) with replacement SYNCHRONOUSLY
         across all 49 grid cells (preserving cross-cell shared-PRNG correlation).
       - Level 2: resample complete paired blocks within each drawn seed instance.
  3. `[0.95, 1.05]` practical equivalence band classification on geometric mean ratio `R = 2^L`:
       - `SSCC_WIN` (`CI_hi < 0.95`), `BR_WIN` (`CI_lo > 1.05`),
         `EQUIVALENT` (`0.95 <= CI_lo` and `CI_hi <= 1.05`), `INCONCLUSIVE` (otherwise).
  4. Leave-One-Seed-Out (LOSO) sensitivity across all 6 seeds (`1201..1206`), reporting
     point/CI stability and flagging any classification or interaction flip.
  5. Pre-specified endpoint interaction test:
       `Delta(y) = L(128, y) - L(2, y)`
       - Refuses execution (`INVALID_CORNER_MISSING`) if any of the 4 corners
         `(2,0), (128,0), (2,100), (128,100)` is unreachable or missing.
       - Tests `Delta(0) < 0` (95% CI strictly < 0) and `Delta(1) - Delta(0) > 0`
         (95% CI strictly > 0) using synchronized hierarchical bootstrap draws.
       - Detects row-wise adjacent sign reversals (0, 1, or multiple reversals allowed).
  6. Audit README item 4 frozen extrapolation rules (`2D (x,y)` vs `1D x-only` vs
     `Always-SSCC` vs `Always-BR`, nearest neighbor in `(log2 x, y)` with tie-break to
     smaller value, BR fallback for zero-denominator / out-of-grid / missing, app-weighted
     oracle regret before and after profiling cost).
  7. Pure-stdlib JSON, Markdown, and standalone SVG heatmap generation + `--self-test`.
"""
from __future__ import annotations

import argparse
import json
import math
import random
import statistics
import sys
from collections import defaultdict
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

SCHEMA_VERSION = "phase7d_rq7_analysis_v1"
DEFAULT_BOOTSTRAP_RESAMPLES = 10_000
DEFAULT_BOOTSTRAP_SEED = 20261221
EQUIV_LO = 0.95
EQUIV_HI = 1.05

X_AXIS: Tuple[int, ...] = (2, 4, 8, 16, 32, 64, 128)
Y_AXIS: Tuple[int, ...] = (0, 10, 25, 50, 75, 90, 100)
ALL_CELLS: Tuple[str, ...] = tuple(f"X{x:03d}Y{y:03d}" for x in X_AXIS for y in Y_AXIS)

PAIR_SPECS: Dict[str, Tuple[str, str, str, str]] = {
    # pair_id: (schedule, num_variant, den_variant, label)
    "UC_vs_UB": ("common_per_epoch", "UC", "UB", "Checked SSCC vs BR (Common per-epoch U)"),
    "AC_vs_AB": ("adaptive", "AC", "AB", "Checked SSCC vs BR (Adaptive A)"),
    "UF_vs_UB": ("common_per_epoch", "UF", "UB", "Force-all SSCC vs BR (Common per-epoch U)"),
    "AF_vs_AB": ("adaptive", "AF", "AB", "Force-all SSCC vs BR (Adaptive A)"),
    "UC_vs_UF": ("common_per_epoch", "UC", "UF", "Checked vs Force-all SSCC (Common per-epoch U)"),
    "AC_vs_AF": ("adaptive", "AC", "AF", "Checked vs Force-all SSCC (Adaptive A)"),
}


def cell_id_for(x: int, y: int) -> str:
    return f"X{x:03d}Y{y:03d}"


def quantile_sorted(sorted_vals: Sequence[float], q: float) -> float:
    n = len(sorted_vals)
    if n == 0:
        return float("nan")
    if n == 1:
        return float(sorted_vals[0])
    pos = q * (n - 1)
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    if lo == hi:
        return float(sorted_vals[lo])
    frac = pos - lo
    return float(sorted_vals[lo] * (1.0 - frac) + sorted_vals[hi] * frac)


def classify_ratio_ci(r_lo: Optional[float], r_hi: Optional[float]) -> str:
    if r_lo is None or r_hi is None or not (math.isfinite(r_lo) and math.isfinite(r_hi)):
        return "MISSING"
    if r_hi < EQUIV_LO:
        return "SSCC_WIN"
    if r_lo > EQUIV_HI:
        return "BR_WIN"
    if r_lo >= EQUIV_LO and r_hi <= EQUIV_HI:
        return "EQUIVALENT"
    return "INCONCLUSIVE"


# ---------------------------------------------------------------------------
# Loading & paired block construction
# ---------------------------------------------------------------------------

def load_jsonl(path: Path) -> List[Dict[str, object]]:
    rows: List[Dict[str, object]] = []
    for raw in path.read_text(encoding="utf-8", errors="replace").splitlines():
        s = raw.strip()
        if s:
            rows.append(json.loads(s))
    return rows


def extract_paired_log2_by_cell_seed(
    records: Sequence[Mapping[str, object]],
    *,
    num_variant: str,
    den_variant: str,
    metric_key: str = "total_ns",
) -> Tuple[Dict[str, Dict[int, List[float]]], Dict[str, Dict[str, int]]]:
    """Build `paired[cell_id][seed] = [log2(T_num / T_den), ...]` strictly paired by `block_id`.

    Also returns per-cell status counts (`ok_blocks`, `unreachable_rows`, `failed_rows`).
    """
    # Group by (cell_id, workload_seed, block_id)
    blocks: Dict[Tuple[str, int, str], Dict[str, Mapping[str, object]]] = defaultdict(dict)
    cell_status: Dict[str, Dict[str, int]] = defaultdict(
        lambda: {"ok_blocks": 0, "unreachable_rows": 0, "failed_rows": 0, "incomplete_blocks": 0}
    )

    for rec in records:
        if bool(rec.get("instrumented", False)):
            raise ValueError("Refusing to analyze instrumented records in timing analysis")
        vc = str(rec.get("variant_code", ""))
        if vc not in (num_variant, den_variant):
            continue
        cid = str(rec["cell_id"])
        seed = int(rec["workload_seed"])
        bid = str(rec["block_id"])
        st = str(rec.get("status", "unknown"))
        if st == "unreachable":
            cell_status[cid]["unreachable_rows"] += 1
        elif st != "ok":
            cell_status[cid]["failed_rows"] += 1
        blocks[(cid, seed, bid)][vc] = rec

    paired: Dict[str, Dict[int, List[float]]] = defaultdict(lambda: defaultdict(list))
    for (cid, seed, _bid), pair in sorted(blocks.items()):
        r_num = pair.get(num_variant)
        r_den = pair.get(den_variant)
        if r_num is None or r_den is None:
            cell_status[cid]["incomplete_blocks"] += 1
            continue
        if r_num.get("status") != "ok" or r_den.get("status") != "ok":
            cell_status[cid]["incomplete_blocks"] += 1
            continue
        v_num = r_num.get(metric_key)
        v_den = r_den.get(metric_key)
        if v_num is None or v_den is None:
            cell_status[cid]["incomplete_blocks"] += 1
            continue
        f_num = float(v_num)
        f_den = float(v_den)
        if not (math.isfinite(f_num) and math.isfinite(f_den) and f_num > 0.0 and f_den > 0.0):
            cell_status[cid]["incomplete_blocks"] += 1
            continue
        paired[cid][seed].append(math.log2(f_num / f_den))
        cell_status[cid]["ok_blocks"] += 1

    return paired, cell_status


# ---------------------------------------------------------------------------
# Synchronized 2-level Hierarchical Bootstrap & Interaction Test
# ---------------------------------------------------------------------------

def _cell_point_estimate(seed_map: Mapping[int, Sequence[float]], active_seeds: Sequence[int]) -> Optional[float]:
    seed_means: List[float] = []
    for s in active_seeds:
        vals = seed_map.get(s)
        if vals:
            seed_means.append(math.fsum(vals) / len(vals))
    if not seed_means:
        return None
    return math.fsum(seed_means) / len(seed_means)


def run_hierarchical_bootstrap_grid(
    paired: Mapping[str, Mapping[int, Sequence[float]]],
    cell_status: Mapping[str, Mapping[str, int]],
    active_seeds: Sequence[int],
    *,
    n_resamples: int = DEFAULT_BOOTSTRAP_RESAMPLES,
    boot_seed: int = DEFAULT_BOOTSTRAP_SEED,
) -> Dict[str, object]:
    """Run synchronized 2-level hierarchical bootstrap across all 49 cells.

    Level 1: resample `active_seeds` with replacement synchronously across the grid.
    Level 2: for each drawn seed occurrence and cell, resample its blocks with replacement.
    """
    seeds = list(active_seeds)
    n_seeds = len(seeds)
    rng = random.Random(boot_seed)

    # Precompute point estimates and determine which cells are available
    point_L: Dict[str, Optional[float]] = {}
    cell_available: Dict[str, bool] = {}
    for cid in ALL_CELLS:
        st = cell_status.get(cid, {})
        if st.get("unreachable_rows", 0) > 0 and st.get("ok_blocks", 0) == 0:
            point_L[cid] = None
            cell_available[cid] = False
            continue
        est = _cell_point_estimate(paired.get(cid, {}), seeds)
        point_L[cid] = est
        cell_available[cid] = est is not None

    boot_L: Dict[str, List[float]] = {cid: [] for cid in ALL_CELLS if cell_available[cid]}
    avail_cids = list(boot_L.keys())

    # Corner IDs for synchronized endpoint interaction test
    c_2_0 = cell_id_for(2, 0)
    c_128_0 = cell_id_for(128, 0)
    c_2_100 = cell_id_for(2, 100)
    c_128_100 = cell_id_for(128, 100)
    corners_valid = all(cell_available.get(c, False) for c in (c_2_0, c_128_0, c_2_100, c_128_100))

    boot_delta_by_y: Dict[int, List[float]] = {
        y: []
        for y in Y_AXIS
        if cell_available.get(cell_id_for(2, y), False)
        and cell_available.get(cell_id_for(128, y), False)
    }
    boot_interaction: List[float] = []

    if n_seeds > 0 and avail_cids:
        for _ in range(n_resamples):
            # Level 1: synchronous seed draw across the entire 49-cell grid
            drawn_seeds = [seeds[rng.randrange(n_seeds)] for _ in range(n_seeds)]
            draw_L: Dict[str, float] = {}

            for cid in avail_cids:
                smap = paired[cid]
                acc_s = 0.0
                cnt_s = 0
                for ds in drawn_seeds:
                    bvals = smap.get(ds)
                    if not bvals:
                        continue
                    nb = len(bvals)
                    # Level 2: resample complete blocks within drawn seed
                    acc_b = 0.0
                    for _k in range(nb):
                        acc_b += bvals[rng.randrange(nb)]
                    acc_s += acc_b / nb
                    cnt_s += 1
                if cnt_s > 0:
                    val = acc_s / cnt_s
                    draw_L[cid] = val
                    boot_L[cid].append(val)

            for y, blist in boot_delta_by_y.items():
                cl = cell_id_for(2, y)
                ch = cell_id_for(128, y)
                if cl in draw_L and ch in draw_L:
                    blist.append(draw_L[ch] - draw_L[cl])

            if corners_valid and all(c in draw_L for c in (c_2_0, c_128_0, c_2_100, c_128_100)):
                d0 = draw_L[c_128_0] - draw_L[c_2_0]
                d1 = draw_L[c_128_100] - draw_L[c_2_100]
                boot_interaction.append(d1 - d0)

    # Summarize every cell
    cells_out: Dict[str, Dict[str, object]] = {}
    for x in X_AXIS:
        for y in Y_AXIS:
            cid = cell_id_for(x, y)
            st = dict(cell_status.get(cid, {"ok_blocks": 0, "unreachable_rows": 0, "failed_rows": 0, "incomplete_blocks": 0}))
            if not cell_available[cid]:
                cls = "UNREACHABLE" if st.get("unreachable_rows", 0) > 0 else "MISSING"
                cells_out[cid] = {
                    "cell_id": cid,
                    "x_target": x,
                    "y_target_pct": y,
                    "status": cls,
                    "L_mean": None,
                    "L_ci95": None,
                    "R_gm": None,
                    "R_ci95": None,
                    "classification": cls,
                    "seed_count": 0,
                    "block_count": st.get("ok_blocks", 0),
                    "counts": st,
                }
                continue

            l_pt = float(point_L[cid])  # type: ignore[arg-type]
            dist = sorted(boot_L[cid])
            l_lo = quantile_sorted(dist, 0.025)
            l_hi = quantile_sorted(dist, 0.975)
            r_pt = 2.0 ** l_pt
            r_lo = 2.0 ** l_lo
            r_hi = 2.0 ** l_hi
            cls = classify_ratio_ci(r_lo, r_hi)
            active_s_in_cell = sum(1 for s in seeds if paired.get(cid, {}).get(s))
            cells_out[cid] = {
                "cell_id": cid,
                "x_target": x,
                "y_target_pct": y,
                "status": "ok",
                "L_mean": round(l_pt, 6),
                "L_ci95": [round(l_lo, 6), round(l_hi, 6)],
                "R_gm": round(r_pt, 6),
                "R_ci95": [round(r_lo, 6), round(r_hi, 6)],
                "classification": cls,
                "seed_count": active_s_in_cell,
                "block_count": st.get("ok_blocks", 0),
                "counts": st,
            }

    # Summarize per-row Delta(y) = L(128, y) - L(2, y) and preset endpoint interaction
    delta_by_y_out: Dict[str, Dict[str, object]] = {}
    for y in Y_AXIS:
        cl = cell_id_for(2, y)
        ch = cell_id_for(128, y)
        if y not in boot_delta_by_y or not boot_delta_by_y[y]:
            delta_by_y_out[str(y)] = {"valid": False, "point": None, "ci95": None}
            continue
        pt = float(point_L[ch]) - float(point_L[cl])  # type: ignore[arg-type]
        sdist = sorted(boot_delta_by_y[y])
        lo = quantile_sorted(sdist, 0.025)
        hi = quantile_sorted(sdist, 0.975)
        delta_by_y_out[str(y)] = {
            "valid": True,
            "point": round(pt, 6),
            "ci95": [round(lo, 6), round(hi, 6)],
            "strictly_negative": bool(hi < 0.0),
            "strictly_positive": bool(lo > 0.0),
        }

    if not corners_valid or not boot_interaction:
        missing_corners = [c for c in (c_2_0, c_128_0, c_2_100, c_128_100) if not cell_available.get(c, False)]
        endpoint_test: Dict[str, object] = {
            "status": "INVALID_CORNER_MISSING",
            "reason": f"Endpoint interaction test invalid due to unreachable/missing corners: {missing_corners}",
            "missing_corners": missing_corners,
            "delta_y0": delta_by_y_out.get("0"),
            "delta_y100": delta_by_y_out.get("100"),
            "interaction_d1_minus_d0": None,
            "delta_y0_strictly_neg": False,
            "interaction_strictly_pos": False,
            "hypothesis_supported": False,
        }
    else:
        d0_pt = float(point_L[c_128_0]) - float(point_L[c_2_0])  # type: ignore[arg-type]
        d1_pt = float(point_L[c_128_100]) - float(point_L[c_2_100])  # type: ignore[arg-type]
        inter_pt = d1_pt - d0_pt
        s_inter = sorted(boot_interaction)
        i_lo = quantile_sorted(s_inter, 0.025)
        i_hi = quantile_sorted(s_inter, 0.975)
        d0_neg = bool(delta_by_y_out["0"]["strictly_negative"])
        inter_pos = bool(i_lo > 0.0)
        endpoint_test = {
            "status": "VALID",
            "reason": None,
            "missing_corners": [],
            "delta_y0": delta_by_y_out["0"],
            "delta_y100": delta_by_y_out["100"],
            "interaction_d1_minus_d0": {
                "point": round(inter_pt, 6),
                "ci95": [round(i_lo, 6), round(i_hi, 6)],
                "strictly_positive": inter_pos,
            },
            "delta_y0_strictly_neg": d0_neg,
            "interaction_strictly_pos": inter_pos,
            "hypothesis_supported": bool(d0_neg and inter_pos),
        }

    # Row-wise adjacent reversals (allows 0, 1, or multiple reversals without forcing monotonicity)
    reversals_by_y: Dict[str, List[Dict[str, object]]] = {}
    for y in Y_AXIS:
        row_rev: List[Dict[str, object]] = []
        prev_x: Optional[int] = None
        prev_l: Optional[float] = None
        for x in X_AXIS:
            cid = cell_id_for(x, y)
            lv = cells_out[cid]["L_mean"]
            if lv is None:
                continue
            lf = float(lv)
            if prev_l is not None and prev_x is not None:
                if (prev_l < 0.0 < lf) or (prev_l > 0.0 > lf):
                    direction = "SSCC_to_BR" if prev_l < 0.0 else "BR_to_SSCC"
                    row_rev.append(
                        {
                            "from_x": prev_x,
                            "to_x": x,
                            "from_L": round(prev_l, 6),
                            "to_L": round(lf, 6),
                            "direction": direction,
                        }
                    )
            prev_x = x
            prev_l = lf
        reversals_by_y[str(y)] = row_rev

    return {
        "n_resamples": n_resamples,
        "boot_seed": boot_seed,
        "active_seeds": seeds,
        "cells": cells_out,
        "delta_by_y": delta_by_y_out,
        "endpoint_interaction_test": endpoint_test,
        "row_reversals": reversals_by_y,
    }


def run_loso_sensitivity(
    paired: Mapping[str, Mapping[int, Sequence[float]]],
    cell_status: Mapping[str, Mapping[str, int]],
    all_seeds: Sequence[int],
    full_result: Mapping[str, object],
    *,
    n_resamples: int = 2000,
    boot_seed: int = DEFAULT_BOOTSTRAP_SEED + 100,
) -> Dict[str, object]:
    """Leave-One-Seed-Out (LOSO) sensitivity across all seeds."""
    seeds = list(all_seeds)
    if len(seeds) < 2:
        return {"performed": False, "reason": "fewer than 2 seeds"}

    full_cells: Mapping[str, Mapping[str, object]] = full_result["cells"]  # type: ignore[assignment]
    full_ep: Mapping[str, object] = full_result["endpoint_interaction_test"]  # type: ignore[assignment]

    per_dropped: Dict[str, Dict[str, object]] = {}
    cell_l_vals: Dict[str, List[float]] = defaultdict(list)
    cell_cls_flips: Dict[str, List[int]] = defaultdict(list)
    ep_flips: List[int] = []
    inter_pts: List[float] = []
    d0_pts: List[float] = []

    for idx, dropped in enumerate(seeds):
        subset = [s for s in seeds if s != dropped]
        sub_res = run_hierarchical_bootstrap_grid(
            paired,
            cell_status,
            subset,
            n_resamples=n_resamples,
            boot_seed=boot_seed + idx,
        )
        sub_cells = sub_res["cells"]
        sub_ep = sub_res["endpoint_interaction_test"]
        flips_here = 0
        for cid in ALL_CELLS:
            lv = sub_cells[cid]["L_mean"]
            if lv is not None:
                cell_l_vals[cid].append(float(lv))
            if sub_cells[cid]["classification"] != full_cells[cid]["classification"]:
                cell_cls_flips[cid].append(dropped)
                flips_here += 1

        if sub_ep["hypothesis_supported"] != full_ep["hypothesis_supported"]:
            ep_flips.append(dropped)
        if sub_ep["status"] == "VALID":
            inter_pts.append(float(sub_ep["interaction_d1_minus_d0"]["point"]))
            d0_pts.append(float(sub_ep["delta_y0"]["point"]))

        per_dropped[str(dropped)] = {
            "dropped_seed": dropped,
            "remaining_seeds": subset,
            "cell_classification_flips": flips_here,
            "endpoint_status": sub_ep["status"],
            "endpoint_delta_y0": sub_ep.get("delta_y0"),
            "endpoint_interaction": sub_ep.get("interaction_d1_minus_d0"),
            "endpoint_hypothesis_supported": sub_ep["hypothesis_supported"],
        }

    cell_ranges = {
        cid: {
            "L_min": round(min(vs), 6),
            "L_max": round(max(vs), 6),
            "L_span": round(max(vs) - min(vs), 6),
            "flipped_when_dropping_seeds": cell_cls_flips.get(cid, []),
        }
        for cid, vs in cell_l_vals.items()
    }
    return {
        "performed": True,
        "loso_resamples": n_resamples,
        "seeds_tested": seeds,
        "endpoint_hypothesis_stable": len(ep_flips) == 0,
        "endpoint_flipped_seeds": ep_flips,
        "endpoint_delta_y0_range": [round(min(d0_pts), 6), round(max(d0_pts), 6)] if d0_pts else None,
        "endpoint_interaction_range": [round(min(inter_pts), 6), round(max(inter_pts), 6)] if inter_pts else None,
        "cells_with_any_classification_flip": sorted(cell_cls_flips.keys()),
        "cell_ranges": cell_ranges,
        "per_dropped_seed": per_dropped,
    }


# ---------------------------------------------------------------------------
# Audit README item 4: Frozen External Extrapolation & Regret Evaluator
# ---------------------------------------------------------------------------

def _nearest_smaller_tie(val: float, grid: Sequence[float]) -> int:
    best_i = 0
    best_d = abs(val - grid[0])
    for i in range(1, len(grid)):
        d = abs(val - grid[i])
        if d < best_d - 1e-12:
            best_d = d
            best_i = i
        # On exact tie (`abs(d - best_d) <= 1e-12`), keep earlier (smaller) value per README item 4
    return best_i


def evaluate_external_extrapolation(
    grid_cells: Mapping[str, Mapping[str, object]],
    external_apps: Sequence[Mapping[str, object]],
) -> Dict[str, object]:
    """Evaluate Audit README item 4 frozen extrapolation rules on unseen external apps.

    Each item in `external_apps` has:
      - `app_id`, `config_id`, `obs_T_BR_ms`, `obs_T_SSCC_ms`,
      - `profile_x` (None or <=0 if zero denominator), `profile_y_pct` (None if unavailable),
      - optional `profile_cost_ms` (default 0.0).
    """
    log2_x_grid = [math.log2(x) for x in X_AXIS]
    y_grid = [float(y) for y in Y_AXIS]

    # Precompute 1D x-only column equal-weight mean of L(x, y) across available y
    col_mean_L: Dict[int, Optional[float]] = {}
    for x in X_AXIS:
        vals = [
            float(grid_cells[cell_id_for(x, y)]["L_mean"])
            for y in Y_AXIS
            if grid_cells.get(cell_id_for(x, y), {}).get("L_mean") is not None
        ]
        col_mean_L[x] = (math.fsum(vals) / len(vals)) if vals else None

    rows_out: List[Dict[str, object]] = []
    policies = ("always_sscc", "always_br", "rule_1d_x", "rule_2d_xy")
    cov_1d = 0
    cov_2d = 0

    for item in external_apps:
        t_br = float(item["obs_T_BR_ms"])
        t_sscc = float(item["obs_T_SSCC_ms"])
        oracle = min(t_br, t_sscc)
        prof_ms = float(item.get("profile_cost_ms", 0.0))
        px = item.get("profile_x")
        py = item.get("profile_y_pct")

        # 1D x-only decision (fallback to BR if px missing, <=0, out-of-grid, or column missing)
        in_x_bounds = px is not None and math.isfinite(float(px)) and (X_AXIS[0] <= float(px) <= X_AXIS[-1])
        if in_x_bounds:
            xi = _nearest_smaller_tie(math.log2(float(px)), log2_x_grid)
            x_near = X_AXIS[xi]
            cm = col_mean_L.get(x_near)
            if cm is not None:
                pick_1d = "SSCC" if cm < 0.0 else "BR"
                cov_1d += 1
            else:
                pick_1d = "BR"
        else:
            x_near = None
            pick_1d = "BR"

        # 2D (x, y) decision (fallback to BR if out-of-grid, zero denom, or cell missing)
        in_y_bounds = py is not None and math.isfinite(float(py)) and (Y_AXIS[0] <= float(py) <= Y_AXIS[-1])
        if in_x_bounds and in_y_bounds:
            xi = _nearest_smaller_tie(math.log2(float(px)), log2_x_grid)
            yi = _nearest_smaller_tie(float(py), y_grid)
            x_n2, y_n2 = X_AXIS[xi], Y_AXIS[yi]
            cell = grid_cells.get(cell_id_for(x_n2, y_n2), {})
            r_gm = cell.get("R_gm")
            if r_gm is not None:
                pick_2d = "SSCC" if float(r_gm) < 1.0 else "BR"
                cov_2d += 1
            else:
                pick_2d = "BR"
        else:
            x_n2, y_n2 = None, None
            pick_2d = "BR"

        picks = {
            "always_sscc": "SSCC",
            "always_br": "BR",
            "rule_1d_x": pick_1d,
            "rule_2d_xy": pick_2d,
        }
        regrets_no_prof: Dict[str, float] = {}
        regrets_with_prof: Dict[str, float] = {}
        for pol, choice in picks.items():
            chosen_t = t_sscc if choice == "SSCC" else t_br
            regrets_no_prof[pol] = 100.0 * (chosen_t - oracle) / oracle
            extra = prof_ms if pol in ("rule_1d_x", "rule_2d_xy") else 0.0
            regrets_with_prof[pol] = 100.0 * ((chosen_t + extra) - oracle) / oracle

        rows_out.append(
            {
                "app_id": str(item["app_id"]),
                "config_id": str(item.get("config_id", item["app_id"])),
                "nearest_x": x_near,
                "nearest_2d": [x_n2, y_n2] if x_n2 is not None else None,
                "picks": picks,
                "regret_pct_before_profile": {k: round(v, 4) for k, v in regrets_no_prof.items()},
                "regret_pct_after_profile": {k: round(v, 4) for k, v in regrets_with_prof.items()},
            }
        )

    # App-weighted aggregation (mean within app first, then equal weight across apps)
    by_app: Dict[str, List[Dict[str, object]]] = defaultdict(list)
    for r in rows_out:
        by_app[str(r["app_id"])].append(r)

    summary_pol: Dict[str, Dict[str, float]] = {}
    for pol in policies:
        app_no_prof = [
            math.fsum(float(r["regret_pct_before_profile"][pol]) for r in grp) / len(grp)
            for grp in by_app.values()
        ]
        app_with_prof = [
            math.fsum(float(r["regret_pct_after_profile"][pol]) for r in grp) / len(grp)
            for grp in by_app.values()
        ]
        summary_pol[pol] = {
            "app_weighted_mean_regret_before_profile_pct": round(math.fsum(app_no_prof) / len(app_no_prof), 4) if app_no_prof else 0.0,
            "app_weighted_mean_regret_after_profile_pct": round(math.fsum(app_with_prof) / len(app_with_prof), 4) if app_with_prof else 0.0,
        }

    n_ext = len(external_apps)
    return {
        "n_configs": n_ext,
        "n_apps": len(by_app),
        "coverage_1d_pct": round(100.0 * cov_1d / n_ext, 2) if n_ext else 0.0,
        "coverage_2d_pct": round(100.0 * cov_2d / n_ext, 2) if n_ext else 0.0,
        "policies": summary_pol,
        "rows": rows_out,
    }


# ---------------------------------------------------------------------------
# Diagnostic & §6 Cost-Model Cross-Check Summarizer
# ---------------------------------------------------------------------------

def summarize_diagnostics_by_cell(
    ver_records: Sequence[Mapping[str, object]],
    consts: Optional[Mapping[str, float]] = None,
) -> Dict[str, Dict[str, object]]:
    """Aggregate per-cell diagnostic counters (`repeated_node_visits` vs `total_nodes_visited`,
    `D_nz`, `P_enq`, `S`, dynamic elision `e`, and optional §6 `(alpha, beta, m)`)."""
    grouped: Dict[str, List[Mapping[str, object]]] = defaultdict(list)
    for r in ver_records:
        grouped[str(r["cell_id"])].append(r)

    out: Dict[str, Dict[str, object]] = {}
    for cid, recs in sorted(grouped.items()):
        def _mean_v(vcode: str, key: str) -> float:
            vals = [
                float(r["variants"][vcode][key])
                for r in recs
                if vcode in r.get("variants", {}) and r["variants"][vcode].get("status") == "ok" and key in r["variants"][vcode]
            ]
            return (math.fsum(vals) / len(vals)) if vals else 0.0

        d_nz = _mean_v("UB", "decref_nonzero_cycle_capable")
        p_enq = _mean_v("UB", "purple_enqueued")
        p_dup = _mean_v("UB", "purple_already_buffered")
        s_uf = _mean_v("UF", "sscc_dyn_barriers_executed")
        s_uc = _mean_v("UC", "sscc_dyn_barriers_executed")
        e_dyn = (1.0 - s_uc / s_uf) if s_uf > 0.0 else 0.0
        i_w_uc = _mean_v("UC", "sscc_witnesses_inserted")
        m_w_uc = _mean_v("UC", "sscc_witness_maint_ops")
        w_br = _mean_v("UB", "total_nodes_visited") + _mean_v("UB", "total_edges_visited")
        w_uc = _mean_v("UC", "total_nodes_visited") + _mean_v("UC", "total_edges_visited")

        entry: Dict[str, object] = {
            "cell_id": cid,
            "n_seeds": len(recs),
            "x_meas_mean": round(math.fsum(float(r["x_meas"]) for r in recs if r.get("x_meas") is not None) / len(recs), 4) if recs else None,
            "y_meas_pct_mean": round(math.fsum(float(r["y_meas_pct"]) for r in recs if r.get("y_meas_pct") is not None) / len(recs), 4) if recs else None,
            "UB_repeated_node_visits": round(_mean_v("UB", "repeated_node_visits"), 1),
            "UB_total_nodes_visited": round(_mean_v("UB", "total_nodes_visited"), 1),
            "UC_repeated_node_visits": round(_mean_v("UC", "repeated_node_visits"), 1),
            "UC_total_nodes_visited": round(_mean_v("UC", "total_nodes_visited"), 1),
            "UF_repeated_node_visits": round(_mean_v("UF", "repeated_node_visits"), 1),
            "UF_total_nodes_visited": round(_mean_v("UF", "total_nodes_visited"), 1),
            "D_nz": round(d_nz, 1),
            "P_enq": round(p_enq, 1),
            "P_dup": round(p_dup, 1),
            "S_force_all": round(s_uf, 1),
            "S_checked": round(s_uc, 1),
            "e_dyn": round(e_dyn, 6),
            "I_W_checked": round(i_w_uc, 1),
            "M_W_checked": round(m_w_uc, 1),
            "W_scan_UB": round(w_br, 1),
            "W_scan_UC": round(w_uc, 1),
        }
        if consts is not None:
            br_mut = consts["c_d_chk"] * d_nz + consts["c_d_buf"] * p_enq
            sscc_mut = consts["c_s_chk"] * s_uc + consts["c_s_ins"] * i_w_uc + consts["c_maint"] * m_w_uc
            br_scan = consts["c_scan_BR"] * w_br
            sscc_scan = consts["c_scan_SSCC"] * w_uc
            delta_ns = (sscc_mut + sscc_scan) - (br_mut + br_scan)
            alpha = (br_mut - sscc_mut) / br_scan if br_scan > 0.0 else None
            beta = sscc_scan / br_scan if br_scan > 0.0 else None
            margin = (1.0 + alpha - beta) if (alpha is not None and beta is not None) else None
            entry["cost_model_U"] = {
                "delta_T_ns": round(delta_ns, 2),
                "pred_winner": "SSCC" if delta_ns < 0.0 else "BR",
                "alpha": round(alpha, 5) if alpha is not None else None,
                "beta": round(beta, 5) if beta is not None else None,
                "margin_m": round(margin, 5) if margin is not None else None,
            }
        out[cid] = entry
    return out


# ---------------------------------------------------------------------------
# Rendering: Markdown Report & Pure-Stdlib SVG Heatmap
# ---------------------------------------------------------------------------

def render_heatmap_svg(
    pair_label: str,
    cells: Mapping[str, Mapping[str, object]],
    out_svg: Path,
) -> None:
    """Render a publication-grade 7x7 paired log2(R) heatmap SVG using pure stdlib."""
    cell_w, cell_h = 88, 52
    margin_l, margin_t, margin_r, margin_b = 90, 64, 30, 60
    width = margin_l + len(X_AXIS) * cell_w + margin_r
    height = margin_t + len(Y_AXIS) * cell_h + margin_b

    def _color_for_L(lv: Optional[float], status: str) -> str:
        if lv is None or status in ("UNREACHABLE", "MISSING"):
            return "#d9d9d9"
        # Diverging blue (SSCC faster, L < 0) - white (0) - red (BR faster, L > 0), clamped at +-0.5
        t = max(-1.0, min(1.0, lv / 0.5))
        if t < 0.0:
            a = -t
            r = int(round(255 * (1.0 - 0.78 * a)))
            g = int(round(255 * (1.0 - 0.50 * a)))
            b = int(round(255 * (1.0 - 0.12 * a)))
        else:
            a = t
            r = int(round(255 * (1.0 - 0.12 * a)))
            g = int(round(255 * (1.0 - 0.68 * a)))
            b = int(round(255 * (1.0 - 0.72 * a)))
        return f"#{r:02x}{g:02x}{b:02x}"

    badge_map = {
        "SSCC_WIN": "S",
        "BR_WIN": "B",
        "EQUIVALENT": "=",
        "INCONCLUSIVE": "?",
        "UNREACHABLE": "NA",
        "MISSING": "-",
    }

    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" font-family="sans-serif">',
        f'<rect width="{width}" height="{height}" fill="#ffffff"/>',
        f'<text x="{width/2:.1f}" y="26" text-anchor="middle" font-size="14" font-weight="bold">{pair_label}</text>',
        f'<text x="{width/2:.1f}" y="44" text-anchor="middle" font-size="11" fill="#444">Color: paired mean log2(R) (blue=SSCC faster, red=BR faster) | Badge: S(&lt;0.95) B(&gt;1.05) =([0.95,1.05]) ?(inc)</text>',
    ]

    for xi, x in enumerate(X_AXIS):
        cx = margin_l + xi * cell_w + cell_w / 2
        lines.append(
            f'<text x="{cx:.1f}" y="{margin_t + len(Y_AXIS)*cell_h + 24}" text-anchor="middle" font-size="12">x={x}</text>'
        )

    for yi, y in enumerate(reversed(Y_AXIS)):
        ry = margin_t + yi * cell_h
        lines.append(
            f'<text x="{margin_l - 12}" y="{ry + cell_h/2 + 4:.1f}" text-anchor="end" font-size="12">y={y}%</text>'
        )
        for xi, x in enumerate(X_AXIS):
            rx = margin_l + xi * cell_w
            c = cells[cell_id_for(x, y)]
            lv = c["L_mean"]
            rg = c["R_gm"]
            cls = str(c["classification"])
            fill = _color_for_L(float(lv) if lv is not None else None, cls)
            lines.append(
                f'<rect x="{rx}" y="{ry}" width="{cell_w - 2}" height="{cell_h - 2}" fill="{fill}" stroke="#666" stroke-width="0.7"/>'
            )
            if rg is not None and lv is not None:
                lines.append(
                    f'<text x="{rx + cell_w/2:.1f}" y="{ry + 21}" text-anchor="middle" font-size="11" font-weight="bold">{float(rg):.3f}x</text>'
                )
                lines.append(
                    f'<text x="{rx + cell_w/2:.1f}" y="{ry + 38}" text-anchor="middle" font-size="10" fill="#222">L={float(lv):+.3f} [{badge_map.get(cls, "?")}]</text>'
                )
            else:
                lines.append(
                    f'<text x="{rx + cell_w/2:.1f}" y="{ry + 30}" text-anchor="middle" font-size="11" fill="#555">{badge_map.get(cls, "-")}</text>'
                )

    lines.append(
        f'<text x="{margin_l + len(X_AXIS)*cell_w/2:.1f}" y="{height - 12}" text-anchor="middle" font-size="12" font-weight="bold">Non-zero Decref Density x = D_nz / S</text>'
    )
    lines.append("</svg>")
    out_svg.parent.mkdir(parents=True, exist_ok=True)
    out_svg.write_text("\n".join(lines) + "\n", encoding="utf-8")


def render_markdown_report(report: Mapping[str, object]) -> str:
    lines: List[str] = [
        f"# Phase 7D RQ7 2D Mechanism Grid Statistical Report (`{report['platform']}`)",
        "",
        f"- Generated UTC: `{report['generated_utc']}`",
        f"- Equivalence band: `[{EQUIV_LO:.2f}, {EQUIV_HI:.2f}]` on paired geometric mean ratio `R = 2^L`",
        f"- Hierarchical bootstrap: `{report['n_resamples']}` synchronized 2-level draws (seed `{report['boot_seed']}`)",
        "",
    ]
    badge = {"SSCC_WIN": "S", "BR_WIN": "B", "EQUIVALENT": "=", "INCONCLUSIVE": "?", "UNREACHABLE": "NA", "MISSING": "-"}
    pairs: Mapping[str, Mapping[str, object]] = report["comparisons"]  # type: ignore[assignment]
    for pid, pres in pairs.items():
        lines.append(f"## {pid}: {pres['label']}")
        lines.append("")
        ep = pres["endpoint_interaction_test"]
        lines.append(f"- **Endpoint Interaction Test (`Delta(y) = L(128, y) - L(2, y)`)**: status=`{ep['status']}`, supported=`{ep['hypothesis_supported']}`")
        if ep["status"] == "VALID":
            d0 = ep["delta_y0"]
            d1 = ep["delta_y100"]
            inter = ep["interaction_d1_minus_d0"]
            lines.append(
                f"  - `Delta(0%)` = `{d0['point']:+.4f}` (95% CI `[{d0['ci95'][0]:+.4f}, {d0['ci95'][1]:+.4f}]`, `< 0`: `{ep['delta_y0_strictly_neg']}`)"
            )
            lines.append(
                f"  - `Delta(100%)` = `{d1['point']:+.4f}` (95% CI `[{d1['ci95'][0]:+.4f}, {d1['ci95'][1]:+.4f}]`)"
            )
            lines.append(
                f"  - `Delta(100%) - Delta(0%)` = `{inter['point']:+.4f}` (95% CI `[{inter['ci95'][0]:+.4f}, {inter['ci95'][1]:+.4f}]`, `> 0`: `{ep['interaction_strictly_pos']}`)"
            )
        loso = pres.get("loso_sensitivity", {})
        if loso.get("performed"):
            lines.append(
                f"- **LOSO Sensitivity**: endpoint_stable=`{loso['endpoint_hypothesis_stable']}`, "
                f"flipped_cells=`{len(loso['cells_with_any_classification_flip'])}`"
            )
        lines.append("")
        header = "| y \\\\ x | " + " | ".join(f"x={x}" for x in X_AXIS) + " |"
        sep = "|---|" + "|".join("---:" for _ in X_AXIS) + "|"
        lines.extend([header, sep])
        cells = pres["cells"]
        for y in reversed(Y_AXIS):
            row_toks = [f"**{y}%**"]
            for x in X_AXIS:
                c = cells[cell_id_for(x, y)]
                if c["R_gm"] is None:
                    row_toks.append(badge.get(str(c["classification"]), "-"))
                else:
                    row_toks.append(f"{float(c['R_gm']):.3f}x ({badge.get(str(c['classification']), '?')})")
            lines.append("| " + " | ".join(row_toks) + " |")
        lines.append("")
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Full Analysis Driver
# ---------------------------------------------------------------------------

def analyze_platform_runs(
    records: Sequence[Mapping[str, object]],
    *,
    platform_label: str,
    ver_records: Optional[Sequence[Mapping[str, object]]] = None,
    calibrated_consts: Optional[Mapping[str, float]] = None,
    external_apps: Optional[Sequence[Mapping[str, object]]] = None,
    n_resamples: int = DEFAULT_BOOTSTRAP_RESAMPLES,
    loso_resamples: int = 2000,
    boot_seed: int = DEFAULT_BOOTSTRAP_SEED,
    svg_dir: Optional[Path] = None,
) -> Dict[str, object]:
    all_seeds = sorted({int(r["workload_seed"]) for r in records if "workload_seed" in r})
    comparisons: Dict[str, Dict[str, object]] = {}

    for idx, (pid, (sched, num_v, den_v, label)) in enumerate(PAIR_SPECS.items()):
        paired, cell_st = extract_paired_log2_by_cell_seed(
            records, num_variant=num_v, den_variant=den_v, metric_key="total_ns"
        )
        grid_res = run_hierarchical_bootstrap_grid(
            paired, cell_st, all_seeds, n_resamples=n_resamples, boot_seed=boot_seed + idx * 17
        )
        loso = run_loso_sensitivity(
            paired,
            cell_st,
            all_seeds,
            grid_res,
            n_resamples=loso_resamples,
            boot_seed=boot_seed + 1000 + idx * 17,
        )
        # Also compute mid-run-only and exit-cleanup-only paired geometric mean ratios per cell
        mid_paired, _ = extract_paired_log2_by_cell_seed(
            records, num_variant=num_v, den_variant=den_v, metric_key="mid_run_ns"
        )
        exit_paired, _ = extract_paired_log2_by_cell_seed(
            records, num_variant=num_v, den_variant=den_v, metric_key="exit_cleanup_ns"
        )
        for cid, cobj in grid_res["cells"].items():
            ml = _cell_point_estimate(mid_paired.get(cid, {}), all_seeds)
            el = _cell_point_estimate(exit_paired.get(cid, {}), all_seeds)
            cobj["mid_run_R_gm"] = round(2.0 ** ml, 6) if ml is not None else None
            cobj["exit_cleanup_R_gm"] = round(2.0 ** el, 6) if el is not None else None

        comparisons[pid] = {
            "pair_id": pid,
            "schedule": sched,
            "num_variant": num_v,
            "den_variant": den_v,
            "label": label,
            **grid_res,
            "loso_sensitivity": loso,
        }
        if svg_dir is not None and pid in ("UC_vs_UB", "AC_vs_AB", "UC_vs_UF", "AC_vs_AF"):
            render_heatmap_svg(
                f"{platform_label} — {label}",
                grid_res["cells"],
                svg_dir / f"rq7_heatmap_{platform_label}_{pid}.svg",
            )

    diag = summarize_diagnostics_by_cell(ver_records or [], calibrated_consts) if ver_records else {}
    ext_eval = {}
    if external_apps:
        ext_eval["common_per_epoch_U"] = evaluate_external_extrapolation(
            comparisons["UC_vs_UB"]["cells"], external_apps
        )
        ext_eval["adaptive_A"] = evaluate_external_extrapolation(
            comparisons["AC_vs_AB"]["cells"], external_apps
        )

    # Check if hypothesis holds under U vs A-only
    u_sup = bool(comparisons["UC_vs_UB"]["endpoint_interaction_test"]["hypothesis_supported"])
    a_sup = bool(comparisons["AC_vs_AB"]["endpoint_interaction_test"]["hypothesis_supported"])

    return {
        "schema_version": SCHEMA_VERSION,
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "platform": platform_label,
        "n_records": len(records),
        "seeds": all_seeds,
        "n_resamples": n_resamples,
        "loso_resamples": loso_resamples,
        "boot_seed": boot_seed,
        "equivalence_band": [EQUIV_LO, EQUIV_HI],
        "endpoint_summary": {
            "supported_under_U": u_sup,
            "supported_under_A": a_sup,
            "adaptive_only_caveat": bool(a_sup and not u_sup),
        },
        "comparisons": comparisons,
        "diagnostics_by_cell": diag,
        "external_extrapolation": ext_eval,
    }


# ---------------------------------------------------------------------------
# Comprehensive Pure-Python Self-Tests
# ---------------------------------------------------------------------------

def _make_synthetic_dataset(
    *,
    drop_corner: Optional[str] = None,
    outlier_seed: Optional[int] = None,
) -> List[Dict[str, object]]:
    """Generate a full 8,820-run synthetic RQ7 dataset with known analytical mechanism."""
    rng = random.Random(42)
    records: List[Dict[str, object]] = []
    order = 0
    seeds = (1201, 1202, 1203, 1204, 1205, 1206)
    for x in X_AXIS:
        lx = math.log2(x)
        for y in Y_AXIS:
            yf = y / 100.0
            cid = cell_id_for(x, y)
            # True log2(UC/UB): at y=0, strongly decreases with x (SSCC wins at high x);
            # at y=100%, persistent ring rescans offset decref advantage (interaction > 0!).
            true_L_uc = 0.08 - 0.09 * (1.0 - 0.80 * yf) * (lx - 1.0) + 0.14 * yf
            true_L_uf = true_L_uc + 0.06  # checked elision speeds up SSCC by ~4%
            for s in seeds:
                seed_shift = rng.gauss(0.0, 0.008)
                if outlier_seed is not None and s == outlier_seed:
                    seed_shift += 0.35
                for rep in range(1, 6):
                    bid = f"B_{cid}_{s}_{rep}"
                    base_ns = 10_000_000.0 * (1.0 + 0.02 * lx)
                    for vc in ("UB", "UF", "UC", "AB", "AF", "AC"):
                        order += 1
                        if drop_corner == cid:
                            records.append(
                                {
                                    "order_index": order,
                                    "block_id": bid,
                                    "cell_id": cid,
                                    "variant_code": vc,
                                    "workload_seed": s,
                                    "repeat_index": rep,
                                    "status": "unreachable",
                                    "total_ns": None,
                                    "mid_run_ns": None,
                                    "exit_cleanup_ns": None,
                                    "instrumented": False,
                                }
                            )
                            continue
                        noise = rng.gauss(0.0, 0.004)
                        if vc in ("UB", "AB"):
                            mult = 2.0 ** noise
                        elif vc in ("UF", "AF"):
                            mult = 2.0 ** (true_L_uf + seed_shift + noise)
                        else:
                            mult = 2.0 ** (true_L_uc + seed_shift + noise)
                        tot = int(round(base_ns * mult))
                        mid = int(round(tot * 0.85))
                        records.append(
                            {
                                "order_index": order,
                                "block_id": bid,
                                "cell_id": cid,
                                "variant_code": vc,
                                "workload_seed": s,
                                "repeat_index": rep,
                                "status": "ok",
                                "total_ns": tot,
                                "mid_run_ns": mid,
                                "exit_cleanup_ns": tot - mid,
                                "instrumented": False,
                            }
                        )
    return records


def run_self_test() -> int:
    # 1. Full 8,820-run synthetic grid: verify hierarchical bootstrap, equivalence band,
    #    preset endpoint interaction test (Delta(0) < 0 and Delta(1) - Delta(0) > 0), and LOSO.
    recs = _make_synthetic_dataset()
    assert len(recs) == 8820
    rep = analyze_platform_runs(
        recs, platform_label="selftest_win", n_resamples=600, loso_resamples=300
    )
    uc_ub = rep["comparisons"]["UC_vs_UB"]
    ep = uc_ub["endpoint_interaction_test"]
    assert ep["status"] == "VALID", f"Expected VALID endpoint test: {ep}"
    assert ep["delta_y0_strictly_neg"] is True, f"Expected Delta(0) < 0: {ep}"
    assert ep["interaction_strictly_pos"] is True, f"Expected Delta(1)-Delta(0) > 0: {ep}"
    assert ep["hypothesis_supported"] is True
    assert uc_ub["cells"]["X128Y000"]["classification"] == "SSCC_WIN"
    assert uc_ub["cells"]["X002Y100"]["classification"] == "BR_WIN"
    assert uc_ub["loso_sensitivity"]["endpoint_hypothesis_stable"] is True

    # 2. Equivalence band boundary checks
    assert classify_ratio_ci(0.80, 0.949) == "SSCC_WIN"
    assert classify_ratio_ci(1.051, 1.20) == "BR_WIN"
    assert classify_ratio_ci(0.96, 1.04) == "EQUIVALENT"
    assert classify_ratio_ci(0.94, 1.02) == "INCONCLUSIVE"
    assert classify_ratio_ci(0.98, 1.06) == "INCONCLUSIVE"

    # 3. Unreachable corner guard: must refuse endpoint interaction test (NEVER substitute 0!)
    recs_miss = _make_synthetic_dataset(drop_corner="X002Y000")
    rep_miss = analyze_platform_runs(
        recs_miss, platform_label="selftest_miss", n_resamples=200, loso_resamples=100
    )
    ep_miss = rep_miss["comparisons"]["UC_vs_UB"]["endpoint_interaction_test"]
    assert ep_miss["status"] == "INVALID_CORNER_MISSING"
    assert "X002Y000" in ep_miss["missing_corners"]
    assert rep_miss["comparisons"]["UC_vs_UB"]["cells"]["X002Y000"]["classification"] == "UNREACHABLE"

    # 4. Instrumented record guard: must refuse instrumented data
    bad_rec = dict(recs[0])
    bad_rec["instrumented"] = True
    caught = False
    try:
        extract_paired_log2_by_cell_seed([bad_rec], num_variant="UC", den_variant="UB")
    except ValueError:
        caught = True
    assert caught, "Analyzer failed to reject instrumented records"

    # 5. Audit README item 4 extrapolation rules (tie-break to smaller, fallback to BR, app-weighted regret)
    ext_apps = [
        {"app_id": "app_a", "config_id": "a1", "obs_T_BR_ms": 100.0, "obs_T_SSCC_ms": 70.0, "profile_x": 128.0, "profile_y_pct": 0.0, "profile_cost_ms": 5.0},
        {"app_id": "app_b", "config_id": "b1", "obs_T_BR_ms": 100.0, "obs_T_SSCC_ms": 120.0, "profile_x": 2.0, "profile_y_pct": 100.0, "profile_cost_ms": 5.0},
        # Zero-denom / out-of-grid fallback to BR
        {"app_id": "app_c", "config_id": "c1", "obs_T_BR_ms": 100.0, "obs_T_SSCC_ms": 110.0, "profile_x": None, "profile_y_pct": 50.0, "profile_cost_ms": 5.0},
    ]
    ext_res = evaluate_external_extrapolation(uc_ub["cells"], ext_apps)
    assert ext_res["coverage_2d_pct"] == round(200.0 / 3.0, 2)
    assert ext_res["policies"]["rule_2d_xy"]["app_weighted_mean_regret_before_profile_pct"] == 0.0
    assert ext_res["policies"]["rule_2d_xy"]["app_weighted_mean_regret_after_profile_pct"] > 0.0
    # Tie-break check: midpoint of log2(4)=2 and log2(8)=3 is 2.5 -> must pick smaller index (x=4, index 1)
    assert _nearest_smaller_tie(2.5, [math.log2(x) for x in X_AXIS]) == 1

    # 6. Markdown rendering sanity
    md = render_markdown_report(rep)
    assert "## UC_vs_UB:" in md and "Endpoint Interaction Test" in md

    print(
        "RQ7_ANALYZER_SELF_TEST PASS",
        json.dumps(
            {
                "delta_y0": ep["delta_y0"]["point"],
                "interaction": ep["interaction_d1_minus_d0"]["point"],
                "loso_stable": uc_ub["loso_sensitivity"]["endpoint_hypothesis_stable"],
                "ext_2d_regret_before": ext_res["policies"]["rule_2d_xy"]["app_weighted_mean_regret_before_profile_pct"],
            }
        ),
    )
    return 0


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="Phase 7D RQ7 Pre-Specified Statistical Analyzer")
    ap.add_argument("--self-test", action="store_true", help="Run built-in statistical self-tests")
    ap.add_argument("--runs-jsonl", type=Path, default=None, help="Input runs_<platform>.jsonl")
    ap.add_argument("--verification-jsonl", type=Path, default=None, help="Optional verification JSONL")
    ap.add_argument("--calibrated-constants", type=Path, default=None, help="Optional §6 constants JSON")
    ap.add_argument("--external-apps-json", type=Path, default=None, help="Optional external apps JSON")
    ap.add_argument("--platform", default="windows")
    ap.add_argument("--out-dir", type=Path, default=Path("bench/rq7/results"))
    ap.add_argument("--resamples", type=int, default=DEFAULT_BOOTSTRAP_RESAMPLES)
    ap.add_argument("--loso-resamples", type=int, default=2000)
    ap.add_argument("--boot-seed", type=int, default=DEFAULT_BOOTSTRAP_SEED)
    ap.add_argument("--no-svg", action="store_true")
    return ap


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = build_arg_parser()
    args = ap.parse_args(argv)
    if args.self_test:
        return run_self_test()
    if args.runs_jsonl is None:
        ap.print_help()
        return 2

    records = load_jsonl(args.runs_jsonl)
    ver_recs = load_jsonl(args.verification_jsonl) if (args.verification_jsonl and args.verification_jsonl.is_file()) else None
    consts = None
    if args.calibrated_constants and args.calibrated_constants.is_file():
        raw_c = json.loads(args.calibrated_constants.read_text(encoding="utf-8"))
        consts = raw_c.get("core_7_constants_ns", raw_c)
    ext_apps = None
    if args.external_apps_json and args.external_apps_json.is_file():
        ext_apps = json.loads(args.external_apps_json.read_text(encoding="utf-8"))

    svg_dir = None if args.no_svg else args.out_dir
    report = analyze_platform_runs(
        records,
        platform_label=args.platform,
        ver_records=ver_recs,
        calibrated_consts=consts,
        external_apps=ext_apps,
        n_resamples=args.resamples,
        loso_resamples=args.loso_resamples,
        boot_seed=args.boot_seed,
        svg_dir=svg_dir,
    )
    args.out_dir.mkdir(parents=True, exist_ok=True)
    out_json = args.out_dir / f"rq7_analysis_{args.platform}.json"
    out_md = args.out_dir / f"rq7_analysis_{args.platform}.md"
    out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    out_md.write_text(render_markdown_report(report), encoding="utf-8")
    print(json.dumps({"out_json": str(out_json), "out_md": str(out_md), "endpoint_summary": report["endpoint_summary"]}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
