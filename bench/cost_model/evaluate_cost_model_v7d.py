#!/usr/bin/env python3
"""Phase 7D transparent analytical cost-model evaluator (pure Python stdlib).

Upgrades bench/cost_model/evaluate_blind_test.py WITHOUT modifying Phase 6D
historical results. Supports two read-only modes:
  1. --audit-existing: reads Phase 6D blind-test JSON outputs, dual-platform
     calibrated constants (and optional raw calibration sweep JSONs), and emits
     cost_model_transparency_tables.json preserving Phase 6D metrics verbatim.
  2. --manifest/--calibrated/--observations: drop-in Phase 7D evaluator for
     unseen bidirectional apps and RQ7 2D grid cells (with optional frozen
     1D x-only / 2D (x,y) rules and measured profiling costs).

Pure Python 3.10+ stdlib (no numpy/scipy required). Writes UTF-8 (no BOM) + LF.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import random
import sys
from collections import Counter, defaultdict
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple


DEFAULT_DELTA = 0.15
DEFAULT_FLOOR = 1e-9
DEFAULT_EPS_DEN = 1e-12
FLOOR_SWEEP = (1e-9, 1e-3, 1e-2, 0.05, 0.10)
DEFAULT_HORIZONS = (1, 10, 50, 100, 1000)
# Pre-specified geometric midpoint of RQ7 grid {2,4,8,16,32,64,128}; zero peeking.
DEFAULT_RQ7_MIDPOINT_X_THR = 16.0

THRESHOLDS = {
    "mape_ratio_pct": (15.0, 25.0),        # <= 15 PASS, <= 25 PARTIAL
    "log_ratio_rmse": (0.18, 0.30),        # <= 0.18 PASS, <= 0.30 PARTIAL
    "log_ratio_r2": (0.80, 0.60),          # >= 0.80 PASS, >= 0.60 PARTIAL
    "crossover_norm_pct": (10.0, 20.0),    # <= 10 PASS, <= 20 PARTIAL
    "selection_acc_pct": (85.0, 70.0),     # >= 85 PASS, >= 70 PARTIAL
    "mean_regret_pct": (5.0, 12.0),        # <= 5 PASS, <= 12 PARTIAL
}

CONSTANT_UNITS = {
    "c_d_chk": "ns / nonzero_decref (D_nz)",
    "c_d_buf": "ns / purple_enqueue (P_enq)",
    "c_s_chk": "ns / residual_store_barrier ((1-e)*S)",
    "c_s_ins": "ns / witness_insert (I_W)",
    "c_scan_BR": "ns / BR_csr_visit (W_scan_BR = V12+E12)",
    "c_scan_SSCC": "ns / SSCC_csr_visit (W_scan_SSCC = V12+E12+V2b+E2b)",
    "c_maint": "ns / witness_maint_transition (M_W)",
}

SHARED_TIME_ESTIMATOR_SPEC = {
    "formula": {
        "B_hat": "c_d_chk*D_nz + c_d_buf*P_enq + c_scan_BR*W_scan_BR",
        "S_hat": "c_s_chk*(1-e)*S + c_s_ins*I_W + c_maint*M_W + c_scan_SSCC*W_scan_SSCC",
        "winning_rule_clamping_free": {
            "pred_delta_T_ns": "S_hat - B_hat",
            "pred_delta_ms": "(S_hat - B_hat) / 1e6",
            "pred_sscc_wins": "S_hat < B_hat",
            "depends_on_obs_T_BR": False,
        },
        "C_raw": "obs_T_BR_ns - B_hat",
        "C_clamped": "max(0.0, C_raw)",
        "clamped": "C_raw < 0.0",
        "pred_ratio_unclamped": "(obs_T_BR_ns + (S_hat - B_hat)) / obs_T_BR_ns",
        "pred_ratio_consistent": "max(floor, (C_clamped + S_hat) / max(eps_den, C_clamped + B_hat))",
        "pred_ratio_over_obs_t_br": "max(floor, (C_clamped + S_hat) / obs_T_BR_ns)",
        "pred_ratio": "max(floor, (C_clamped + S_hat) / obs_T_BR_ns)  # legacy alias for pred_ratio_over_obs_t_br",
    },
    "default_floor": DEFAULT_FLOOR,
    "default_eps_den": DEFAULT_EPS_DEN,
    "separation_note": (
        "Three distinct quantities are strictly separated: "
        "(a) the clamping-free difference winning rule (pred_delta_ms = (S_hat - B_hat)/1e6, "
        "pred_sscc_wins = S_hat < B_hat), which is independent of obs_T_BR_ns and C_clamped; "
        "(b) the sign-consistent reconstructed clamped ratio pred_ratio_consistent = "
        "max(floor, (C_clamped + S_hat) / max(eps_den, C_clamped + B_hat)), which preserves "
        "(pred_ratio_consistent < 1.0) == (S_hat < B_hat) for all C_clamped >= 0, B_hat > eps_den, "
        "and 0 < floor < 1, and equals pred_ratio_unclamped whenever C_raw >= 0; and "
        "(c) the conditional observed-denominator clamped ratio pred_ratio_over_obs_t_br = "
        "max(floor, (C_clamped + S_hat) / obs_T_BR_ns) (legacy Eq. 8, conditional on observed T_BR), "
        "which can flip sign across 1.0 relative to S_hat < B_hat when C_raw < 0 (e.g., "
        "T_BR=9, B_hat=12, S_hat=10 gives pred_delta=-2 < 0 [SSCC] and pred_ratio_consistent=10/12=0.8333 < 1, "
        "whereas pred_ratio_over_obs_t_br=10/9=1.1111 > 1)."
    ),
    "note": (
        "Because C_base is unobservable directly without stripping all collector "
        "overhead, the evaluator estimates C_raw = T_BR_obs - B_hat and clamps "
        "at 0 to guard physical non-negativity. When C_raw < 0, clamping pushes "
        "pred_ratio upward relative to pred_ratio_unclamped. When S_hat = 0 "
        "(e.g., AcyclicBTree with W_scan_SSCC = 0 and S = 0) and C_raw <= 0, "
        "both clamped ratios hit the positive floor (default 1e-9), dominating "
        "log-RMSE and log-R^2."
    ),
    "c_sensitivity_illustration": {
        "fixed_B_hat": 10.0,
        "fixed_S_hat": 5.0,
        "case_C_0_ratio": (0.0 + 5.0) / (0.0 + 10.0),
        "case_C_90_ratio": (90.0 + 5.0) / (90.0 + 10.0),
        "interpretation": (
            "Identical (alpha, beta) and winner can yield 0.50x (C=0) vs 0.95x "
            "(C=90); ratio accuracy therefore requires an explicit C estimator."
        ),
    },
}


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _json_safe(val: Any) -> Any:
    if isinstance(val, float):
        if math.isinf(val):
            return "inf" if val > 0.0 else "-inf"
        if math.isnan(val):
            return "nan"
        return val
    if isinstance(val, dict):
        return {k: _json_safe(v) for k, v in val.items()}
    if isinstance(val, (list, tuple)):
        return [_json_safe(v) for v in val]
    return val


def classify_zone(alpha: float, beta: float, delta: float = DEFAULT_DELTA) -> Tuple[Optional[float], str]:
    """Mutually-exclusive 3-zone partition using margin m = 1 + alpha - beta."""
    if math.isnan(alpha) or math.isnan(beta):
        return None, "UNDEFINED"
    if math.isinf(alpha) or math.isinf(beta):
        if math.isinf(alpha) and alpha > 0 and not (math.isinf(beta) and beta > 0):
            return math.inf, "ZONE_I_SSCC_MODEL"
        if math.isinf(beta) and beta > 0 and not (math.isinf(alpha) and alpha > 0):
            return -math.inf, "ZONE_III_BR_MODEL"
        return None, "UNDEFINED_BR_ZERO"
    m = 1.0 + alpha - beta
    if m > delta:
        return m, "ZONE_I_SSCC_MODEL"
    if m < -delta:
        return m, "ZONE_III_BR_MODEL"
    return m, "ZONE_II_BOUNDARY"


def predict_components_ns(
    features: Mapping[str, float],
    consts: Mapping[str, float],
    *,
    delta: float = DEFAULT_DELTA,
) -> Dict[str, Any]:
    """Compute unnormalized differential costs B_hat, S_hat, and (alpha, beta, m, zone)."""
    c_d_chk = float(consts["c_d_chk"])
    c_d_buf = float(consts["c_d_buf"])
    c_s_chk = float(consts["c_s_chk"])
    c_s_ins = float(consts["c_s_ins"])
    c_scan_br = float(consts["c_scan_BR"])
    c_scan_sscc = float(consts["c_scan_SSCC"])
    c_maint = float(consts["c_maint"])

    d_nz = float(features["D_nz"])
    p_enq = float(features["P_enq"])
    s_tot = float(features["S"])
    e_dyn = float(features["e"])
    i_w = float(features["I_W"])
    w_br = float(features["W_scan_BR"])
    w_sscc = float(features["W_scan_SSCC"])
    m_w = float(features["M_W"])

    br_mut = c_d_chk * d_nz + c_d_buf * p_enq
    sscc_mut = c_s_chk * (1.0 - e_dyn) * s_tot + c_s_ins * i_w + c_maint * m_w
    br_scan = c_scan_br * w_br
    sscc_scan = c_scan_sscc * w_sscc

    b_hat = br_mut + br_scan
    s_hat = sscc_mut + sscc_scan
    mut_diff = br_mut - sscc_mut
    delta_t = s_hat - b_hat
    diff_b_minus_s = b_hat - s_hat

    if br_scan > 0.0:
        alpha = mut_diff / br_scan
        beta = sscc_scan / br_scan
        margin, zone = classify_zone(alpha, beta, delta)
        norm_defined = True
    elif w_br == 0.0 and w_sscc == 0.0:
        # Double-zero GC limit: decision uses unnormalized B_hat - S_hat = mut_diff.
        alpha = math.inf if mut_diff > 0.0 else (-math.inf if mut_diff < 0.0 else 0.0)
        beta = 0.0
        margin = None
        zone = "ZERO_GC_SSCC_MODEL" if diff_b_minus_s > 0.0 else (
            "ZERO_GC_BR_MODEL" if diff_b_minus_s < 0.0 else "ZERO_GC_TIE"
        )
        norm_defined = False
    else:
        # BR did not scan (or c_scan_BR <= 0) while SSCC scanned: unnormalized form governs.
        alpha = math.inf if mut_diff > 0.0 else (-math.inf if mut_diff < 0.0 else 0.0)
        beta = math.inf if sscc_scan > 0.0 else 0.0
        margin = None
        zone = "BR_NOSCAN_SSCC_MODEL" if diff_b_minus_s > 0.0 else (
            "BR_NOSCAN_BR_MODEL" if diff_b_minus_s < 0.0 else "BR_NOSCAN_TIE"
        )
        norm_defined = False

    return {
        "br_mut_ns": br_mut,
        "sscc_mut_ns": sscc_mut,
        "br_scan_ns": br_scan,
        "sscc_scan_ns": sscc_scan,
        "pred_br_modeled_ns": b_hat,
        "pred_sscc_modeled_ns": s_hat,
        "pred_mut_diff_ns": mut_diff,
        "pred_delta_T_ns": delta_t,
        "pred_B_minus_S_ns": diff_b_minus_s,
        "alpha": alpha,
        "beta": beta,
        "margin_m": margin,
        "zone": zone,
        "normalized_coords_defined": norm_defined,
    }


def r2_score(y_true: Sequence[float], y_pred: Sequence[float]) -> Optional[float]:
    if len(y_true) < 2:
        return None
    mean_y = math.fsum(y_true) / len(y_true)
    ss_tot = math.fsum((y - mean_y) ** 2 for y in y_true)
    if ss_tot <= 0.0:
        return None
    ss_res = math.fsum((y - yp) ** 2 for y, yp in zip(y_true, y_pred))
    return 1.0 - ss_res / ss_tot


def interpolate_crossover(points: Sequence[Tuple[float, float]]) -> Optional[float]:
    """Find x* where ln(ratio) crosses 0 by linear interpolation across sorted sweep points."""
    pts = sorted(points, key=lambda p: p[0])
    for (x0, r0), (x1, r1) in zip(pts, pts[1:]):
        if r0 <= 0.0 or r1 <= 0.0:
            continue
        l0, l1 = math.log(r0), math.log(r1)
        if l0 == 0.0:
            return x0
        if (l0 < 0.0 < l1) or (l1 < 0.0 < l0):
            frac = -l0 / (l1 - l0)
            return x0 + frac * (x1 - x0)
    return None


def ols_slope_intercept(xs: Sequence[float], ys: Sequence[float]) -> Tuple[float, float]:
    n = len(xs)
    mx = math.fsum(xs) / n
    my = math.fsum(ys) / n
    sxx = math.fsum((x - mx) ** 2 for x in xs)
    if sxx <= 0.0:
        raise ValueError("Degenerate zero variance in predictor x")
    sxy = math.fsum((x - mx) * (y - my) for x, y in zip(xs, ys))
    slope = sxy / sxx
    intercept = my - slope * mx
    return slope, intercept


def bootstrap_ols_slope_ci(
    sweep_rows: Sequence[Mapping[str, Any]],
    *,
    seed: int = 20261221,
    resamples: int = 10000,
) -> Dict[str, Any]:
    """Compute reproducible OLS row-bootstrap & (n,deg,k)-cell-bootstrap 95% CIs for c_scan."""
    pts = [(float(r["v"]) + float(r["e"]), float(r["elapsed_ns"])) for r in sweep_rows]
    xs = [p[0] for p in pts]
    ys = [p[1] for p in pts]
    point_est, intercept = ols_slope_intercept(xs, ys)

    rng = random.Random(seed)
    n = len(pts)
    row_slopes: List[float] = []
    for _ in range(resamples):
        idxs = [rng.randrange(n) for _ in range(n)]
        bx = [xs[i] for i in idxs]
        by = [ys[i] for i in idxs]
        mx = math.fsum(bx) / n
        sxx = math.fsum((x - mx) ** 2 for x in bx)
        if sxx <= 0.0:
            continue
        my = math.fsum(by) / n
        sxy = math.fsum((x - mx) * (y - my) for x, y in zip(bx, by))
        row_slopes.append(sxy / sxx)
    row_slopes.sort()
    lo_idx = int(0.025 * (len(row_slopes) - 1))
    hi_idx = int(0.975 * (len(row_slopes) - 1))
    return {
        "point_estimate_ns": point_est,
        "intercept_1d_ns": intercept,
        "ci95_ns": [row_slopes[lo_idx], row_slopes[hi_idx]],
        "n_rows": n,
        "resamples": len(row_slopes),
        "seed": seed,
        "ci_source": "computed_ols_row_bootstrap_10k",
    }


def build_constants_summary(
    calibrated: Mapping[str, Any],
    cal_raw: Optional[Mapping[str, Any]] = None,
) -> Dict[str, Any]:
    """Export all 7 calibrated constants + units + 95% CIs + gamma_c + c_gc0 note."""
    core = calibrated["core_7_constants_ns"]
    stored_cis = calibrated.get("bootstrap_95_ci_ns", {})
    refined = calibrated.get("refined_subconstants_ns", {})
    derived = calibrated.get("derived_ratios", {})

    scan_ci_computed: Dict[str, Dict[str, Any]] = {}
    if cal_raw is not None:
        kernels = cal_raw.get("kernels", {})
        if "cal_05_scan_br" in kernels and "sweep_rows" in kernels["cal_05_scan_br"]:
            scan_ci_computed["c_scan_BR"] = bootstrap_ols_slope_ci(
                kernels["cal_05_scan_br"]["sweep_rows"], seed=20261221
            )
        if "cal_06_scan_sscc" in kernels and "sweep_rows" in kernels["cal_06_scan_sscc"]:
            scan_ci_computed["c_scan_SSCC"] = bootstrap_ols_slope_ci(
                kernels["cal_06_scan_sscc"]["sweep_rows"], seed=20261222
            )

    table: List[Dict[str, Any]] = []
    for name in (
        "c_d_chk",
        "c_d_buf",
        "c_s_chk",
        "c_s_ins",
        "c_scan_BR",
        "c_scan_SSCC",
        "c_maint",
    ):
        val = float(core[name])
        if name in stored_cis:
            ci95 = [float(stored_cis[name][0]), float(stored_cis[name][1])]
            ci_src = "stored_paired_sample_bootstrap_10k"
            note = "Spans zero" if (ci95[0] <= 0.0 <= ci95[1]) else ""
        elif name in scan_ci_computed:
            ci95 = scan_ci_computed[name]["ci95_ns"]
            ci_src = scan_ci_computed[name]["ci_source"]
            diff = abs(scan_ci_computed[name]["point_estimate_ns"] - val)
            note = f"Matches stored OLS slope within {diff:.2e} ns"
        else:
            ci95 = None
            ci_src = "not_available_without_raw_sweep"
            note = "OLS slope over (V,E) sweep; supply results_*.json for row bootstrap CI"
        table.append({
            "parameter": name,
            "value_ns": val,
            "unit": CONSTANT_UNITS[name],
            "ci95_ns": ci95,
            "ci_source": ci_src,
            "note": note,
        })

    br_vef = refined.get("br_scan_vef", {})
    sscc_vef = refined.get("sscc_scan_vef", {})
    fvs_extra = refined.get("sscc_fvs_extra", {})
    return {
        "platform": calibrated.get("platform"),
        "cpu_model": calibrated.get("cpu_model"),
        "calibration_input_file": calibrated.get("calibration_input_file"),
        "calibration_input_sha256": calibrated.get("calibration_input_sha256"),
        "zero_data_leakage_verified": calibrated.get("zero_data_leakage_verified"),
        "constants": table,
        "derived_ratios": {
            "gamma_c": derived.get("gamma_c"),
            "barrier_to_decref_chk_ratio": derived.get("barrier_to_decref_chk_ratio"),
            "ins_to_buf_ratio": derived.get("ins_to_buf_ratio"),
        },
        "c_gc0_separation": {
            "excluded_from_primary_7param": True,
            "cal05_br_3param_ols_c_gc0_ns": br_vef.get("c_gc0_ns"),
            "cal05_br_3param_ols_r2": br_vef.get("r2_vef"),
            "cal05_br_1d_ols_c_gc0_ns": br_vef.get("c_gc0_1d_ns"),
            "cal05_br_1d_ols_r2": br_vef.get("r2_combined"),
            "cal06_sscc_3param_ols_c_gc0_ns": sscc_vef.get("c_gc0_ns"),
            "cal06_sscc_3param_ols_r2": sscc_vef.get("r2_vef"),
            "cal06_sscc_1d_ols_c_gc0_ns": sscc_vef.get("c_gc0_1d_ns"),
            "cal06_sscc_1d_ols_r2": sscc_vef.get("r2_combined"),
            "cal08_br_fixed_c_gc0_ns": refined.get("c_gc0_br_from_cal08"),
            "cal08_br_fixed_r2": refined.get("r2_gc0_br"),
            "cal08_sscc_fixed_c_gc0_ns": refined.get("c_gc0_sscc_from_cal08"),
            "cal08_sscc_fixed_r2": refined.get("r2_gc0_sscc"),
            "explanation": (
                "Large-(V,E) 3-parameter OLS intercepts in cal_05/cal_06 are negative "
                "(extrapolation artifact), whereas dedicated fixed-round cal_08_gc_fixed "
                "measures positive per-round dispatch cost (R^2 >= 0.956). Keep c_gc0*F "
                "strictly separated from the 7-parameter primary model."
            ),
        },
        "refined_vef_and_fvs_diagnostic": {
            "br_c_scan_V_ns": br_vef.get("c_scan_V_ns"),
            "br_c_scan_E_ns": br_vef.get("c_scan_E_ns"),
            "sscc_c_scan_V_ns": sscc_vef.get("c_scan_V_ns"),
            "sscc_c_scan_E_ns": sscc_vef.get("c_scan_E_ns"),
            "sscc_fvs_delta_ns": fvs_extra.get("c_fvs_delta_ns"),
        },
    }


def verify_unit_coeff_counterexamples() -> List[Dict[str, Any]]:
    """Verify Audit p. 8 algebraic counterexamples with all 7 constants = 1.0."""
    unit_consts = {k: 1.0 for k in CONSTANT_UNITS}
    cases = [
        {
            "name": "CE1_refutes_old_Ib_sufficiency",
            "features": {
                "D_nz": 100.0, "P_enq": 10.0, "S": 1000.0, "e": 0.0,
                "I_W": 1.0, "M_W": 1.0, "W_scan_BR": 100.0, "W_scan_SSCC": 50.0,
            },
            "expected": {"alpha": -8.92, "beta": 0.5, "margin_m": -8.42, "zone": "ZONE_III_BR_MODEL"},
            "old_condition_checked": "P_enq/I_W = 10 >= max(1,1) AND beta = 0.5 < 1 - 0.15 = 0.85",
        },
        {
            "name": "CE2_refutes_old_IIIc_sufficiency",
            "features": {
                "D_nz": 90.0, "P_enq": 90.0, "S": 100.0, "e": 0.0,
                "I_W": 1.0, "M_W": 1.0, "W_scan_BR": 100.0, "W_scan_SSCC": 50.0,
            },
            "expected": {"alpha": 0.78, "beta": 0.5, "margin_m": 1.28, "zone": "ZONE_I_SSCC_MODEL"},
            "old_condition_checked": "e = 0 AND D_nz/S = 0.9 < c_s_chk/c_d_chk = 1.0",
        },
    ]
    out: List[Dict[str, Any]] = []
    for c in cases:
        res = predict_components_ns(c["features"], unit_consts, delta=DEFAULT_DELTA)
        exp = c["expected"]
        ok = (
            abs(res["alpha"] - exp["alpha"]) < 1e-12
            and abs(res["beta"] - exp["beta"]) < 1e-12
            and abs(res["margin_m"] - exp["margin_m"]) < 1e-12
            and res["zone"] == exp["zone"]
        )
        if not ok:
            raise AssertionError(f"Counterexample {c['name']} failed: got {res}, expected {exp}")
        out.append({
            "name": c["name"],
            "unit_coefficients": True,
            "features": c["features"],
            "alpha": res["alpha"],
            "beta": res["beta"],
            "margin_m": res["margin_m"],
            "zone": res["zone"],
            "B_hat": res["pred_br_modeled_ns"],
            "S_hat": res["pred_sscc_modeled_ns"],
            "B_minus_S": res["pred_B_minus_S_ns"],
            "old_condition_checked": c["old_condition_checked"],
            "verified": ok,
        })
    return out


def compute_ratio_decomposition(
    t_br: float,
    b_hat: float,
    s_hat: float,
    *,
    floor: float = DEFAULT_FLOOR,
    eps_den: float = DEFAULT_EPS_DEN,
) -> Dict[str, Any]:
    """Separate clamping-free winning rule, sign-consistent ratio, and legacy obs-T_BR ratio.

    All three timing inputs (t_br, b_hat, s_hat) must share the same unit (e.g., ns or ms).
    """
    t_br_f = float(t_br)
    b_hat_f = float(b_hat)
    s_hat_f = float(s_hat)
    if t_br_f <= 0.0:
        raise ValueError(f"t_br must be strictly positive, got {t_br_f}")
    if floor <= 0.0:
        raise ValueError(f"floor must be strictly positive, got {floor}")
    if eps_den <= 0.0:
        raise ValueError(f"eps_den must be strictly positive, got {eps_den}")

    # (a) Clamping-free difference winning rule (independent of t_br and C_clamped).
    pred_delta = s_hat_f - b_hat_f
    pred_sscc_wins = s_hat_f < b_hat_f

    c_raw = t_br_f - b_hat_f
    clamped = c_raw < 0.0
    c_clamped = max(0.0, c_raw)
    pred_ratio_unclamped = (t_br_f + pred_delta) / t_br_f

    # (b) Sign-consistent reconstructed clamped ratio.
    denom_consistent = max(eps_den, c_clamped + b_hat_f)
    pred_ratio_consistent_raw = (c_clamped + s_hat_f) / denom_consistent
    pred_ratio_consistent = max(floor, pred_ratio_consistent_raw)
    floor_hit_consistent = pred_ratio_consistent_raw < floor

    # (c) Conditional observed-denominator clamped ratio (legacy Eq. 8).
    pred_ratio_over_obs_t_br_raw = (c_clamped + s_hat_f) / t_br_f
    pred_ratio_over_obs_t_br = max(floor, pred_ratio_over_obs_t_br_raw)
    floor_hit_over_obs_t_br = pred_ratio_over_obs_t_br_raw < floor

    consistent_matches_rule = (pred_ratio_consistent < 1.0) == pred_sscc_wins
    over_obs_matches_rule = (pred_ratio_over_obs_t_br < 1.0) == pred_sscc_wins

    return {
        "pred_delta": pred_delta,
        "pred_sscc_wins": pred_sscc_wins,
        "c_raw": c_raw,
        "c_clamped": c_clamped,
        "clamped": clamped,
        "pred_ratio_unclamped": pred_ratio_unclamped,
        "denom_consistent": denom_consistent,
        "pred_ratio_consistent_raw": pred_ratio_consistent_raw,
        "pred_ratio_consistent": pred_ratio_consistent,
        "floor_hit_consistent": floor_hit_consistent,
        "pred_ratio_over_obs_t_br_raw": pred_ratio_over_obs_t_br_raw,
        "pred_ratio_over_obs_t_br": pred_ratio_over_obs_t_br,
        "floor_hit_over_obs_t_br": floor_hit_over_obs_t_br,
        "winning_rule_consistent_with_ratio_consistent": consistent_matches_rule,
        "winning_rule_consistent_with_over_obs": over_obs_matches_rule,
        "sign_flip_over_obs_t_br": not over_obs_matches_rule,
    }


def score_tier(
    rows: Sequence[Mapping[str, Any]],
    *,
    tau_frac: float = 0.02,
    floor: float = DEFAULT_FLOOR,
    eps_den: float = DEFAULT_EPS_DEN,
    ratio_mode: str = "over_obs_t_br",
) -> Dict[str, Any]:
    if ratio_mode not in ("over_obs_t_br", "consistent", "constant_1"):
        raise ValueError(f"Unsupported ratio_mode: {ratio_mode!r}")
    if not rows:
        return {"count": 0, "status": "EMPTY"}

    m = len(rows)
    obs_ratios: List[float] = []
    pred_ratios: List[float] = []
    obs_deltas: List[float] = []
    pred_deltas: List[float] = []
    log_obs: List[float] = []
    log_pred: List[float] = []
    ape_ratios: List[float] = []
    ape_deltas: List[float] = []
    delta_excluded_ties = 0

    tp = tn = fp = fn = 0  # positive class = SSCC wins (delta < 0)
    nontie_correct = nontie_total = 0
    regrets: List[float] = []

    for r in rows:
        t_br = float(r["obs_T_BR_ns"])
        t_sscc = float(r["obs_T_SSCC_ns"])
        b_hat = float(r["pred_br_modeled_ns"])
        s_hat = float(r["pred_sscc_modeled_ns"])
        d_pred = float(r.get("pred_delta_T_ns", s_hat - b_hat))
        d_obs = t_sscc - t_br
        r_obs = t_sscc / t_br
        if ratio_mode == "constant_1":
            r_pred = 1.0
        elif ratio_mode == "consistent":
            raw_ratio = r.get("pred_ratio_consistent_raw")
            if raw_ratio is None:
                raw_ratio = compute_ratio_decomposition(
                    t_br, b_hat, s_hat, floor=floor, eps_den=eps_den
                )["pred_ratio_consistent_raw"]
            r_pred = max(floor, float(raw_ratio))
        else:
            raw_ratio = r.get("pred_ratio_over_obs_t_br_raw")
            if raw_ratio is None:
                raw_ratio = r.get("pred_ratio_raw_clamped_C")
            if raw_ratio is None:
                raw_ratio = compute_ratio_decomposition(
                    t_br, b_hat, s_hat, floor=floor, eps_den=eps_den
                )["pred_ratio_over_obs_t_br_raw"]
            r_pred = max(floor, float(raw_ratio))

        obs_ratios.append(r_obs)
        pred_ratios.append(r_pred)
        obs_deltas.append(d_obs)
        pred_deltas.append(d_pred)
        log_obs.append(math.log(r_obs))
        log_pred.append(math.log(r_pred))
        ape_ratios.append(100.0 * abs(r_pred - r_obs) / r_obs)

        if abs(d_obs) >= tau_frac * t_br:
            ape_deltas.append(100.0 * abs(d_pred - d_obs) / abs(d_obs))
        else:
            delta_excluded_ties += 1

        pred_sscc_wins = d_pred < 0.0
        obs_sscc_wins = d_obs < 0.0
        if pred_sscc_wins and obs_sscc_wins:
            tp += 1
        elif not pred_sscc_wins and not obs_sscc_wins:
            tn += 1
        elif pred_sscc_wins and not obs_sscc_wins:
            fp += 1
        else:
            fn += 1

        ci_spans_tie = bool(r.get("obs_ratio_ci_spans_1", False))
        if not ci_spans_tie:
            nontie_total += 1
            if pred_sscc_wins == obs_sscc_wins:
                nontie_correct += 1

        chosen_ns = t_sscc if pred_sscc_wins else t_br
        oracle_ns = min(t_br, t_sscc)
        regrets.append(100.0 * (chosen_ns - oracle_ns) / oracle_ns)

    mape_ratio = math.fsum(ape_ratios) / m
    mape_delta = (math.fsum(ape_deltas) / len(ape_deltas)) if ape_deltas else None
    log_sse = math.fsum((lp - lo) ** 2 for lp, lo in zip(log_pred, log_obs))
    log_rmse = math.sqrt(log_sse / m)
    all_acc = 100.0 * (tp + tn) / m
    nontie_acc = (100.0 * nontie_correct / nontie_total) if nontie_total > 0 else None

    def f1(p_cnt: int, f_pos: int, f_neg: int) -> float:
        denom = 2 * p_cnt + f_pos + f_neg
        return (2.0 * p_cnt / denom) if denom > 0 else 0.0

    macro_f1 = 0.5 * (f1(tp, fp, fn) + f1(tn, fn, fp))

    return {
        "count": m,
        "ratio_mode": ratio_mode,
        "floor_used": floor,
        "mape_ratio_pct": mape_ratio,
        "mape_delta_pct": mape_delta,
        "delta_excluded_near_ties": delta_excluded_ties,
        "r2_delta_linear": r2_score(obs_deltas, pred_deltas),
        "r2_log_ratio": r2_score(log_obs, log_pred),
        "log_sse": log_sse,
        "log_ratio_rmse": log_rmse,
        "multiplicative_rmse_factor": math.exp(log_rmse),
        "selection_accuracy_all_pct": all_acc,
        "selection_accuracy_nontie_pct": nontie_acc,
        "nontie_count": nontie_total,
        "confusion_matrix_sscc_win_pos": {"TP": tp, "TN": tn, "FP": fp, "FN": fn},
        "macro_f1": macro_f1,
        "mean_oracle_regret_pct": math.fsum(regrets) / m,
        "max_oracle_regret_pct": max(regrets),
    }


def grade_metric(val: Optional[float], key: str, higher_is_better: bool) -> str:
    if val is None:
        return "N/A"
    pass_thr, part_thr = THRESHOLDS[key]
    if higher_is_better:
        return "PASS" if val >= pass_thr else ("PARTIAL" if val >= part_thr else "FAIL")
    return "PASS" if val <= pass_thr else ("PARTIAL" if val <= part_thr else "FAIL")


def enrich_record(
    rec: Mapping[str, Any],
    consts: Mapping[str, float],
    *,
    delta: float = DEFAULT_DELTA,
    floor: float = DEFAULT_FLOOR,
    eps_den: float = DEFAULT_EPS_DEN,
) -> Dict[str, Any]:
    feats = rec["features"]
    comp = predict_components_ns(feats, consts, delta=delta)
    t_br = float(rec["obs_T_BR_ns"])
    t_sscc = float(rec["obs_T_SSCC_ns"])
    b_hat = comp["pred_br_modeled_ns"]
    s_hat = comp["pred_sscc_modeled_ns"]
    d_pred = comp["pred_delta_T_ns"]

    decomp = compute_ratio_decomposition(t_br, b_hat, s_hat, floor=floor, eps_den=eps_den)
    c_raw = decomp["c_raw"]
    clamped = decomp["clamped"]
    c_clamped = decomp["c_clamped"]
    pred_ratio_unclamped = decomp["pred_ratio_unclamped"]
    pred_ratio_consistent_raw = decomp["pred_ratio_consistent_raw"]
    pred_ratio_consistent = decomp["pred_ratio_consistent"]
    floor_hit_consistent = decomp["floor_hit_consistent"]
    pred_ratio_over_obs_t_br_raw = decomp["pred_ratio_over_obs_t_br_raw"]
    pred_ratio_over_obs_t_br = decomp["pred_ratio_over_obs_t_br"]
    floor_hit = decomp["floor_hit_over_obs_t_br"]
    # Backward-compatible legacy alias: pred_ratio == pred_ratio_over_obs_t_br.
    pred_ratio_raw_clamped_c = pred_ratio_over_obs_t_br_raw
    pred_ratio = pred_ratio_over_obs_t_br
    obs_ratio = t_sscc / t_br

    obs_sscc_wins = t_sscc < t_br
    # Clamping-free difference winning rule (independent of T_BR and C_clamped).
    pred_sscc_wins = decomp["pred_sscc_wins"]
    chosen_ns = t_sscc if pred_sscc_wins else t_br
    oracle_ns = min(t_br, t_sscc)
    regret_pct = 100.0 * (chosen_ns - oracle_ns) / oracle_ns

    s_val = float(feats["S"])
    x_ratio = (float(feats["D_nz"]) / s_val) if s_val > 0.0 else None
    y_val = rec.get("y_survival_logical")
    if y_val is None and isinstance(feats, dict):
        y_val = feats.get("y_survival_logical")

    log_resid = math.log(pred_ratio) - math.log(obs_ratio)

    return {
        "id": rec["id"],
        "app_stem": rec["app_stem"],
        "tier": rec["tier"],
        "D_nz": float(feats["D_nz"]),
        "P_enq": float(feats["P_enq"]),
        "S": s_val,
        "x_Dnz_over_S": x_ratio,
        "y_survival_logical": float(y_val) if y_val is not None else None,
        "e": float(feats["e"]),
        "e_source": rec.get("e_source", rec.get("diagnostics", {}).get("e_source", "unknown")),
        "inline_fastpaths_exact": bool(
            rec.get("inline_fastpaths_exact", rec.get("diagnostics", {}).get("inline_fastpaths_exact", False))
        ),
        "I_W": float(feats["I_W"]),
        "M_W": float(feats["M_W"]),
        "W_scan_BR": float(feats["W_scan_BR"]),
        "W_scan_SSCC": float(feats["W_scan_SSCC"]),
        "F_BR": feats.get("F_BR"),
        "F_minor": feats.get("F_minor"),
        "F_major": feats.get("F_major"),
        "alpha": comp["alpha"],
        "beta": comp["beta"],
        "delta": delta,
        "margin_m": comp["margin_m"],
        "zone": comp["zone"],
        "normalized_coords_defined": comp["normalized_coords_defined"],
        "obs_T_BR_ns": t_br,
        "obs_T_SSCC_ns": t_sscc,
        "pred_br_modeled_ns": b_hat,
        "pred_sscc_modeled_ns": s_hat,
        "pred_delta_T_ns": d_pred,
        "pred_delta_ms": d_pred / 1e6,
        "pred_sscc_wins": pred_sscc_wins,
        "pred_B_minus_S_ns": comp["pred_B_minus_S_ns"],
        "C_raw_ns": c_raw,
        "C_clamped_ns": c_clamped,
        "clamped": clamped,
        "floor_hit": floor_hit,
        "floor_hit_consistent": floor_hit_consistent,
        "pred_ratio_raw_clamped_C": pred_ratio_raw_clamped_c,
        "pred_ratio_over_obs_t_br_raw": pred_ratio_over_obs_t_br_raw,
        "pred_ratio_over_obs_t_br": pred_ratio_over_obs_t_br,
        "pred_ratio_consistent_raw": pred_ratio_consistent_raw,
        "pred_ratio_consistent": pred_ratio_consistent,
        "pred_ratio_unclamped": pred_ratio_unclamped,
        "pred_ratio": pred_ratio,
        "winning_rule_consistent_with_ratio_consistent": decomp["winning_rule_consistent_with_ratio_consistent"],
        "winning_rule_consistent_with_over_obs": decomp["winning_rule_consistent_with_over_obs"],
        "sign_flip_over_obs_t_br": decomp["sign_flip_over_obs_t_br"],
        "obs_ratio": obs_ratio,
        "obs_ratio_ci95": rec.get("obs_ratio_ci95"),
        "obs_ratio_ci_spans_1": bool(rec.get("obs_ratio_ci_spans_1", False)),
        "ratio_residual": pred_ratio - obs_ratio,
        "log_ratio_residual": log_resid,
        "log_sq_error": log_resid ** 2,
        "ape_ratio_pct": 100.0 * abs(pred_ratio - obs_ratio) / obs_ratio,
        "obs_winner": "SSCC" if obs_sscc_wins else "BR",
        "pred_winner": "SSCC" if pred_sscc_wins else "BR",
        "winner_match": pred_sscc_wins == obs_sscc_wins,
        "regret_pct": regret_pct,
        # Optional measured profiling costs for Phase 7D unseen apps.
        "obs_profile_1d_ns": rec.get("obs_profile_1d_ns"),
        "obs_profile_2d_ns": rec.get("obs_profile_2d_ns"),
        "obs_profile_7param_ns": rec.get("obs_profile_7param_ns"),
        "sweep_id": rec.get("sweep_id"),
        "sweep_param": rec.get("sweep_param"),
    }


def _policy_profile_cost_ns(
    rec: Mapping[str, Any],
    policy: str,
    *,
    fallback_mults: Mapping[str, float],
) -> Tuple[float, str]:
    """Return (profiling_cost_ns, source_tag) for a single config."""
    if policy in ("Always-SSCC", "Always-BR"):
        return 0.0, "zero_by_definition"
    key_map = {
        "1D_x_only": "obs_profile_1d_ns",
        "2D_xy": "obs_profile_2d_ns",
        "7_param_profile": "obs_profile_7param_ns",
    }
    mk = key_map.get(policy)
    if mk and rec.get(mk) is not None:
        return float(rec[mk]), "measured"
    # Transparent illustrative sensitivity assumption when profiling runs were not timed.
    mult = float(fallback_mults.get(policy, 0.0))
    return mult * float(rec["obs_T_BR_ns"]), f"sensitivity_assumption_{mult:g}x_obs_T_BR"


def _evaluate_selector(
    rows: Sequence[Mapping[str, Any]],
    policy: str,
    decide_fn: Any,
    *,
    horizons: Sequence[int],
    fallback_mults: Mapping[str, float],
    unavailable_reason: Optional[str] = None,
) -> Dict[str, Any]:
    if not rows:
        return {"policy": policy, "status": "EMPTY"}
    if unavailable_reason is not None:
        return {"policy": policy, "status": "N/A", "reason": unavailable_reason}

    per_cfg: List[Dict[str, Any]] = []
    by_app: Dict[str, List[Dict[str, Any]]] = defaultdict(list)

    for r in rows:
        choose_sscc = bool(decide_fn(r))
        t_br = float(r["obs_T_BR_ns"])
        t_sscc = float(r["obs_T_SSCC_ns"])
        chosen_ns = t_sscc if choose_sscc else t_br
        oracle_ns = min(t_br, t_sscc)
        obs_sscc = t_sscc < t_br
        correct = choose_sscc == obs_sscc
        ci_spans = bool(r.get("obs_ratio_ci_spans_1", False))
        prof_ns, prof_src = _policy_profile_cost_ns(r, policy, fallback_mults=fallback_mults)
        reg_no_prof = 100.0 * (chosen_ns - oracle_ns) / oracle_ns
        saving_vs_always_sscc = t_sscc - chosen_ns
        saving_vs_always_br = t_br - chosen_ns
        amort_reg: Dict[str, float] = {}
        for k in horizons:
            eff = chosen_ns + prof_ns / float(k)
            amort_reg[str(k)] = 100.0 * (eff - oracle_ns) / oracle_ns

        item = {
            "app_stem": r["app_stem"],
            "correct": 1.0 if correct else 0.0,
            "is_nontie": not ci_spans,
            "chosen_ns": chosen_ns,
            "oracle_ns": oracle_ns,
            "t_br_ns": t_br,
            "t_sscc_ns": t_sscc,
            "prof_ns": prof_ns,
            "prof_src": prof_src,
            "regret_before_prof_pct": reg_no_prof,
            "amort_regret_pct": amort_reg,
            "saving_vs_sscc_ns": saving_vs_always_sscc,
            "saving_vs_br_ns": saving_vs_always_br,
            "choose_sscc": choose_sscc,
            "obs_sscc": obs_sscc,
        }
        per_cfg.append(item)
        by_app[str(r["app_stem"])].append(item)

    def summarize_config_weighted() -> Dict[str, Any]:
        m = len(per_cfg)
        nt = [x for x in per_cfg if x["is_nontie"]]
        prof_srcs = sorted({x["prof_src"] for x in per_cfg})
        # Aggregate break-even K* against Always-SSCC and Always-BR.
        tot_prof = math.fsum(x["prof_ns"] for x in per_cfg)
        tot_save_s = math.fsum(x["saving_vs_sscc_ns"] for x in per_cfg)
        tot_save_b = math.fsum(x["saving_vs_br_ns"] for x in per_cfg)
        k_star_s = (tot_prof / tot_save_s) if tot_save_s > 0.0 else (0.0 if tot_prof == 0.0 else math.inf)
        k_star_b = (tot_prof / tot_save_b) if tot_save_b > 0.0 else (0.0 if tot_prof == 0.0 else math.inf)
        return {
            "n_configs": m,
            "n_nontie_configs": len(nt),
            "acc_all_pct": 100.0 * math.fsum(x["correct"] for x in per_cfg) / m,
            "acc_nontie_pct": (100.0 * math.fsum(x["correct"] for x in nt) / len(nt)) if nt else None,
            "mean_regret_before_prof_pct": math.fsum(x["regret_before_prof_pct"] for x in per_cfg) / m,
            "max_regret_before_prof_pct": max(x["regret_before_prof_pct"] for x in per_cfg),
            "mean_regret_after_prof_pct_by_horizon_K": {
                str(k): math.fsum(x["amort_regret_pct"][str(k)] for x in per_cfg) / m
                for k in horizons
            },
            "profiling_cost_sources": prof_srcs,
            "breakeven_runs_vs_always_sscc": k_star_s,
            "breakeven_runs_vs_always_br": k_star_b,
            "sscc_chosen_count": sum(1 for x in per_cfg if x["choose_sscc"]),
            "br_chosen_count": sum(1 for x in per_cfg if not x["choose_sscc"]),
        }

    def summarize_app_weighted() -> Dict[str, Any]:
        # Mean within each app first, then equal weight across apps.
        app_accs: List[float] = []
        app_nt_accs: List[float] = []
        app_regs: List[float] = []
        app_regs_k: Dict[str, List[float]] = {str(k): [] for k in horizons}
        per_app_detail: Dict[str, Any] = {}
        app_k_stars_s: List[float] = []

        for app, items in sorted(by_app.items()):
            acc_a = 100.0 * math.fsum(x["correct"] for x in items) / len(items)
            nt_a = [x for x in items if x["is_nontie"]]
            nt_acc_a = (100.0 * math.fsum(x["correct"] for x in nt_a) / len(nt_a)) if nt_a else None
            reg_a = math.fsum(x["regret_before_prof_pct"] for x in items) / len(items)
            reg_k_a = {
                str(k): math.fsum(x["amort_regret_pct"][str(k)] for x in items) / len(items)
                for k in horizons
            }
            ap_prof = math.fsum(x["prof_ns"] for x in items)
            ap_save_s = math.fsum(x["saving_vs_sscc_ns"] for x in items)
            ap_k_s = (ap_prof / ap_save_s) if ap_save_s > 0.0 else (0.0 if ap_prof == 0.0 else math.inf)

            app_accs.append(acc_a)
            if nt_acc_a is not None:
                app_nt_accs.append(nt_acc_a)
            app_regs.append(reg_a)
            for k in horizons:
                app_regs_k[str(k)].append(reg_k_a[str(k)])
            app_k_stars_s.append(ap_k_s)
            per_app_detail[app] = {
                "n_configs": len(items),
                "acc_all_pct": acc_a,
                "acc_nontie_pct": nt_acc_a,
                "mean_regret_before_prof_pct": reg_a,
                "mean_regret_after_prof_pct_by_horizon_K": reg_k_a,
                "breakeven_runs_vs_always_sscc": ap_k_s,
            }

        n_apps = len(by_app)
        return {
            "n_apps": n_apps,
            "acc_all_pct": math.fsum(app_accs) / n_apps,
            "acc_nontie_pct": (math.fsum(app_nt_accs) / len(app_nt_accs)) if app_nt_accs else None,
            "mean_regret_before_prof_pct": math.fsum(app_regs) / n_apps,
            "max_app_regret_before_prof_pct": max(app_regs),
            "mean_regret_after_prof_pct_by_horizon_K": {
                str(k): math.fsum(app_regs_k[str(k)]) / n_apps for k in horizons
            },
            "per_app": per_app_detail,
        }

    return {
        "policy": policy,
        "status": "OK",
        "config_weighted": summarize_config_weighted(),
        "app_weighted": summarize_app_weighted(),
    }


def compare_selectors_for_tier(
    rows: Sequence[Mapping[str, Any]],
    *,
    x_threshold: float = DEFAULT_RQ7_MIDPOINT_X_THR,
    xy_rule: Optional[Mapping[str, Any]] = None,
    horizons: Sequence[int] = DEFAULT_HORIZONS,
    fallback_mults: Optional[Mapping[str, float]] = None,
) -> Dict[str, Any]:
    """Compare Always-SSCC, Always-BR, 1D x-only, 2D (x,y), and 7-param profile model."""
    if fallback_mults is None:
        fallback_mults = {
            "1D_x_only": 1.0,
            "2D_xy": 1.0,
            "7_param_profile": 2.0,
        }

    def decide_1d_x(r: Mapping[str, Any]) -> bool:
        x = r.get("x_Dnz_over_S")
        # S == 0 (pure acyclic zero-store, e.g. AcyclicBTree): x = +inf -> SSCC.
        if x is None:
            return True
        return float(x) >= x_threshold

    has_y = bool(rows) and all(r.get("y_survival_logical") is not None for r in rows)
    xy_unavail: Optional[str] = None
    decide_2d = lambda _r: True  # noqa: E731
    if not has_y:
        xy_unavail = (
            "requires logical-ID survival y (RQ7 2D protocol); not present in "
            "Phase 6D records (GC scan survival rates must not substitute for y)"
        )
    elif xy_rule is None:
        xy_unavail = "no frozen 2D (x,y) rule supplied via --xy-rule-json"
    else:
        # Expected frozen rule schema:
        # {"type": "linear", "c0": ..., "cx": ..., "cy": ...} -> SSCC iff c0 + cx*log2(x) + cy*y >= 0
        # or {"type": "box", "x_min": ..., "y_max": ...} -> SSCC iff x >= x_min and y <= y_max
        rtype = str(xy_rule.get("type", "linear"))
        if rtype == "box":
            x_min = float(xy_rule["x_min"])
            y_max = float(xy_rule["y_max"])
            decide_2d = lambda r: (  # noqa: E731
                (r.get("x_Dnz_over_S") is None or float(r["x_Dnz_over_S"]) >= x_min)
                and float(r["y_survival_logical"]) <= y_max
            )
        else:
            c0 = float(xy_rule["c0"])
            cx = float(xy_rule["cx"])
            cy = float(xy_rule["cy"])
            decide_2d = lambda r: (  # noqa: E731
                True if r.get("x_Dnz_over_S") is None
                else (c0 + cx * math.log2(max(1e-9, float(r["x_Dnz_over_S"]))) + cy * float(r["y_survival_logical"])) >= 0.0
            )

    policies = {
        "Always-SSCC": _evaluate_selector(
            rows, "Always-SSCC", lambda _r: True,
            horizons=horizons, fallback_mults=fallback_mults,
        ),
        "Always-BR": _evaluate_selector(
            rows, "Always-BR", lambda _r: False,
            horizons=horizons, fallback_mults=fallback_mults,
        ),
        "1D_x_only": _evaluate_selector(
            rows, "1D_x_only", decide_1d_x,
            horizons=horizons, fallback_mults=fallback_mults,
        ),
        "2D_xy": _evaluate_selector(
            rows, "2D_xy", decide_2d,
            horizons=horizons, fallback_mults=fallback_mults,
            unavailable_reason=xy_unavail,
        ),
        "7_param_profile": _evaluate_selector(
            rows, "7_param_profile", lambda r: float(r["pred_delta_T_ns"]) < 0.0,
            horizons=horizons, fallback_mults=fallback_mults,
        ),
    }

    # Also compute a conservative 4x profiling-cost sensitivity check for 7-param.
    sens_4x = _evaluate_selector(
        rows, "7_param_profile", lambda r: float(r["pred_delta_T_ns"]) < 0.0,
        horizons=horizons, fallback_mults={**fallback_mults, "7_param_profile": 4.0},
    )
    policies["7_param_profile_sens_4x_prof"] = sens_4x

    return {
        "x_threshold_frozen": x_threshold,
        "x_threshold_note": (
            f"Pre-specified RQ7 grid geometric midpoint ({DEFAULT_RQ7_MIDPOINT_X_THR:g}) "
            "unless overridden via --x-threshold; S=0 treated as x=+inf -> SSCC."
        ),
        "xy_rule_supplied": xy_rule is not None,
        "has_logical_id_y": has_y,
        "profiling_cost_fallback_mults_of_obs_T_BR": dict(fallback_mults),
        "horizons_K": list(horizons),
        "policies": policies,
    }


def analyze_platform(
    platform_label: str,
    calibrated: Mapping[str, Any],
    raw_records: Sequence[Mapping[str, Any]],
    *,
    historical_payload: Optional[Mapping[str, Any]] = None,
    delta: float = DEFAULT_DELTA,
    x_threshold: float = DEFAULT_RQ7_MIDPOINT_X_THR,
    xy_rule: Optional[Mapping[str, Any]] = None,
    horizons: Sequence[int] = DEFAULT_HORIZONS,
) -> Dict[str, Any]:
    consts = calibrated["core_7_constants_ns"]
    enriched = [enrich_record(r, consts, delta=delta, floor=DEFAULT_FLOOR) for r in raw_records]

    # Verify exact recomputation against historical JSON when provided.
    recomp_max_abs_err = 0.0
    if historical_payload is not None:
        hist_recs = historical_payload["enriched_records"]
        if len(hist_recs) != len(enriched):
            raise ValueError(f"Record count mismatch: {len(hist_recs)} vs {len(enriched)}")
        for h, e in zip(hist_recs, enriched):
            for hk, ek in (
                ("pred_br_modeled_ns", "pred_br_modeled_ns"),
                ("pred_sscc_modeled_ns", "pred_sscc_modeled_ns"),
                ("pred_t_mut_base_raw_ns", "C_raw_ns"),
                ("pred_ratio_unclamped", "pred_ratio_unclamped"),
                ("pred_ratio", "pred_ratio"),
                ("alpha", "alpha"),
                ("beta", "beta"),
            ):
                hv = float(h[hk])
                ev = float(e[ek])
                denom = max(1.0, abs(hv))
                rel = abs(hv - ev) / denom
                recomp_max_abs_err = max(recomp_max_abs_err, rel)
                if rel > 1e-9:
                    raise AssertionError(
                        f"Recomputation mismatch on {h['id']}.{hk}: hist={hv} vs new={ev} (rel={rel})"
                    )

    by_tier: Dict[str, List[Dict[str, Any]]] = {
        "HELD_OUT_BLIND": [],
        "EXTERNAL_REMAINING": [],
        "ALL_EXTERNAL": [],
        "SEEN_DIAGNOSTIC": [],
    }
    for item in enriched:
        t = item["tier"]
        by_tier[t].append(item)
        if t in ("HELD_OUT_BLIND", "EXTERNAL_REMAINING"):
            by_tier["ALL_EXTERNAL"].append(item)

    tier_scores = {t: score_tier(rs, floor=DEFAULT_FLOOR, ratio_mode="over_obs_t_br") for t, rs in by_tier.items()}
    tier_ratio_estimator_comparison = {
        t: {
            "over_obs_t_br": score_tier(rs, floor=DEFAULT_FLOOR, ratio_mode="over_obs_t_br"),
            "consistent": score_tier(rs, floor=DEFAULT_FLOOR, ratio_mode="consistent"),
            "constant_1": score_tier(rs, floor=DEFAULT_FLOOR, ratio_mode="constant_1"),
        }
        for t, rs in by_tier.items()
    }

    # HELD_OUT_BLIND log-SSE breakdown.
    hb_rows = by_tier["HELD_OUT_BLIND"]
    hb_sse = math.fsum(r["log_sq_error"] for r in hb_rows)
    hb_breakdown = [
        {
            "id": r["id"],
            "app_stem": r["app_stem"],
            "obs_ratio": r["obs_ratio"],
            "pred_ratio": r["pred_ratio"],
            "clamped": r["clamped"],
            "C_raw_ms": r["C_raw_ns"] / 1e6,
            "log_ratio_residual": r["log_ratio_residual"],
            "log_sq_error": r["log_sq_error"],
            "pct_of_tier_log_sse": (100.0 * r["log_sq_error"] / hb_sse) if hb_sse > 0.0 else 0.0,
        }
        for r in hb_rows
    ]

    # Clamping diagnostics across all tiers.
    clamped_records: List[Dict[str, Any]] = []
    for r in enriched:
        if r["clamped"]:
            tier_sse = tier_scores[r["tier"]].get("log_sse", 0.0)
            clamped_records.append({
                "id": r["id"],
                "tier": r["tier"],
                "obs_T_BR_ms": r["obs_T_BR_ns"] / 1e6,
                "pred_br_modeled_ms": r["pred_br_modeled_ns"] / 1e6,
                "br_overprediction_ms": (r["pred_br_modeled_ns"] - r["obs_T_BR_ns"]) / 1e6,
                "C_raw_ms": r["C_raw_ns"] / 1e6,
                "pred_sscc_modeled_ms": r["pred_sscc_modeled_ns"] / 1e6,
                "obs_ratio": r["obs_ratio"],
                "pred_ratio_clamped": r["pred_ratio"],
                "pred_ratio_over_obs_t_br": r["pred_ratio_over_obs_t_br"],
                "pred_ratio_consistent": r["pred_ratio_consistent"],
                "pred_ratio_unclamped": r["pred_ratio_unclamped"],
                "pred_sscc_wins": r["pred_sscc_wins"],
                "sign_flip_over_obs_t_br": r["sign_flip_over_obs_t_br"],
                "floor_hit": r["floor_hit"],
                "floor_hit_consistent": r["floor_hit_consistent"],
                "log_sq_error": r["log_sq_error"],
                "pct_of_tier_log_sse": (100.0 * r["log_sq_error"] / tier_sse) if tier_sse > 0.0 else 0.0,
            })

    # Specific mst(128) root-cause summary.
    mst128 = next((r for r in hb_rows if "mst(num_verts=128" in r["id"]), None)
    mst128_summary = None
    if mst128 is not None:
        mst128_summary = {
            "id": mst128["id"],
            "clamped": mst128["clamped"],
            "obs_T_BR_ms": mst128["obs_T_BR_ns"] / 1e6,
            "pred_br_modeled_ms": mst128["pred_br_modeled_ns"] / 1e6,
            "pred_sscc_modeled_ms": mst128["pred_sscc_modeled_ns"] / 1e6,
            "C_raw_ms": mst128["C_raw_ns"] / 1e6,
            "pred_ratio_clamped": mst128["pred_ratio"],
            "pred_ratio_over_obs_t_br": mst128["pred_ratio_over_obs_t_br"],
            "pred_ratio_consistent": mst128["pred_ratio_consistent"],
            "pred_ratio_unclamped": mst128["pred_ratio_unclamped"],
            "pred_sscc_wins": mst128["pred_sscc_wins"],
            "sign_flip_over_obs_t_br": mst128["sign_flip_over_obs_t_br"],
            "obs_ratio": mst128["obs_ratio"],
            "pct_of_held_out_log_sse": (100.0 * mst128["log_sq_error"] / hb_sse) if hb_sse > 0.0 else 0.0,
        }

    # Positive-floor sensitivity sweep on SEEN_DIAGNOSTIC + excl zero-GC.
    sd_rows = by_tier["SEEN_DIAGNOSTIC"]
    floor_sens: List[Dict[str, Any]] = []
    if sd_rows:
        for fl in FLOOR_SWEEP:
            sc = score_tier(sd_rows, floor=fl)
            floor_sens.append({
                "floor": fl,
                "count": sc["count"],
                "mape_ratio_pct": sc["mape_ratio_pct"],
                "log_ratio_rmse": sc["log_ratio_rmse"],
                "r2_log_ratio": sc["r2_log_ratio"],
            })
    sd_excl_zero = [r for r in sd_rows if r["W_scan_SSCC"] > 0.0]
    sd_excl_score = score_tier(sd_excl_zero, floor=DEFAULT_FLOOR)

    # Crossover report with explicit <= 10% gate & N/A reason.
    sweeps: Dict[str, List[Tuple[float, float, float]]] = defaultdict(list)
    for r in enriched:
        if r.get("sweep_id") is not None and r.get("sweep_param") is not None:
            sweeps[str(r["sweep_id"])].append((float(r["sweep_param"]), r["obs_ratio"], r["pred_ratio"]))
    crossover_reports: List[Dict[str, Any]] = []
    for sid, pts in sorted(sweeps.items()):
        xs = [p[0] for p in pts]
        span = max(xs) - min(xs)
        obs_x = interpolate_crossover([(p[0], p[1]) for p in pts])
        pred_x = interpolate_crossover([(p[0], p[2]) for p in pts])
        err_abs = abs(pred_x - obs_x) if (obs_x is not None and pred_x is not None) else None
        err_norm = (100.0 * err_abs / span) if (err_abs is not None and span > 0.0) else None
        if obs_x is None and pred_x is None:
            note = "N/A — no sign change (neither observed nor predicted crosses 1.0x)"
            gate = "N/A"
        elif obs_x is None:
            note = "N/A — no observed sign change across sweep"
            gate = "N/A"
        elif pred_x is None:
            note = "FAIL — observed crosses 1.0x but predicted has no sign change"
            gate = "FAIL"
        else:
            note = ""
            gate = grade_metric(err_norm, "crossover_norm_pct", False)
        crossover_reports.append({
            "sweep_id": sid,
            "n_points": len(pts),
            "param_range": [min(xs), max(xs)],
            "obs_crossover": obs_x,
            "pred_crossover": pred_x,
            "abs_error": err_abs,
            "norm_error_pct": err_norm,
            "gate_le_10_pct": gate,
            "note": note,
        })

    # Instrumentation / fallback impact scope.
    e_src_counts = Counter(r["e_source"] for r in enriched)
    inexact_cnt = sum(1 for r in enriched if not r["inline_fastpaths_exact"])
    hash_checks = historical_payload.get("hash_checks", []) if historical_payload else []
    inst_scope = {
        "total_records": len(enriched),
        "inline_fastpaths_all_exact": inexact_cnt == 0,
        "inline_fastpaths_inexact_count": inexact_cnt,
        "inline_fastpaths_inexact_fraction": inexact_cnt / len(enriched) if enriched else 0.0,
        "e_source_counts": dict(e_src_counts),
        "manifest_hash_checks_passed": sum(1 for h in hash_checks if h.get("ok")),
        "manifest_hash_checks_total": len(hash_checks),
        "phase6d_checkpoint_scope": (
            "PHASE6D_CHECKPOINT=PASS certifies manifest SHA-256 lock integrity "
            "(24/24 files) only, NOT passage of the six scientific accuracy gates."
        ),
        "impact_disclosure": (
            "Because inline_fastpaths_all_exact=False, runtime counters capture "
            "slow-path calls only when inline ARC fast-path counting is disabled, "
            "and e_source='static_fallback' substitutes static site-elision fractions "
            "for dynamic execution-weighted e_dyn. On workloads with hot loops "
            "whose dynamic elision differs from static site counts, alpha (and "
            "thus S_hat and C_raw) carries unquantified substitution bias."
        ),
    }

    # Selector comparisons (app-weighted + config-weighted, before & after profiling cost).
    selector_comparisons = {
        t: compare_selectors_for_tier(
            by_tier[t], x_threshold=x_threshold, xy_rule=xy_rule, horizons=horizons
        )
        for t in ("HELD_OUT_BLIND", "EXTERNAL_REMAINING", "ALL_EXTERNAL", "SEEN_DIAGNOSTIC")
    }

    primary = tier_scores["HELD_OUT_BLIND"]
    primary_grades = {}
    if primary.get("count", 0) > 0:
        primary_grades = {
            "mape_ratio_pct": grade_metric(primary.get("mape_ratio_pct"), "mape_ratio_pct", False),
            "log_ratio_rmse": grade_metric(primary.get("log_ratio_rmse"), "log_ratio_rmse", False),
            "log_ratio_r2": grade_metric(primary.get("r2_log_ratio"), "log_ratio_r2", True),
            "crossover_norm_pct": (
                crossover_reports[0]["gate_le_10_pct"] if len(crossover_reports) == 1 else "SEE_CROSSOVER_REPORTS"
            ),
            "selection_acc_nontie_pct": grade_metric(
                primary.get("selection_accuracy_nontie_pct"), "selection_acc_pct", True
            ),
            "mean_regret_pct": grade_metric(primary.get("mean_oracle_regret_pct"), "mean_regret_pct", False),
        }

    # Clean per-config table (dropping internal-only helper keys).
    per_cfg_cols = (
        "id", "app_stem", "tier", "D_nz", "P_enq", "S", "x_Dnz_over_S", "y_survival_logical",
        "e", "e_source", "inline_fastpaths_exact", "I_W", "M_W", "W_scan_BR", "W_scan_SSCC",
        "alpha", "beta", "delta", "margin_m", "zone", "normalized_coords_defined",
        "obs_T_BR_ns", "obs_T_SSCC_ns", "pred_br_modeled_ns", "pred_sscc_modeled_ns",
        "pred_delta_T_ns", "pred_delta_ms", "pred_sscc_wins", "pred_B_minus_S_ns",
        "C_raw_ns", "C_clamped_ns", "clamped",
        "floor_hit", "floor_hit_consistent", "obs_ratio", "obs_ratio_ci95", "obs_ratio_ci_spans_1",
        "pred_ratio", "pred_ratio_over_obs_t_br", "pred_ratio_consistent",
        "pred_ratio_unclamped", "winning_rule_consistent_with_ratio_consistent",
        "winning_rule_consistent_with_over_obs", "sign_flip_over_obs_t_br",
        "ratio_residual", "log_ratio_residual",
        "log_sq_error", "ape_ratio_pct", "obs_winner", "pred_winner", "winner_match", "regret_pct",
    )
    per_config_table = [{k: r[k] for k in per_cfg_cols} for r in enriched]

    return {
        "platform": platform_label,
        "recomputation_max_rel_err_vs_historical": recomp_max_abs_err if historical_payload is not None else None,
        "instrumentation_and_fallback_scope": inst_scope,
        "tier_scores_historical_floor_1e9": tier_scores,
        "tier_ratio_estimator_comparison": tier_ratio_estimator_comparison,
        "primary_blind_grades": primary_grades,
        "held_out_log_sse_breakdown": hb_breakdown,
        "clamping_diagnostics": {
            "clamped_count": len(clamped_records),
            "total_records": len(enriched),
            "mst_128_root_cause": mst128_summary,
            "clamped_records": clamped_records,
        },
        "seen_diagnostic_floor_sensitivity": {
            "zero_gc_records_in_seen_diagnostic": [r["id"] for r in sd_rows if r["W_scan_SSCC"] == 0.0],
            "sweep": floor_sens,
            "excl_zero_gc": sd_excl_score,
        },
        "crossover_reports": crossover_reports,
        "selector_comparisons": selector_comparisons,
        "per_config_table": per_config_table,
    }


def _load_optional_json(path: Optional[Path]) -> Optional[Dict[str, Any]]:
    if path is None:
        return None
    return json.loads(path.read_text(encoding="utf-8"))


def run_audit_existing(args: argparse.Namespace) -> Dict[str, Any]:
    win_blind = json.loads(args.win_blind.read_text(encoding="utf-8"))
    lin_blind = json.loads(args.linux_blind.read_text(encoding="utf-8"))
    win_cal = json.loads(args.win_cal.read_text(encoding="utf-8"))
    lin_cal = json.loads(args.linux_cal.read_text(encoding="utf-8"))
    win_cal_raw = _load_optional_json(args.win_cal_raw)
    lin_cal_raw = _load_optional_json(args.linux_cal_raw)
    xy_rule = _load_optional_json(args.xy_rule_json)

    win_res = analyze_platform(
        win_blind["platform"], win_cal, win_blind["enriched_records"],
        historical_payload=win_blind, delta=args.delta,
        x_threshold=args.x_threshold, xy_rule=xy_rule,
    )
    lin_res = analyze_platform(
        lin_blind["platform"], lin_cal, lin_blind["enriched_records"],
        historical_payload=lin_blind, delta=args.delta,
        x_threshold=args.x_threshold, xy_rule=xy_rule,
    )

    return _json_safe({
        "schema_version": "phase7d_cost_model_transparency_v1",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "mode": "audit_existing_phase6d_readonly",
        "inputs": {
            "win_blind": {"path": str(args.win_blind), "sha256": sha256_file(args.win_blind)},
            "linux_blind": {"path": str(args.linux_blind), "sha256": sha256_file(args.linux_blind)},
            "win_cal": {"path": str(args.win_cal), "sha256": sha256_file(args.win_cal)},
            "linux_cal": {"path": str(args.linux_cal), "sha256": sha256_file(args.linux_cal)},
            "win_cal_raw": (
                {"path": str(args.win_cal_raw), "sha256": sha256_file(args.win_cal_raw)}
                if args.win_cal_raw else None
            ),
            "linux_cal_raw": (
                {"path": str(args.linux_cal_raw), "sha256": sha256_file(args.linux_cal_raw)}
                if args.linux_cal_raw else None
            ),
        },
        "historical_phase6d_baseline_verbatim": {
            "windows_held_out_blind": {
                "mape_ratio_pct": win_blind["tier_scores"]["HELD_OUT_BLIND"]["mape_ratio_pct"],
                "log_ratio_rmse": win_blind["tier_scores"]["HELD_OUT_BLIND"]["log_ratio_rmse"],
                "r2_log_ratio": win_blind["tier_scores"]["HELD_OUT_BLIND"]["r2_log_ratio"],
                "macro_f1": win_blind["tier_scores"]["HELD_OUT_BLIND"]["macro_f1"],
                "mean_oracle_regret_pct": win_blind["tier_scores"]["HELD_OUT_BLIND"]["mean_oracle_regret_pct"],
                "always_sscc_regret_pct": win_res["selector_comparisons"]["HELD_OUT_BLIND"]["policies"]["Always-SSCC"]["config_weighted"]["mean_regret_before_prof_pct"],
                "grades": win_blind["primary_blind_grades"],
            },
            "linux_held_out_blind": {
                "mape_ratio_pct": lin_blind["tier_scores"]["HELD_OUT_BLIND"]["mape_ratio_pct"],
                "log_ratio_rmse": lin_blind["tier_scores"]["HELD_OUT_BLIND"]["log_ratio_rmse"],
                "r2_log_ratio": lin_blind["tier_scores"]["HELD_OUT_BLIND"]["r2_log_ratio"],
                "macro_f1": lin_blind["tier_scores"]["HELD_OUT_BLIND"]["macro_f1"],
                "mean_oracle_regret_pct": lin_blind["tier_scores"]["HELD_OUT_BLIND"]["mean_oracle_regret_pct"],
                "always_sscc_regret_pct": lin_res["selector_comparisons"]["HELD_OUT_BLIND"]["policies"]["Always-SSCC"]["config_weighted"]["mean_regret_before_prof_pct"],
                "grades": lin_blind["primary_blind_grades"],
            },
            "preservation_note": (
                "Phase 6D historical held-out blind-test results are preserved verbatim "
                "and never overwritten or re-tuned."
            ),
        },
        "shared_time_estimator": SHARED_TIME_ESTIMATOR_SPEC,
        "math_verification": {
            "delta_default": args.delta,
            "eq4_pass_factor_bounds": {
                "identical_round_survival_ell": [1.0, 1.5],
                "divergent_rounds_or_schedules": [0.5, 3.0],
                "sscc_zero_scan_handled_separately": True,
            },
            "unit_coeff_counterexamples": verify_unit_coeff_counterexamples(),
            "phase5b_table3_087x_baseline_note": (
                "In Table 3 (tab:phase-map-struct), CyclicMixed (fvs_cpl) = 0.87x is "
                "fvs_coupled / br_adaptive (174.98 / 201.52 = 0.868x geomean, Phase 5B "
                "schedule ablation), NOT fvs_coupled / base_coupled (which is 1.244x "
                "[1.198, 1.308] geomean, 174.98 / 140.66; medians in Table 6 give "
                "139.02 / 114.66 = 1.213x)."
            ),
        },
        "calibrated_constants_dual_platform": {
            "win_raptorlake": build_constants_summary(win_cal, win_cal_raw),
            "linux_xeon8470q": build_constants_summary(lin_cal, lin_cal_raw),
        },
        "platforms": {
            "win_raptorlake": win_res,
            "linux_xeon8470q": lin_res,
        },
    })


def run_evaluate_observations(args: argparse.Namespace) -> Dict[str, Any]:
    manifest = json.loads(args.manifest.read_text(encoding="utf-8"))
    calibrated = json.loads(args.calibrated.read_text(encoding="utf-8"))
    obs_payload = json.loads(args.observations.read_text(encoding="utf-8"))
    cal_raw = _load_optional_json(args.cal_raw)
    xy_rule = _load_optional_json(args.xy_rule_json)
    if not calibrated.get("zero_data_leakage_verified", False):
        raise ValueError("Calibrated constants missing zero_data_leakage_verified == true")

    plat = str(calibrated.get("platform", "unknown"))
    res = analyze_platform(
        plat, calibrated, obs_payload["records"],
        historical_payload=None, delta=args.delta,
        x_threshold=args.x_threshold, xy_rule=xy_rule,
    )
    return _json_safe({
        "schema_version": "phase7d_cost_model_eval_v1",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "mode": "evaluate_observations",
        "manifest_sha256": sha256_file(args.manifest),
        "calibration_sha256": calibrated.get("calibration_input_sha256"),
        "manifest_schema": manifest.get("schema_version"),
        "shared_time_estimator": SHARED_TIME_ESTIMATOR_SPEC,
        "math_verification": {
            "delta_default": args.delta,
            "unit_coeff_counterexamples": verify_unit_coeff_counterexamples(),
        },
        "calibrated_constants": build_constants_summary(calibrated, cal_raw),
        "result": res,
    })


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--audit-existing", action="store_true", help="Read-only upgrade of Phase 6D blind-test JSONs")
    ap.add_argument("--win-blind", type=Path, default=None)
    ap.add_argument("--linux-blind", type=Path, default=None)
    ap.add_argument("--win-cal", type=Path, default=None)
    ap.add_argument("--linux-cal", type=Path, default=None)
    ap.add_argument("--win-cal-raw", type=Path, default=None)
    ap.add_argument("--linux-cal-raw", type=Path, default=None)
    ap.add_argument("--manifest", type=Path, default=None)
    ap.add_argument("--calibrated", type=Path, default=None)
    ap.add_argument("--observations", type=Path, default=None)
    ap.add_argument("--cal-raw", type=Path, default=None)
    ap.add_argument("--delta", type=float, default=DEFAULT_DELTA)
    ap.add_argument("--x-threshold", type=float, default=DEFAULT_RQ7_MIDPOINT_X_THR)
    ap.add_argument("--xy-rule-json", type=Path, default=None)
    ap.add_argument("--output", type=Path, required=True)
    args = ap.parse_args(argv)

    if args.audit_existing:
        for req in ("win_blind", "linux_blind", "win_cal", "linux_cal"):
            if getattr(args, req) is None:
                ap.error(f"--audit-existing requires --{req.replace('_', '-')}")
        payload = run_audit_existing(args)
    else:
        for req in ("manifest", "calibrated", "observations"):
            if getattr(args, req) is None:
                ap.error(f"standard mode requires --{req}")
        payload = run_evaluate_observations(args)

    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"Wrote transparent cost-model evaluation: {args.output}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
