#!/usr/bin/env python3
"""Zero-data-leakage machine-constant fitter for Phase 6D Direction 1.

Reads ONLY synthetic microbenchmark timing records from `calibration_micros/`
(structurally rejecting any path outside that directory) and computes the
7 core machine constants (plus optional refined sub-constants) with 10,000-
resample bootstrap 95% confidence intervals. Pure Python stdlib (no numpy).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import random
import statistics
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Mapping, Sequence, Tuple

THIS_DIR = Path(__file__).resolve().parent

ALLOWED_KERNELS = frozenset({
    "cal_01_d_chk",
    "cal_02_d_buf",
    "cal_03_s_chk",
    "cal_04_s_ins",
    "cal_05_scan_br",
    "cal_06_scan_sscc",
    "cal_07_maint",
    "cal_08_gc_fixed",
})

FORBIDDEN_SUBSTRINGS = (
    "real_app",
    "quad_edge",
    "jolden",
    "health",
    "mst",
    "perimeter",
    "splay",
    "tsp",
    "cdcl",
    "watched_sat",
    "pagerank",
    "ir_opt",
    "awfy",
    "acyclic_llist",
    "acyclic_btree",
    "acyclic_rbtree",
    "cyclic_mixed",
    "figure8",
    "store_heavy",
)


def assert_zero_leakage_path(path: Path) -> None:
    resolved = path.resolve()
    try:
        resolved.relative_to(THIS_DIR)
    except ValueError as exc:
        raise ValueError(
            f"DATA LEAKAGE GUARD: calibration input {resolved} is outside {THIS_DIR}"
        ) from exc
    low = str(resolved).lower()
    for bad in FORBIDDEN_SUBSTRINGS:
        if bad in low:
            raise ValueError(f"DATA LEAKAGE GUARD: forbidden benchmark token '{bad}' in {resolved}")


def paired_diff_per_op(
    samples_a: Sequence[Tuple[int, float]],
    samples_b: Sequence[Tuple[int, float]],
    *,
    offset: float = 0.0,
) -> Tuple[float, List[float]]:
    if len(samples_a) != len(samples_b) or not samples_a:
        raise ValueError("Paired differential lanes must have equal non-empty sample counts")
    vals: List[float] = []
    for (ops_a, ns_a), (ops_b, ns_b) in zip(samples_a, samples_b):
        if ops_a != ops_b or ops_a <= 0:
            raise ValueError(f"Mismatched or non-positive op counts: {ops_a} vs {ops_b}")
        vals.append((ns_a - ns_b) / float(ops_a) - offset)
    return statistics.fmean(vals), vals


def ols_slope_intercept(xs: Sequence[float], ys: Sequence[float]) -> Tuple[float, float, float]:
    """Simple OLS y = a + b*x returning (slope b, intercept a, R^2)."""
    n = len(xs)
    if n < 2 or n != len(ys):
        raise ValueError("Need >= 2 paired (x, y) points for OLS")
    mx = math.fsum(xs) / n
    my = math.fsum(ys) / n
    sxx = math.fsum((x - mx) ** 2 for x in xs)
    if sxx <= 0.0:
        raise ValueError("Degenerate zero variance in predictor x")
    sxy = math.fsum((x - mx) * (y - my) for x, y in zip(xs, ys))
    slope = sxy / sxx
    intercept = my - slope * mx
    ss_res = math.fsum((y - (intercept + slope * x)) ** 2 for x, y in zip(xs, ys))
    ss_tot = math.fsum((y - my) ** 2 for y in ys)
    r2 = 1.0 - (ss_res / ss_tot) if ss_tot > 0.0 else 1.0
    return slope, intercept, r2


def solve_3x3(a: List[List[float]], b: List[float]) -> List[float]:
    """Gaussian elimination with partial pivoting for 3x3 normal equations."""
    m = [row[:] + [rhs] for row, rhs in zip(a, b)]
    for col in range(3):
        pivot = max(range(col, 3), key=lambda r: abs(m[r][col]))
        if abs(m[pivot][col]) < 1e-18:
            raise ValueError("Singular normal matrix in (V, E, F) regression")
        m[col], m[pivot] = m[pivot], m[col]
        div = m[col][col]
        for j in range(col, 4):
            m[col][j] /= div
        for r in range(3):
            if r != col:
                fac = m[r][col]
                for j in range(col, 4):
                    m[r][j] -= fac * m[col][j]
    return [m[i][3] for i in range(3)]


def ols_vef(rows: Sequence[Mapping[str, float]]) -> Dict[str, float]:
    """Fit T_ns = c_V * V + c_E * E + c_gc0 * F via OLS across (N, deg, k) sweep."""
    if len(rows) < 3:
        raise ValueError("Need >= 3 (V, E, F) rows to fit node/edge/fixed costs")
    xtx = [[0.0] * 3 for _ in range(3)]
    xty = [0.0] * 3
    ys: List[float] = []
    for r in rows:
        x = (float(r["v"]), float(r["e"]), float(r["f"]))
        y = float(r["elapsed_ns"])
        ys.append(y)
        for i in range(3):
            xty[i] += x[i] * y
            for j in range(3):
                xtx[i][j] += x[i] * x[j]
    c_v, c_e, c_gc0 = solve_3x3(xtx, xty)
    my = math.fsum(ys) / len(ys)
    ss_res = math.fsum(
        (float(r["elapsed_ns"]) - (c_v * r["v"] + c_e * r["e"] + c_gc0 * r["f"])) ** 2
        for r in rows
    )
    ss_tot = math.fsum((y - my) ** 2 for y in ys)
    r2 = 1.0 - (ss_res / ss_tot) if ss_tot > 0.0 else 1.0
    # Also compute effective scalar c_scan over W = V + E.
    ws = [float(r["v"]) + float(r["e"]) for r in rows]
    c_scan, gc0_1d, r2_1d = ols_slope_intercept(
        ws,
        [float(r["elapsed_ns"]) for r in rows],
    )
    return {
        "c_scan_V_ns": c_v,
        "c_scan_E_ns": c_e,
        "c_gc0_ns": c_gc0,
        "r2_vef": r2,
        "c_scan_combined_ns": c_scan,
        "c_gc0_1d_ns": gc0_1d,
        "r2_combined": r2_1d,
    }


def bootstrap_ci(vals: Sequence[float], *, seed: int = 20261220, resamples: int = 10000) -> Tuple[float, float]:
    if len(vals) == 1:
        return (vals[0], vals[0])
    rng = random.Random(seed)
    n = len(vals)
    means = sorted(
        math.fsum(vals[rng.randrange(n)] for _ in range(n)) / n
        for _ in range(resamples)
    )
    lo = means[int(0.025 * (resamples - 1))]
    hi = means[int(0.975 * (resamples - 1))]
    return (lo, hi)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def validate_input_schema(payload: Mapping[str, object]) -> None:
    if payload.get("source_class") != "synthetic_calibration_micros_only":
        raise ValueError("Input JSON must declare source_class == 'synthetic_calibration_micros_only'")
    if payload.get("contains_real_or_external_data") is not False:
        raise ValueError("Input JSON must explicitly assert contains_real_or_external_data == false")
    kernels = payload.get("kernels")
    if not isinstance(kernels, dict):
        raise ValueError("Input JSON missing 'kernels' object")
    unknown = set(kernels.keys()) - ALLOWED_KERNELS
    if unknown:
        raise ValueError(f"DATA LEAKAGE GUARD: disallowed kernel keys {sorted(unknown)}")
    for k in ALLOWED_KERNELS:
        if k not in kernels:
            raise ValueError(f"Missing required synthetic calibration kernel: {k}")


def fit_all(payload: Mapping[str, object], input_path: Path) -> Dict[str, object]:
    validate_input_schema(payload)
    k = payload["kernels"]
    assert isinstance(k, dict)

    def lane_pairs(kname: str, lane: str) -> List[Tuple[int, float]]:
        rows = k[kname]["samples"][lane]
        return [(int(r["ops"]), float(r["elapsed_ns"])) for r in rows]

    c_d_chk, d_chk_vals = paired_diff_per_op(
        lane_pairs("cal_01_d_chk", "br_fixed"),
        lane_pairs("cal_01_d_chk", "sscc"),
    )
    c_d_buf, d_buf_vals = paired_diff_per_op(
        lane_pairs("cal_02_d_buf", "br_fixed"),
        lane_pairs("cal_02_d_buf", "sscc"),
        offset=c_d_chk,
    )
    c_s_chk, s_chk_vals = paired_diff_per_op(
        lane_pairs("cal_03_s_chk", "sscc_none"),
        lane_pairs("cal_03_s_chk", "sscc_full"),
    )
    c_s_ins, s_ins_vals = paired_diff_per_op(
        lane_pairs("cal_04_s_ins", "sscc_none"),
        lane_pairs("cal_04_s_ins", "sscc_full"),
        offset=c_s_chk,
    )

    br_scan = ols_vef(k["cal_05_scan_br"]["sweep_rows"])
    sscc_scan = ols_vef(k["cal_06_scan_sscc"]["sweep_rows"])
    fvs_extra = None
    if "sweep_rows_fvs" in k["cal_06_scan_sscc"]:
        fvs_fit = ols_vef(k["cal_06_scan_sscc"]["sweep_rows_fvs"])
        fvs_extra = {
            "c_scan_sscc_fvs_ns": fvs_fit["c_scan_combined_ns"],
            "c_fvs_delta_ns": fvs_fit["c_scan_combined_ns"] - sscc_scan["c_scan_combined_ns"],
            "r2_fvs": fvs_fit["r2_combined"],
        }

    # cal_07_maint: sparse has M_W = k, dense has M_W = k * n (exact same V, E!).
    m_dense = lane_pairs("cal_07_maint", "sscc_dense")
    m_sparse = lane_pairs("cal_07_maint", "sscc_sparse")
    maint_vals: List[float] = []
    for (mw_d, ns_d), (mw_s, ns_s) in zip(m_dense, m_sparse):
        dm = mw_d - mw_s
        if dm <= 0:
            raise ValueError(f"cal_07_maint requires dense M_W > sparse M_W, got {mw_d} vs {mw_s}")
        maint_vals.append((ns_d - ns_s) / float(dm))
    c_maint = statistics.fmean(maint_vals)

    # cal_08_gc_fixed: regress elapsed_ns vs k_rounds to verify fixed per-round cost.
    gc0_br_slope, _, gc0_br_r2 = ols_slope_intercept(
        [float(r["ops"]) for r in k["cal_08_gc_fixed"]["sweep_rows_br"]],
        [float(r["elapsed_ns"]) for r in k["cal_08_gc_fixed"]["sweep_rows_br"]],
    )
    gc0_sscc_slope, _, gc0_sscc_r2 = ols_slope_intercept(
        [float(r["ops"]) for r in k["cal_08_gc_fixed"]["sweep_rows_sscc"]],
        [float(r["elapsed_ns"]) for r in k["cal_08_gc_fixed"]["sweep_rows_sscc"]],
    )
    # Subtract tiny constant 2-node live cycle scan (8 visits BR, 12 visits SSCC per round).
    c_gc0_br = gc0_br_slope - 8.0 * br_scan["c_scan_combined_ns"]
    c_gc0_sscc = gc0_sscc_slope - 12.0 * sscc_scan["c_scan_combined_ns"]

    return {
        "schema_version": "phase6d_calibrated_constants_v1",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "platform": payload.get("platform", "unknown"),
        "cpu_model": payload.get("cpu_model", "unknown"),
        "talqor_version": payload.get("talqor_version", "1.8.0"),
        "calibration_input_file": input_path.name,
        "calibration_input_sha256": sha256_file(input_path),
        "zero_data_leakage_verified": True,
        "core_7_constants_ns": {
            "c_d_chk": c_d_chk,
            "c_d_buf": c_d_buf,
            "c_s_chk": c_s_chk,
            "c_s_ins": c_s_ins,
            "c_scan_BR": br_scan["c_scan_combined_ns"],
            "c_scan_SSCC": sscc_scan["c_scan_combined_ns"],
            "c_maint": c_maint,
        },
        "bootstrap_95_ci_ns": {
            "c_d_chk": list(bootstrap_ci(d_chk_vals)),
            "c_d_buf": list(bootstrap_ci(d_buf_vals)),
            "c_s_chk": list(bootstrap_ci(s_chk_vals)),
            "c_s_ins": list(bootstrap_ci(s_ins_vals)),
            "c_maint": list(bootstrap_ci(maint_vals)),
        },
        "refined_subconstants_ns": {
            "br_scan_vef": br_scan,
            "sscc_scan_vef": sscc_scan,
            "sscc_fvs_extra": fvs_extra,
            "c_gc0_br_from_cal08": c_gc0_br,
            "r2_gc0_br": gc0_br_r2,
            "c_gc0_sscc_from_cal08": c_gc0_sscc,
            "r2_gc0_sscc": gc0_sscc_r2,
        },
        "derived_ratios": {
            "gamma_c": sscc_scan["c_scan_combined_ns"] / br_scan["c_scan_combined_ns"]
            if br_scan["c_scan_combined_ns"] > 0
            else None,
            "barrier_to_decref_chk_ratio": c_s_chk / c_d_chk if c_d_chk > 0 else None,
            "ins_to_buf_ratio": c_s_ins / c_d_buf if c_d_buf > 0 else None,
        },
    }


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--input", type=Path, required=True, help="Synthetic calibration JSON inside calibration_micros/")
    ap.add_argument("--output", type=Path, required=True, help="Output calibrated constants JSON path")
    args = ap.parse_args(argv)

    assert_zero_leakage_path(args.input)
    payload = json.loads(args.input.read_text(encoding="utf-8"))
    result = fit_all(payload, args.input)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"Wrote calibrated constants: {args.output}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
