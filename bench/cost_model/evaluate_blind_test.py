#!/usr/bin/env python3
"""Pre-registered held-out blind-test evaluator for Phase 6D Direction 1.

Enforces:
  1. SHA-256 verification of locked external app files and calibration file;
  2. Strict separation between CALIBRATION (synthetics only), HELD_OUT_BLIND (3 new
     external apps), EXTERNAL_REMAINING (other external apps), and SEEN_DIAGNOSTIC;
  3. Exact computation of MAPE (ratio & delta), R^2 (linear delta & log-ratio),
     log-ratio RMSE, sweep crossover error, binary regime-selection accuracy,
     confusion matrix, macro-F1, and mean oracle decision regret (%).

Pure Python stdlib (no numpy/scipy required).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Mapping, Optional, Sequence, Tuple


THRESHOLDS = {
    "mape_ratio_pct": (15.0, 25.0),        # <= 15 PASS, <= 25 PARTIAL
    "log_ratio_rmse": (0.18, 0.30),        # <= 0.18 PASS, <= 0.30 PARTIAL
    "log_ratio_r2": (0.80, 0.60),          # >= 0.80 PASS, >= 0.60 PARTIAL
    "crossover_norm_pct": (10.0, 20.0),    # <= 10 PASS, <= 20 PARTIAL
    "selection_acc_pct": (85.0, 70.0),     # >= 85 PASS, >= 70 PARTIAL
    "mean_regret_pct": (5.0, 12.0),        # <= 5 PASS, <= 12 PARTIAL
}


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def select_blind_from_strata(strata: Mapping[str, Sequence[str]], salt: str) -> Dict[str, str]:
    """Deterministic pre-registered selection: smallest SHA256(salt + ':' + fname) per stratum."""
    chosen: Dict[str, str] = {}
    for sname, files in sorted(strata.items()):
        if len(files) < 2:
            raise ValueError(f"Stratum '{sname}' needs >= 2 apps, got {files}")
        scored = sorted(
            (hashlib.sha256(f"{salt}:{fn}".encode("utf-8")).hexdigest(), fn)
            for fn in files
        )
        chosen[sname] = scored[0][1]
    return chosen


def predict_components_ns(
    features: Mapping[str, float],
    consts: Mapping[str, float],
) -> Tuple[float, float, float, float, float, float]:
    """Return (br_modeled_ns, sscc_modeled_ns, delta_T_ns, mut_diff_ns, alpha, beta)."""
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

    br_modeled = br_mut + br_scan
    sscc_modeled = sscc_mut + sscc_scan
    mut_diff = br_mut - sscc_mut
    delta_t = sscc_modeled - br_modeled
    if br_scan > 0.0:
        alpha = mut_diff / br_scan
        beta = sscc_scan / br_scan
    else:
        alpha = math.inf if mut_diff > 0.0 else (-math.inf if mut_diff < 0.0 else 0.0)
        beta = 0.0 if sscc_scan == 0.0 else math.inf
    return br_modeled, sscc_modeled, delta_t, mut_diff, alpha, beta


def predict_delta_ns(features: Mapping[str, float], consts: Mapping[str, float]) -> Tuple[float, float, float, float]:
    """Return (delta_T_ns, mut_diff_ns, alpha, beta) using the core 7-parameter model."""
    _, _, delta_t, mut_diff, alpha, beta = predict_components_ns(features, consts)
    return delta_t, mut_diff, alpha, beta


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


def score_tier(rows: Sequence[Mapping[str, object]], *, tau_frac: float = 0.02) -> Dict[str, object]:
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
        d_pred = float(r["pred_delta_T_ns"])
        d_obs = t_sscc - t_br
        r_obs = t_sscc / t_br
        if "pred_ratio" in r and r["pred_ratio"] is not None:
            r_pred = max(1e-9, float(r["pred_ratio"]))
        else:
            r_pred = max(1e-9, (t_br + d_pred) / t_br)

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
    log_rmse = math.sqrt(math.fsum((lp - lo) ** 2 for lp, lo in zip(log_pred, log_obs)) / m)
    all_acc = 100.0 * (tp + tn) / m
    nontie_acc = (100.0 * nontie_correct / nontie_total) if nontie_total > 0 else None

    def f1(p_cnt: int, f_pos: int, f_neg: int) -> float:
        denom = 2 * p_cnt + f_pos + f_neg
        return (2.0 * p_cnt / denom) if denom > 0 else 0.0

    macro_f1 = 0.5 * (f1(tp, fp, fn) + f1(tn, fn, fp))

    return {
        "count": m,
        "mape_ratio_pct": mape_ratio,
        "mape_delta_pct": mape_delta,
        "delta_excluded_near_ties": delta_excluded_ties,
        "r2_delta_linear": r2_score(obs_deltas, pred_deltas),
        "r2_log_ratio": r2_score(log_obs, log_pred),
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


def _json_safe_float(val: float) -> object:
    if math.isinf(val):
        return "inf" if val > 0.0 else "-inf"
    if math.isnan(val):
        return "nan"
    return val


def evaluate(
    manifest: Mapping[str, object],
    calibrated: Mapping[str, object],
    records: Sequence[Mapping[str, object]],
    *,
    repo_root: Optional[Path] = None,
) -> Dict[str, object]:
    if not calibrated.get("zero_data_leakage_verified", False):
        raise ValueError("Calibrated constants missing zero_data_leakage_verified == true")
    consts = calibrated["core_7_constants_ns"]
    assert isinstance(consts, dict)

    # SHA-256 verification against ALL locked manifest files (existing 2 + Phase 6C 6 + 8 cal kernels).
    hash_checks: List[Dict[str, object]] = []
    if repo_root is not None:
        hash_groups: List[Tuple[Path, Mapping[str, object]]] = [
            (repo_root, manifest.get("locked_existing_external_apps", {})),  # type: ignore[arg-type]
        ]
        pending_6c = manifest.get("pending_phase6c_external_apps", {})
        if isinstance(pending_6c, dict):
            hash_groups.append((repo_root, pending_6c.get("locked_blind_apps", {})))
            hash_groups.append((repo_root, pending_6c.get("locked_remaining_new_apps", {})))
        cal_kernels = manifest.get("locked_calibration_kernels", {})
        if isinstance(cal_kernels, dict):
            hash_groups.append((repo_root / "bench" / "cost_model" / "calibration_micros", cal_kernels))

        for base_dir, locked in hash_groups:
            if not isinstance(locked, dict):
                continue
            for rel_path, meta in locked.items():
                fp = base_dir / rel_path
                if fp.is_file():
                    actual = sha256_file(fp)
                    expected = meta["sha256"]
                    ok = actual == expected
                    hash_checks.append({
                        "file": str(fp.relative_to(repo_root)) if repo_root in fp.parents else rel_path,
                        "ok": ok,
                        "expected": expected,
                        "actual": actual,
                    })
                    if not ok:
                        raise ValueError(f"MANIFEST SHA-256 MISMATCH for {rel_path}: {actual} != {expected}")

    enriched: Dict[str, List[Dict[str, object]]] = {
        "HELD_OUT_BLIND": [],
        "EXTERNAL_REMAINING": [],
        "ALL_EXTERNAL": [],
        "SEEN_DIAGNOSTIC": [],
    }
    sweeps: Dict[str, List[Tuple[float, float, float, float]]] = {}

    for rec in records:
        tier = str(rec["tier"])
        if tier not in ("HELD_OUT_BLIND", "EXTERNAL_REMAINING", "SEEN_DIAGNOSTIC"):
            raise ValueError(f"Unknown tier '{tier}'")
        br_mod, sscc_mod, d_pred, mut_diff, alpha, beta = predict_components_ns(rec["features"], consts)
        t_br = float(rec["obs_T_BR_ns"])
        t_sscc = float(rec["obs_T_SSCC_ns"])
        # Parameter-free physical non-negativity guard: baseline non-GC mutator time cannot be < 0.
        t_mut_base_raw = t_br - br_mod
        t_mut_base_clamped = t_mut_base_raw < 0.0
        t_mut_base = max(0.0, t_mut_base_raw)
        pred_ratio_unclamped = (t_br + d_pred) / t_br
        pred_ratio = max(1e-9, (t_mut_base + sscc_mod) / t_br)
        item = dict(rec)
        item.update({
            "pred_br_modeled_ns": br_mod,
            "pred_sscc_modeled_ns": sscc_mod,
            "pred_t_mut_base_raw_ns": t_mut_base_raw,
            "pred_t_mut_base_clamped": t_mut_base_clamped,
            "pred_delta_T_ns": d_pred,
            "pred_mut_diff_ns": mut_diff,
            "pred_ratio_unclamped": pred_ratio_unclamped,
            "pred_ratio": pred_ratio,
            "obs_ratio": t_sscc / t_br,
            "alpha": alpha,
            "beta": beta,
        })
        enriched[tier].append(item)
        if tier in ("HELD_OUT_BLIND", "EXTERNAL_REMAINING"):
            enriched["ALL_EXTERNAL"].append(item)
        if "sweep_id" in rec and "sweep_param" in rec:
            sweeps.setdefault(str(rec["sweep_id"]), []).append(
                (float(rec["sweep_param"]), t_sscc / t_br, pred_ratio, 0.0)
            )

    crossover_reports: List[Dict[str, object]] = []
    for sid, pts in sorted(sweeps.items()):
        xs = [p[0] for p in pts]
        span = max(xs) - min(xs)
        obs_x = interpolate_crossover([(p[0], p[1]) for p in pts])
        pred_x = interpolate_crossover([(p[0], p[2]) for p in pts])
        err_abs = abs(pred_x - obs_x) if (obs_x is not None and pred_x is not None) else None
        err_norm = (100.0 * err_abs / span) if (err_abs is not None and span > 0.0) else None
        crossover_reports.append({
            "sweep_id": sid,
            "obs_crossover": obs_x,
            "pred_crossover": pred_x,
            "abs_error": err_abs,
            "norm_error_pct": err_norm,
        })

    scores = {k: score_tier(v) for k, v in enriched.items()}
    primary = scores["HELD_OUT_BLIND"]
    grades = {}
    if primary.get("count", 0) > 0:
        grades = {
            "mape_ratio_pct": grade_metric(primary.get("mape_ratio_pct"), "mape_ratio_pct", False),
            "log_ratio_rmse": grade_metric(primary.get("log_ratio_rmse"), "log_ratio_rmse", False),
            "log_ratio_r2": grade_metric(primary.get("r2_log_ratio"), "log_ratio_r2", True),
            "selection_acc_nontie_pct": grade_metric(
                primary.get("selection_accuracy_nontie_pct"), "selection_acc_pct", True
            ),
            "mean_regret_pct": grade_metric(primary.get("mean_oracle_regret_pct"), "mean_regret_pct", False),
        }

    # RFC-8259 safe enriched per-workload records for TikZ phase-diagram & parity plot renderers.
    enriched_safe: List[Dict[str, object]] = []
    for tier_name in ("HELD_OUT_BLIND", "EXTERNAL_REMAINING", "SEEN_DIAGNOSTIC"):
        for item in enriched[tier_name]:
            row_copy = dict(item)
            for k in (
                "alpha",
                "beta",
                "pred_ratio",
                "pred_ratio_unclamped",
                "obs_ratio",
                "pred_delta_T_ns",
                "pred_mut_diff_ns",
                "pred_br_modeled_ns",
                "pred_sscc_modeled_ns",
                "pred_t_mut_base_raw_ns",
            ):
                if k in row_copy and isinstance(row_copy[k], float):
                    row_copy[k] = _json_safe_float(row_copy[k])
            enriched_safe.append(row_copy)

    return {
        "schema_version": "phase6d_blind_test_eval_v1",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "platform": calibrated.get("platform", "unknown"),
        "calibration_sha256": calibrated.get("calibration_input_sha256"),
        "hash_checks": hash_checks,
        "enriched_records": enriched_safe,
        "tier_scores": scores,
        "crossover_reports": crossover_reports,
        "primary_blind_grades": grades,
    }


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--manifest", type=Path, required=True)
    ap.add_argument("--calibrated", type=Path, required=True)
    ap.add_argument("--observations", type=Path, required=True)
    ap.add_argument("--repo-root", type=Path, default=None)
    ap.add_argument("--output", type=Path, required=True)
    args = ap.parse_args(argv)

    manifest = json.loads(args.manifest.read_text(encoding="utf-8"))
    calibrated = json.loads(args.calibrated.read_text(encoding="utf-8"))
    obs_payload = json.loads(args.observations.read_text(encoding="utf-8"))
    result = evaluate(manifest, calibrated, obs_payload["records"], repo_root=args.repo_root)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"Wrote blind-test evaluation: {args.output}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
