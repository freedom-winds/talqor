#!/usr/bin/env python3
"""Self-test for Phase 6D analytical cost model tooling (zero repo mutation)."""
from __future__ import annotations

import hashlib
import json
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CAL_DIR = ROOT / "calibration_micros"
REPO_ROOT = Path(r"f:\projects\talqor")

sys.path.insert(0, str(CAL_DIR))
sys.path.insert(0, str(ROOT))

import fit_constants  # noqa: E402
import evaluate_blind_test  # noqa: E402


def check_hygiene() -> int:
    count = 0
    for p in sorted(ROOT.rglob("*")):
        if not p.is_file() or p.suffix not in (".md", ".tq", ".py", ".json"):
            continue
        raw = p.read_bytes()
        assert not raw.startswith(b"\xef\xbb\xbf"), f"BOM found in {p}"
        assert b"\r" not in raw, f"CR found in {p}"
        raw.decode("utf-8")
        count += 1
    return count


def check_manifest_hashes() -> None:
    manifest = json.loads((ROOT / "preregistration_manifest.json").read_text(encoding="utf-8"))
    for fname, meta in manifest["locked_calibration_kernels"].items():
        fp = CAL_DIR / fname
        actual = hashlib.sha256(fp.read_bytes()).hexdigest()
        assert actual == meta["sha256"], f"Cal hash mismatch {fname}"
    for rel, meta in manifest["locked_existing_external_apps"].items():
        fp = REPO_ROOT / rel
        actual = hashlib.sha256(fp.read_bytes()).hexdigest()
        assert actual == meta["sha256"], f"External hash mismatch {rel}"


def check_leakage_guard() -> None:
    bad_paths = [
        REPO_ROOT / "bench" / "real_app_external" / "quad_edge_delaunay.tq",
        CAL_DIR / "quad_edge_fake.json",
    ]
    for bp in bad_paths:
        try:
            fit_constants.assert_zero_leakage_path(bp)
            raise AssertionError(f"Expected leakage rejection for {bp}")
        except ValueError:
            pass


def check_exact_fit_and_eval() -> None:
    # Plant exact known machine constants (ns) and confirm exact recovery.
    c = {
        "c_d_chk": 1.8,
        "c_d_buf": 18.0,
        "c_s_chk": 1.4,
        "c_s_ins": 19.5,
        "c_scan_V": 45.0,
        "c_scan_E": 15.0,
        "c_gc0": 1200.0,
        "c_maint": 14.0,
    }
    base = 10.0

    def sweep(mult: float, scan_v: float, scan_e: float):
        rows = []
        for n in (16384, 65536, 262144):
            for deg in (1, 2, 4):
                v = mult * 20 * n
                e = mult * 20 * (n * deg)
                f = 20.0
                rows.append({"v": v, "e": e, "f": f, "elapsed_ns": scan_v * v + scan_e * e + c["c_gc0"] * f})
        return rows

    payload = {
        "source_class": "synthetic_calibration_micros_only",
        "contains_real_or_external_data": False,
        "platform": "self_test_synthetic",
        "kernels": {
            "cal_01_d_chk": {"samples": {
                "br_fixed": [{"ops": 1000, "elapsed_ns": (base + c["c_d_chk"]) * 1000}],
                "sscc": [{"ops": 1000, "elapsed_ns": base * 1000}],
            }},
            "cal_02_d_buf": {"samples": {
                "br_fixed": [{"ops": 2048, "elapsed_ns": (base + c["c_d_chk"] + c["c_d_buf"]) * 2048}],
                "sscc": [{"ops": 2048, "elapsed_ns": base * 2048}],
            }},
            "cal_03_s_chk": {"samples": {
                "sscc_none": [{"ops": 1000, "elapsed_ns": (base + c["c_s_chk"]) * 1000}],
                "sscc_full": [{"ops": 1000, "elapsed_ns": base * 1000}],
            }},
            "cal_04_s_ins": {"samples": {
                "sscc_none": [{"ops": 2048, "elapsed_ns": (base + c["c_s_chk"] + c["c_s_ins"]) * 2048}],
                "sscc_full": [{"ops": 2048, "elapsed_ns": base * 2048}],
            }},
            "cal_05_scan_br": {"sweep_rows": sweep(2.0, c["c_scan_V"], c["c_scan_E"])},
            "cal_06_scan_sscc": {"sweep_rows": sweep(3.0, c["c_scan_V"] * 0.85, c["c_scan_E"] * 0.85)},
            "cal_07_maint": {"samples": {
                "sscc_dense": [{"ops": 16384 * 10, "elapsed_ns": 5_000_000.0 + c["c_maint"] * 16384 * 10}],
                "sscc_sparse": [{"ops": 10, "elapsed_ns": 5_000_000.0 + c["c_maint"] * 10}],
            }},
            "cal_08_gc_fixed": {
                "sweep_rows_br": [{"ops": k, "elapsed_ns": (c["c_gc0"] + 8.0 * 25.0) * k} for k in (16, 64, 256)],
                "sweep_rows_sscc": [{"ops": k, "elapsed_ns": (c["c_gc0"] + 12.0 * 20.0) * k} for k in (16, 64, 256)],
            },
        },
    }

    tmp_in = CAL_DIR / "_tmp_selftest_cal.json"
    try:
        tmp_in.write_text(json.dumps(payload), encoding="utf-8")
        fit = fit_constants.fit_all(payload, tmp_in)
    finally:
        if tmp_in.exists():
            tmp_in.unlink()

    consts = fit["core_7_constants_ns"]
    for key in ("c_d_chk", "c_d_buf", "c_s_chk", "c_s_ins", "c_maint"):
        assert math.isclose(consts[key], c[key], rel_tol=1e-9), f"{key}: {consts[key]} != {c[key]}"
    assert math.isclose(fit["refined_subconstants_ns"]["br_scan_vef"]["c_scan_V_ns"], 45.0, rel_tol=1e-9)
    assert math.isclose(fit["refined_subconstants_ns"]["br_scan_vef"]["c_scan_E_ns"], 15.0, rel_tol=1e-9)

    # Test deterministic blind selection stability
    pick = evaluate_blind_test.select_blind_from_strata(
        {"A": ["a2.tq", "a1.tq"], "B": ["b2.tq", "b1.tq"], "C": ["c2.tq", "c1.tq"]},
        "talqor-ecoop-phase6d-prereg-2026-12-20",
    )
    assert len(pick) == 3

    # Test exact prediction + scoring across a crossover sweep
    def mk_rec(tier: str, x: float, w_sscc: float, e_dyn: float):
        feats = {
            "D_nz": 500_000, "P_enq": 200_000, "S": 300_000, "e": e_dyn,
            "I_W": 100_000, "W_scan_BR": 1_000_000, "W_scan_SSCC": w_sscc, "M_W": 50_000,
        }
        d_true, _, _, _ = evaluate_blind_test.predict_delta_ns(feats, consts)
        t_br = 100_000_000.0
        return {
            "tier": tier, "sweep_id": "sw", "sweep_param": x,
            "features": feats, "obs_T_BR_ns": t_br, "obs_T_SSCC_ns": t_br + d_true,
            "obs_ratio_ci_spans_1": False,
        }

    records = [
        mk_rec("HELD_OUT_BLIND", 0.0, 400_000, 0.8),   # SSCC wins
        mk_rec("HELD_OUT_BLIND", 50.0, 1_500_000, 0.3), # near/cross
        mk_rec("HELD_OUT_BLIND", 100.0, 3_000_000, 0.0), # BR wins
    ]
    manifest = json.loads((ROOT / "preregistration_manifest.json").read_text(encoding="utf-8"))
    ev = evaluate_blind_test.evaluate(manifest, fit, records, repo_root=REPO_ROOT)
    primary = ev["tier_scores"]["HELD_OUT_BLIND"]
    assert primary["mape_ratio_pct"] < 1e-9
    assert primary["log_ratio_rmse"] < 1e-9
    assert primary["selection_accuracy_nontie_pct"] == 100.0
    assert primary["mean_oracle_regret_pct"] == 0.0
    assert ev["crossover_reports"][0]["abs_error"] < 1e-9
    assert all(g == "PASS" for g in ev["primary_blind_grades"].values())
    assert len(ev["hash_checks"]) == 24 and all(h["ok"] for h in ev["hash_checks"]), f"hashes={len(ev['hash_checks'])}"
    assert len(ev["enriched_records"]) == 3
    json.dumps(ev, allow_nan=False)  # RFC-8259 strict validation (no raw Infinity/NaN)


def main() -> int:
    n_files = check_hygiene()
    check_manifest_hashes()
    check_leakage_guard()
    check_exact_fit_and_eval()
    print(f"SELF_TEST_OK files={n_files} manifest_hashes=24/24 leakage_guard=PASS exact_recovery=PASS enriched_rfc8259=PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
