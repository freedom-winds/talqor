#!/usr/bin/env python3
"""Unit tests for winning-rule vs clamped-ratio separation.

Verifies clamping-free difference winning rule, sign-consistent reconstructed
ratio, and legacy observed-denominator ratio separation in evaluate_cost_model_v7d.py.

Run:
    python bench/cost_model/test_cost_model_clamping.py
"""
from __future__ import annotations

import json
import math
import random
import sys
import unittest
from pathlib import Path
from typing import Dict, Any

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import evaluate_cost_model_v7d as ev  # noqa: E402


UNIT_CONSTS: Dict[str, float] = {k: 1.0 for k in ev.CONSTANT_UNITS}


def _make_synthetic_record(t_br: float, b_hat: float, s_hat: float, t_sscc: float = 10.0) -> Dict[str, Any]:
    """Build a minimal record whose unit-constant B_hat == b_hat and S_hat == s_hat."""
    return {
        "id": f"syn(T={t_br},B={b_hat},S={s_hat})",
        "app_stem": "synthetic",
        "tier": "HELD_OUT_BLIND",
        "obs_T_BR_ns": float(t_br),
        "obs_T_SSCC_ns": float(t_sscc),
        "features": {
            "D_nz": 0.0,
            "P_enq": 0.0,
            "S": 0.0,
            "e": 0.0,
            "I_W": 0.0,
            "M_W": 0.0,
            "W_scan_BR": float(b_hat),
            "W_scan_SSCC": float(s_hat),
        },
    }


class TestCostModelClampingSeparation(unittest.TestCase):
    def test_spec_exposes_three_distinct_quantities(self) -> None:
        formula = ev.SHARED_TIME_ESTIMATOR_SPEC["formula"]
        self.assertIn("winning_rule_clamping_free", formula)
        self.assertIn("pred_ratio_consistent", formula)
        self.assertIn("pred_ratio_over_obs_t_br", formula)
        self.assertIn("pred_ratio", formula)
        self.assertFalse(formula["winning_rule_clamping_free"]["depends_on_obs_T_BR"])

    def test_audit_boundary_case_T9_B12_S10(self) -> None:
        # Boundary counterexample: (T_BR=9, B_hat=12, S_hat=10)
        d = ev.compute_ratio_decomposition(9.0, 12.0, 10.0)
        self.assertEqual(d["c_raw"], -3.0)
        self.assertEqual(d["c_clamped"], 0.0)
        self.assertTrue(d["clamped"])
        # (a) Clamping-free difference winning rule selects SSCC.
        self.assertEqual(d["pred_delta"], -2.0)
        self.assertTrue(d["pred_sscc_wins"])
        # (c) Legacy conditional observed-denominator ratio flips sign (> 1.0).
        self.assertAlmostEqual(d["pred_ratio_over_obs_t_br"], 10.0 / 9.0, places=12)
        self.assertGreater(d["pred_ratio_over_obs_t_br"], 1.0)
        self.assertTrue(d["sign_flip_over_obs_t_br"])
        self.assertFalse(d["winning_rule_consistent_with_over_obs"])
        # (b) Sign-consistent reconstructed ratio agrees with SSCC (< 1.0).
        self.assertAlmostEqual(d["pred_ratio_consistent"], 10.0 / 12.0, places=12)
        self.assertLess(d["pred_ratio_consistent"], 1.0)
        self.assertTrue(d["winning_rule_consistent_with_ratio_consistent"])

        # End-to-end check through enrich_record (scaled to ns so pred_delta_ms = -2e-6 ms).
        rec = _make_synthetic_record(9.0e6, 12.0e6, 10.0e6, t_sscc=8.0e6)
        enr = ev.enrich_record(rec, UNIT_CONSTS)
        self.assertAlmostEqual(enr["pred_delta_ms"], -2.0, places=12)
        self.assertTrue(enr["pred_sscc_wins"])
        self.assertAlmostEqual(enr["pred_ratio_over_obs_t_br"], 10.0 / 9.0, places=12)
        self.assertAlmostEqual(enr["pred_ratio"], 10.0 / 9.0, places=12)
        self.assertAlmostEqual(enr["pred_ratio_consistent"], 10.0 / 12.0, places=12)
        self.assertTrue(enr["sign_flip_over_obs_t_br"])
        self.assertTrue(enr["winning_rule_consistent_with_ratio_consistent"])
        self.assertFalse(enr["winning_rule_consistent_with_over_obs"])

    def test_windows_mst128_rounded_and_exact(self) -> None:
        # Representative MST-128 clamping boundary values:
        d = ev.compute_ratio_decomposition(59.812, 62.782, 8.231)
        self.assertAlmostEqual(d["c_raw"], -2.970, places=3)
        self.assertEqual(d["c_clamped"], 0.0)
        self.assertTrue(d["clamped"])
        self.assertTrue(d["pred_sscc_wins"])
        self.assertEqual(round(d["pred_ratio_over_obs_t_br"], 3), 0.138)
        self.assertEqual(round(d["pred_ratio_consistent"], 3), 0.131)
        self.assertTrue(d["winning_rule_consistent_with_ratio_consistent"])

        # Cross-check against exact recorded Phase 6D Windows JSON (read-only).
        win_path = SCRIPT_DIR / "results" / "cost_model_blind_windows_latest.json"
        if win_path.exists():
            win_data = json.loads(win_path.read_text(encoding="utf-8"))
            mst = next(r for r in win_data["enriched_records"] if "mst(num_verts=128" in r["id"])
            de = ev.compute_ratio_decomposition(
                mst["obs_T_BR_ns"], mst["pred_br_modeled_ns"], mst["pred_sscc_modeled_ns"]
            )
            self.assertAlmostEqual(de["pred_ratio_over_obs_t_br"], mst["pred_ratio"], places=12)
            self.assertEqual(round(de["pred_ratio_over_obs_t_br"], 3), 0.138)
            self.assertEqual(round(de["pred_ratio_consistent"], 3), 0.131)

    def test_zero_gc_floor_hit_no_divzero_or_inf_log(self) -> None:
        d = ev.compute_ratio_decomposition(10.0, 12.0, 0.0)
        self.assertEqual(d["c_raw"], -2.0)
        self.assertEqual(d["c_clamped"], 0.0)
        self.assertTrue(d["clamped"])
        self.assertTrue(d["pred_sscc_wins"])
        self.assertTrue(d["floor_hit_consistent"])
        self.assertTrue(d["floor_hit_over_obs_t_br"])
        self.assertEqual(d["pred_ratio_consistent"], ev.DEFAULT_FLOOR)
        self.assertEqual(d["pred_ratio_over_obs_t_br"], ev.DEFAULT_FLOOR)
        self.assertTrue(math.isfinite(math.log(d["pred_ratio_consistent"])))
        self.assertTrue(math.isfinite(math.log(d["pred_ratio_over_obs_t_br"])))

        # Degenerate B_hat == 0, S_hat == 0, C_clamped == 0 (unreachable for T_BR > 0,
        # but guard eps_den ensures zero-division safety even if B_hat == 0).
        d0 = ev.compute_ratio_decomposition(10.0, 0.0, 0.0)
        self.assertEqual(d0["pred_ratio_consistent"], 1.0)
        self.assertEqual(d0["pred_ratio_over_obs_t_br"], 1.0)
        self.assertTrue(math.isfinite(math.log(d0["pred_ratio_consistent"])))

    def test_unclamped_regime_all_three_ratios_equal(self) -> None:
        d = ev.compute_ratio_decomposition(20.0, 12.0, 10.0)
        self.assertEqual(d["c_raw"], 8.0)
        self.assertEqual(d["c_clamped"], 8.0)
        self.assertFalse(d["clamped"])
        self.assertTrue(d["pred_sscc_wins"])
        self.assertAlmostEqual(d["pred_ratio_unclamped"], 0.9, places=12)
        self.assertAlmostEqual(d["pred_ratio_over_obs_t_br"], 0.9, places=12)
        self.assertAlmostEqual(d["pred_ratio_consistent"], 0.9, places=12)
        self.assertTrue(d["winning_rule_consistent_with_ratio_consistent"])
        self.assertTrue(d["winning_rule_consistent_with_over_obs"])

    def test_randomized_property_1000_positive_triples(self) -> None:
        rng = random.Random(20261223)
        checked = 0
        consistent_ok = 0
        unclamped_eq_ok = 0
        unclamped_checked = 0
        over_obs_flips = 0
        win_invariant_ok = 0

        while checked < 1000:
            # Cover both clamped (T < B) and unclamped (T >= B) regimes heavily.
            b_hat = math.exp(rng.uniform(math.log(1e-3), math.log(1e6)))
            s_hat = math.exp(rng.uniform(math.log(1e-6), math.log(1e6)))
            if s_hat == b_hat or b_hat <= ev.DEFAULT_FLOOR:
                continue
            # Half clamped, half unclamped.
            if checked % 2 == 0:
                t_br = b_hat * rng.uniform(0.05, 0.999)
            else:
                t_br = b_hat * rng.uniform(1.0, 10.0)

            d = ev.compute_ratio_decomposition(t_br, b_hat, s_hat)
            if (d["pred_ratio_consistent"] < 1.0) == (s_hat < b_hat):
                consistent_ok += 1
            if d["sign_flip_over_obs_t_br"]:
                over_obs_flips += 1
            if t_br >= b_hat:
                unclamped_checked += 1
                if (
                    abs(d["pred_ratio_consistent"] - d["pred_ratio_unclamped"]) <= 1e-11 * max(1.0, abs(d["pred_ratio_unclamped"]))
                    and abs(d["pred_ratio_over_obs_t_br"] - d["pred_ratio_unclamped"]) <= 1e-11 * max(1.0, abs(d["pred_ratio_unclamped"]))
                ):
                    unclamped_eq_ok += 1

            # Winning rule invariance across arbitrary T_BR values.
            wins_set = {
                ev.compute_ratio_decomposition(t_probe, b_hat, s_hat)["pred_sscc_wins"]
                for t_probe in (0.1 * b_hat, 0.8 * b_hat, b_hat, 5.0 * b_hat)
            }
            if wins_set == {s_hat < b_hat}:
                win_invariant_ok += 1
            checked += 1

        self.assertEqual(checked, 1000)
        self.assertEqual(consistent_ok, 1000)
        self.assertEqual(win_invariant_ok, 1000)
        self.assertEqual(unclamped_eq_ok, unclamped_checked)
        self.assertGreater(over_obs_flips, 0, "Expected random clamped triples to exhibit legacy sign flips")

    def test_score_tier_ratio_modes_and_historical_recomp(self) -> None:
        # Synthetic score_tier check on audit boundary case (T=9, B=12, S=10, obs_T_SSCC=8).
        row = _make_synthetic_record(9.0, 12.0, 10.0, t_sscc=8.0)
        row["pred_br_modeled_ns"] = 12.0
        row["pred_sscc_modeled_ns"] = 10.0
        row["pred_delta_T_ns"] = -2.0

        sc_obs = ev.score_tier([row], ratio_mode="over_obs_t_br")
        sc_con = ev.score_tier([row], ratio_mode="consistent")
        sc_r1 = ev.score_tier([row], ratio_mode="constant_1")
        obs_r = 8.0 / 9.0
        self.assertAlmostEqual(sc_obs["mape_ratio_pct"], 100.0 * abs(10.0 / 9.0 - obs_r) / obs_r, places=10)
        self.assertAlmostEqual(sc_con["mape_ratio_pct"], 100.0 * abs(10.0 / 12.0 - obs_r) / obs_r, places=10)
        self.assertAlmostEqual(sc_r1["mape_ratio_pct"], 100.0 * abs(1.0 - obs_r) / obs_r, places=10)
        # Winning rule selection is identical across all ratio modes (clamping-free).
        self.assertEqual(sc_obs["selection_accuracy_all_pct"], 100.0)
        self.assertEqual(sc_con["selection_accuracy_all_pct"], 100.0)
        self.assertEqual(sc_r1["selection_accuracy_all_pct"], 100.0)

        # Verify zero regression against historical Phase 6D JSONs (read-only).
        res_dir = SCRIPT_DIR / "results"
        for blind_name, cal_name in (
            ("cost_model_blind_windows_latest.json", "cost_model_v7d_phase7d_windows.json"),
            ("cost_model_blind_linux_latest.json", "cost_model_v7d_phase7d_linux_xeon.json"),
        ):
            bp = res_dir / blind_name
            if not bp.exists():
                continue
            blind = json.loads(bp.read_text(encoding="utf-8"))
            # Use calibrated constants from the matching transparency tables if present.
            tp = res_dir / "cost_model_transparency_tables.json"
            if not tp.exists():
                continue
            trans = json.loads(tp.read_text(encoding="utf-8"))
            plat_key = "win_raptorlake" if "windows" in blind_name else "linux_xeon8470q"
            consts = {
                c["parameter"]: c["value_ns"]
                for c in trans["calibrated_constants_dual_platform"][plat_key]["constants"]
            }
            cal_stub = {"core_7_constants_ns": consts}
            res = ev.analyze_platform(
                blind["platform"], cal_stub, blind["enriched_records"], historical_payload=blind
            )
            self.assertLessEqual(res["recomputation_max_rel_err_vs_historical"], 1e-12)


def main() -> int:
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestCostModelClampingSeparation)
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    sys.exit(main())
