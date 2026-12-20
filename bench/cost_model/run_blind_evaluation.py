#!/usr/bin/env python3
"""Automated Phase 6C -> 6D Ingestion & End-to-End Blind-Test Driver.

Ingests:
  1. Pre-registration manifest (`bench/cost_model/preregistration_manifest.json`).
  2. Zero-data-leakage calibrated machine constants (`fit_constants.py` JSON output
     for `--platform windows|linux`).
  3. Measured paired timing & `--runtime-counters-json` artifacts from any
     combination of:
       - `--external-json` : `bench/real_app_external/run_real_app_external.py`
                             (`timing_groups` + `counter_rows`)
       - `--n30-json`      : `bench/run_phase6c_n30.py`
                             (`cases` with `lanes`, `paired_comparisons`, `counters`)
       - `--scale-json`    : `bench/scale/results/scale_latest.json`
                             (`timing_rows` + `counter_rows`)
       - `--ir-opt-json`   : `bench/real_app/results/real_app_latest.json`
                             (`timing_rows` + `counter_rows`)
       - `--elision-json`  : Optional `--sscc-elision=none` counter artifact for
                             exact dynamic elision `e = 1 - S_full / S_none`.

Classifies every workload strictly via `preregistration_manifest.json`:
  - `HELD_OUT_BLIND`     (the 3 salted SHA-256 locked external apps)
  - `EXTERNAL_REMAINING` (remaining 5 locked external apps)
  - `SEEN_DIAGNOSTIC`    (`bench/scale/` 6 apps + `ir_opt_engine`)

Invokes `evaluate_blind_test.evaluate(...)` (enforcing all 24 manifest SHA-256
locks and zero-data-leakage checks), writes RFC-8259-strict JSON (matching
`artifact/verify_claims.py` C17 and `paper/build_paper.py` Phase 6E renderers),
and writes a human-readable Markdown summary report alongside it.

Run `--self-test` to verify dual-schema ingestion, real-manifest SHA-256 C17
verification, TikZ/table renderer roundtrip, and negative leakage checks.

Pure Python stdlib (no numpy/scipy).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import shutil
import sys
import tempfile
from collections import Counter
from pathlib import Path
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

COST_MODEL_DIR = Path(__file__).resolve().parent
REPO_ROOT = COST_MODEL_DIR.parent.parent
DEFAULT_MANIFEST = COST_MODEL_DIR / "preregistration_manifest.json"
DEFAULT_RESULTS_DIR = COST_MODEL_DIR / "results"

if str(COST_MODEL_DIR) not in sys.path:
    sys.path.insert(0, str(COST_MODEL_DIR))

import evaluate_blind_test as ebt  # noqa: E402

SCHEMA_VERSION = "phase6d_blind_test_eval_v1"
DRIVER_ID = "bench/cost_model/run_blind_evaluation.py"
DEFAULT_PHASE_BAND_DELTA = 0.15

# Canonical alias -> `.tq` stem used to resolve runner `app` / `app_id` / `slug`
# values back to manifest `.tq` filenames without hardcoding tier membership.
APP_ID_TO_TQ_STEM: Dict[str, str] = {
    # External 8 (`bench/real_app_external/run_real_app_external.py`)
    "quad_edge": "quad_edge_delaunay",
    "quad_edge_delaunay": "quad_edge_delaunay",
    "health": "jolden_health",
    "jolden_health": "jolden_health",
    "mst": "jolden_mst",
    "jolden_mst": "jolden_mst",
    "perimeter": "jolden_perimeter",
    "jolden_perimeter": "jolden_perimeter",
    "splay": "splay_parent_cache",
    "splay_parent_cache": "splay_parent_cache",
    "tsp": "jolden_tsp",
    "jolden_tsp": "jolden_tsp",
    "sat": "cdcl_watched_sat",
    "cdcl_watched_sat": "cdcl_watched_sat",
    "pagerank": "dynamic_pagerank",
    "dynamic_pagerank": "dynamic_pagerank",
    # Seen diagnostic (`bench/scale/` + `bench/real_app/`)
    "ir_opt": "ir_opt_engine",
    "ir_opt_engine": "ir_opt_engine",
    "acyclic_btree": "acyclic_btree",
    "acyclic_llist": "acyclic_llist",
    "acyclic_rbtree": "acyclic_rbtree",
    "cyclic_mixed_graph": "cyclic_mixed_graph",
    "cyclic_figure8_split": "cyclic_figure8_split",
    "adversarial_store_heavy": "adversarial_store_heavy",
}

HIGHLIGHT_BY_STEM: Dict[str, str] = {
    "acyclic_llist": "llist_633",
    "ir_opt_engine": "ir_opt_143",
}


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def resolve_tq_stem(app_key: str) -> str:
    raw = Path(str(app_key).strip()).stem.lower()
    if raw in APP_ID_TO_TQ_STEM:
        return APP_ID_TO_TQ_STEM[raw]
    return raw


def build_tier_map_from_manifest(manifest: Mapping[str, object]) -> Dict[str, str]:
    """Derive `{tq_stem: tier}` strictly from `preregistration_manifest.json`."""
    tier_map: Dict[str, str] = {}

    def _register_locked_group(group: object, tier: str) -> None:
        if not isinstance(group, Mapping):
            return
        for rel_path, meta in group.items():
            if not str(rel_path).endswith(".tq"):
                continue
            stem = Path(str(rel_path)).stem.lower()
            declared_tier = meta.get("tier") if isinstance(meta, Mapping) else None
            eff_tier = str(declared_tier) if declared_tier else tier
            if stem in tier_map and tier_map[stem] != eff_tier:
                raise ValueError(
                    f"Manifest tier conflict for {stem}: {tier_map[stem]} vs {eff_tier}"
                )
            tier_map[stem] = eff_tier

    pend = manifest.get("pending_phase6c_external_apps")
    if isinstance(pend, Mapping):
        _register_locked_group(pend.get("locked_blind_apps"), "HELD_OUT_BLIND")
        _register_locked_group(pend.get("locked_remaining_new_apps"), "EXTERNAL_REMAINING")
    _register_locked_group(manifest.get("locked_existing_external_apps"), "EXTERNAL_REMAINING")

    seen = manifest.get("seen_diagnostic_non_fitting_workloads")
    if isinstance(seen, list):
        for rel_path in seen:
            stem = Path(str(rel_path)).stem.lower()
            if stem in tier_map and tier_map[stem] != "SEEN_DIAGNOSTIC":
                raise ValueError(
                    f"Manifest conflict: {stem} in both {tier_map[stem]} and SEEN_DIAGNOSTIC"
                )
            tier_map[stem] = "SEEN_DIAGNOSTIC"

    return tier_map


def classify_workload(app_key: str, tier_map: Mapping[str, str]) -> Tuple[str, str]:
    stem = resolve_tq_stem(app_key)
    if stem not in tier_map:
        raise ValueError(
            f"Unclassified workload '{app_key}' (resolved stem '{stem}'): "
            f"not present in preregistration_manifest.json (known={sorted(tier_map)})"
        )
    return stem, tier_map[stem]


def _lane_names(br_lane: str, sscc_lane: str) -> Tuple[Tuple[str, ...], Tuple[str, ...]]:
    br_candidates = (
        ("talqor_llvm_br_adaptive", "br_adaptive")
        if br_lane == "adaptive"
        else ("talqor_llvm_br_fixed", "br_fixed")
    )
    sscc_candidates = (
        ("talqor_llvm_sscc", "sscc")
        if sscc_lane == "sscc"
        else ("talqor_llvm_sscc_fvs", "sscc_fvs")
    )
    return br_candidates, sscc_candidates


def _pick_first_key(mapping: Mapping[str, object], candidates: Sequence[str]) -> Optional[str]:
    for k in candidates:
        if k in mapping:
            return k
    return None


def _get_num(d: Mapping[str, object], keys: Sequence[str], default: Optional[float] = None) -> Optional[float]:
    for k in keys:
        if k in d and d[k] is not None:
            v = d[k]
            if isinstance(v, bool):
                continue
            return float(v)
    return default


def _require_num(d: Mapping[str, object], keys: Sequence[str], context: str) -> float:
    val = _get_num(d, keys, None)
    if val is None or not math.isfinite(val):
        raise ValueError(f"{context}: missing/non-finite counter key(s) {list(keys)}")
    return val


def _params_key(params: object) -> Tuple[object, ...]:
    if isinstance(params, (list, tuple)):
        return tuple(params)
    if isinstance(params, Mapping):
        return tuple(sorted((str(k), v) for k, v in params.items()))
    return (params,)


def _short_params_str(params: object, params_label: str = "") -> str:
    if params_label:
        return params_label.replace(" ", "")
    if isinstance(params, (list, tuple)):
        return ",".join(str(x) for x in params)
    if isinstance(params, Mapping):
        return ",".join(f"{k}={params[k]}" for k in params)
    return str(params)


def extract_features_from_counters(
    br_ctr: Mapping[str, object],
    sscc_ctr: Mapping[str, object],
    sscc_none_ctr: Optional[Mapping[str, object]] = None,
    *,
    context: str,
) -> Tuple[Dict[str, float], Dict[str, object]]:
    """Extract exact Phase 6D feature vector & honesty metadata from Phase 6A.7 counters."""
    # D_nz: exact non-zero decrefs (cycle-capable + acyclic).
    d_nz = _get_num(br_ctr, ("arc_decref_nonzero",), None)
    if d_nz is None:
        cyc = _get_num(br_ctr, ("decref_nonzero_cycle_capable",), None)
        acy = _get_num(br_ctr, ("decref_nonzero_acyclic",), None)
        if cyc is not None and acy is not None:
            d_nz = cyc + acy
        else:
            raise ValueError(f"{context}: missing arc_decref_nonzero on BR lane")

    p_enq = _require_num(br_ctr, ("purple_enqueued",), f"{context}:BR")

    s_full = _require_num(
        sscc_ctr,
        ("sscc_dyn_barriers_executed", "witness_checks"),
        f"{context}:SSCC",
    )

    # Dynamic elision S & e: prefer exact `--sscc-elision=none` counter run.
    e_note = ""
    if sscc_none_ctr is not None:
        s_none = _get_num(sscc_none_ctr, ("sscc_dyn_barriers_executed", "witness_checks"), None)
        if s_none is None:
            raise ValueError(f"{context}: sscc_no_elision counters missing sscc_dyn_barriers_executed")
        s_tot = float(s_none)
        if s_tot > 0.0:
            raw_e = 1.0 - (s_full / s_tot)
            if raw_e < 0.0:
                # Non-determinism or mismatched args can push S_full slightly above S_none.
                if raw_e < -0.05:
                    raise ValueError(
                        f"{context}: dynamic elision S_full={s_full} >> S_none={s_tot} (e={raw_e:.3f})"
                    )
                e_note = f"clamped_raw_e={raw_e:.4f}"
                e_dyn = 0.0
                s_tot = s_full
            else:
                e_dyn = min(1.0, raw_e)
        else:
            e_dyn = 0.0
        e_source = "dynamic_elision_ablation"
    else:
        elim = _get_num(sscc_ctr, ("sscc_barriers_eliminated_total",), None)
        total_static = _get_num(sscc_ctr, ("sscc_barriers_total",), None)
        if elim is not None and total_static is not None and total_static > 0.0:
            e_stat = max(0.0, min(1.0, elim / total_static))
            if e_stat < 1.0:
                s_tot = s_full / (1.0 - e_stat)
                e_dyn = e_stat
                e_source = "static_fallback"
            elif s_full == 0.0:
                s_tot = 0.0
                e_dyn = 1.0
                e_source = "static_fallback"
            else:
                s_tot = s_full
                e_dyn = 0.0
                e_source = "zero_none_unavailable"
                e_note = "static_e=1_with_nonzero_s_full"
        else:
            s_tot = s_full
            e_dyn = 0.0
            e_source = "zero_none_unavailable"

    i_w = _get_num(
        sscc_ctr,
        ("sscc_witnesses_inserted", "sscc_witness_inserted", "witness_insertions"),
        None,
    )
    if i_w is None:
        raise ValueError(f"{context}: missing sscc_witnesses_inserted on SSCC lane")

    br_v = _require_num(br_ctr, ("total_nodes_visited",), f"{context}:BR")
    br_e = _require_num(br_ctr, ("total_edges_visited",), f"{context}:BR")
    ss_v = _require_num(sscc_ctr, ("total_nodes_visited",), f"{context}:SSCC")
    ss_e = _require_num(sscc_ctr, ("total_edges_visited",), f"{context}:SSCC")
    w_br = br_v + br_e
    w_sscc = ss_v + ss_e

    m_w = _get_num(sscc_ctr, ("sscc_witness_maint_ops",), None)
    if m_w is None:
        m_w = sum(
            _get_num(sscc_ctr, (k,), 0.0) or 0.0
            for k in (
                "sscc_witness_promotions",
                "sscc_witness_acyclic_discards",
                "sscc_witness_compressed_discards",
                "sscc_witness_removed_from_old",
            )
        )

    f_minor = _get_num(sscc_ctr, ("sscc_minor_collects",), 0.0) or 0.0
    f_major = _get_num(sscc_ctr, ("sscc_major_collects",), 0.0) or 0.0
    f_sscc = _get_num(sscc_ctr, ("gc_collects",), f_minor + f_major) or 0.0
    f_br = _get_num(br_ctr, ("gc_collects",), 0.0) or 0.0

    # Honest inline fast-path accounting flag (Phase 6C unified patch #111 gates
    # inline barrier/decref emission on `inline_arc_fast_paths`).
    inline_exact = bool(
        (br_ctr.get("inline_fastpaths_exact") is True or br_ctr.get("inline_arc_fast_paths_disabled") is True)
        and (
            sscc_ctr.get("inline_fastpaths_exact") is True
            or sscc_ctr.get("inline_arc_fast_paths_disabled") is True
        )
    )

    features: Dict[str, float] = {
        "D_nz": float(d_nz),
        "P_enq": float(p_enq),
        "S": float(s_tot),
        "e": float(e_dyn),
        "I_W": float(i_w),
        "W_scan_BR": float(w_br),
        "W_scan_SSCC": float(w_sscc),
        "M_W": float(m_w),
        "F_minor": float(f_minor),
        "F_major": float(f_major),
        "F": float(f_sscc),
        "F_BR": float(f_br),
    }

    meta: Dict[str, object] = {
        "e_source": e_source,
        "S_full_executed": float(s_full),
        "inline_fastpaths_exact": inline_exact,
        "gc_midrun_collects_br": _get_num(br_ctr, ("gc_midrun_collects",), None),
        "gc_exit_collects_br": _get_num(br_ctr, ("gc_exit_cleanup_collects",), None),
        "gc_midrun_collects_sscc": _get_num(sscc_ctr, ("gc_midrun_collects",), None),
        "gc_exit_collects_sscc": _get_num(sscc_ctr, ("gc_exit_cleanup_collects",), None),
        "gc_midrun_time_ns_br": _get_num(br_ctr, ("gc_midrun_time_ns",), None),
        "gc_exit_time_ns_br": _get_num(br_ctr, ("gc_exit_cleanup_time_ns",), None),
        "gc_midrun_time_ns_sscc": _get_num(sscc_ctr, ("gc_midrun_time_ns",), None),
        "gc_exit_time_ns_sscc": _get_num(sscc_ctr, ("gc_exit_cleanup_time_ns",), None),
        "sscc_purple_enqueued": _get_num(sscc_ctr, ("purple_enqueued",), None),
    }
    if e_note:
        meta["e_note"] = e_note
    return features, meta


def _load_elision_none_index(elision_json: Optional[Path]) -> Dict[Tuple[str, Tuple[object, ...]], Mapping[str, object]]:
    """Index optional `--sscc-elision=none` counter dicts by `(tq_stem, params_key)`."""
    idx: Dict[Tuple[str, Tuple[object, ...]], Mapping[str, object]] = {}
    if elision_json is None:
        return idx
    payload = json.loads(elision_json.read_text(encoding="utf-8"))
    if isinstance(payload.get("cases"), list):
        for case in payload["cases"]:
            ctrs = case.get("counters") or {}
            c_none = ctrs.get("sscc_no_elision")
            if isinstance(c_none, Mapping):
                stem = resolve_tq_stem(str(case.get("app_id") or case.get("app") or ""))
                pk = _params_key(case.get("params") or ())
                idx[(stem, pk)] = c_none
    if isinstance(payload.get("counter_rows"), list):
        for row in payload["counter_rows"]:
            lane = str(row.get("lane") or row.get("config") or "")
            if "no_elision" in lane or "elision_none" in lane:
                c = row.get("counters")
                if isinstance(c, Mapping):
                    stem = resolve_tq_stem(str(row.get("app") or row.get("slug") or ""))
                    pk = _params_key(row.get("params") or ())
                    idx[(stem, pk)] = c
    if isinstance(payload.get("records"), Mapping):
        for key, c in payload["records"].items():
            if isinstance(c, Mapping):
                stem = resolve_tq_stem(str(key))
                idx[(stem, ())] = c
    return idx


def _ci_spans_one(ci: Optional[Tuple[float, float]]) -> bool:
    if ci is None:
        return False
    lo, hi = ci
    return lo <= 1.0 <= hi


def _build_record(
    *,
    rec_id: str,
    stem: str,
    tier: str,
    source_kind: str,
    params_key: Tuple[object, ...],
    params_label: str,
    obs_br_ms: float,
    obs_sscc_ms: float,
    ci95: Optional[Tuple[float, float]],
    features: Dict[str, float],
    feat_meta: Dict[str, object],
    sweep_info: Optional[Tuple[str, float]] = None,
    br_lane_used: str,
    sscc_lane_used: str,
) -> Tuple[Tuple[str, Tuple[object, ...]], Dict[str, object]]:
    if not (math.isfinite(obs_br_ms) and obs_br_ms > 0.0 and math.isfinite(obs_sscc_ms) and obs_sscc_ms > 0.0):
        raise ValueError(f"{rec_id}: invalid timings obs_br_ms={obs_br_ms}, obs_sscc_ms={obs_sscc_ms}")
    rec: Dict[str, object] = {
        "id": rec_id,
        "app_stem": stem,
        "tier": tier,
        "source_kind": source_kind,
        "params_label": params_label,
        "br_lane": br_lane_used,
        "sscc_lane": sscc_lane_used,
        "obs_T_BR_ns": float(obs_br_ms) * 1.0e6,
        "obs_T_SSCC_ns": float(obs_sscc_ms) * 1.0e6,
        "obs_br_ms": float(obs_br_ms),
        "obs_sscc_ms": float(obs_sscc_ms),
        "obs_ratio_ci95": [float(ci95[0]), float(ci95[1])] if ci95 is not None else None,
        "obs_ratio_ci_spans_1": _ci_spans_one(ci95),
        "inline_fastpaths_exact": bool(feat_meta["inline_fastpaths_exact"]),
        "e_source": str(feat_meta["e_source"]),
        "features": features,
        "diagnostics": feat_meta,
    }
    if stem in HIGHLIGHT_BY_STEM:
        rec["highlight"] = HIGHLIGHT_BY_STEM[stem]
    if sweep_info is not None:
        rec["sweep_id"] = sweep_info[0]
        rec["sweep_param"] = float(sweep_info[1])
    return (stem, params_key), rec


def _infer_sweep_from_params(stem: str, params: object) -> Optional[Tuple[str, float]]:
    if stem == "quad_edge_delaunay":
        if isinstance(params, (list, tuple)) and len(params) == 4:
            init_s, batch_s, surv, epochs = params
            return (f"quad_edge_surv_{init_s}_{batch_s}_{epochs}", float(surv))
        if isinstance(params, Mapping) and "survival_pct" in params:
            return (
                f"quad_edge_surv_{params.get('initial_sites')}_{params.get('batch_sites')}_{params.get('epochs')}",
                float(params["survival_pct"]),
            )
    if stem == "ir_opt_engine":
        if isinstance(params, (list, tuple)) and len(params) == 4:
            n_val, rho, surv, epochs = params
            return (f"ir_opt_rho_{n_val}_{surv}_{epochs}", float(rho))
        if isinstance(params, Mapping) and ("rho" in params or "rho_write_pct" in params):
            rho = params.get("rho_write_pct", params.get("rho"))
            return (
                f"ir_opt_rho_{params.get('N', params.get('n'))}_{params.get('survival_pct')}_{params.get('epochs')}",
                float(rho),
            )
    return None


def ingest_external_json(
    path: Path,
    tier_map: Mapping[str, str],
    elision_idx: Mapping[Tuple[str, Tuple[object, ...]], Mapping[str, object]],
    *,
    br_lane: str,
    sscc_lane: str,
) -> Dict[Tuple[str, Tuple[object, ...]], Dict[str, object]]:
    """Ingest `run_real_app_external.py` schema (`timing_groups` + `counter_rows`)."""
    payload = json.loads(path.read_text(encoding="utf-8"))
    if "timing_groups" not in payload:
        raise ValueError(f"{path}: expected 'timing_groups' key (run_real_app_external.py schema)")
    br_cands, sscc_cands = _lane_names(br_lane, sscc_lane)

    # Index counter rows by (app, params_key, lane).
    ctr_index: Dict[Tuple[str, Tuple[object, ...], str], Mapping[str, object]] = {}
    for crow in payload.get("counter_rows") or []:
        c = crow.get("counters")
        if not isinstance(c, Mapping):
            continue
        app = str(crow.get("app") or "")
        pk = _params_key(crow.get("params") or ())
        lane = str(crow.get("lane") or "")
        ctr_index[(app, pk, lane)] = c

    out: Dict[Tuple[str, Tuple[object, ...]], Dict[str, object]] = {}
    for grp in payload["timing_groups"]:
        app = str(grp["app"])
        stem, tier = classify_workload(app, tier_map)
        params = grp.get("params") or []
        pk = _params_key(params)
        plabel = str(grp.get("params_label") or _short_params_str(params))
        lanes = grp.get("lanes") or {}

        br_key = _pick_first_key(lanes, br_cands)
        sscc_key = _pick_first_key(lanes, sscc_cands)
        if br_key is None or sscc_key is None:
            raise ValueError(
                f"{path}: group {app}({plabel}) missing BR ({br_cands}) or SSCC ({sscc_cands}) lane; "
                f"present={sorted(lanes)}"
            )

        obs_br_ms = float(lanes[br_key]["summary"]["geomean_ms"])
        obs_sscc_ms = float(lanes[sscc_key]["summary"]["geomean_ms"])

        vs_br = lanes[sscc_key].get("vs_br_adaptive") if br_lane == "adaptive" else None
        ci95: Optional[Tuple[float, float]] = None
        if isinstance(vs_br, Mapping):
            lo = _get_num(vs_br, ("boot_ci95_low", "t_ci95_low"), None)
            hi = _get_num(vs_br, ("boot_ci95_high", "t_ci95_high"), None)
            if lo is not None and hi is not None and math.isfinite(lo) and math.isfinite(hi):
                ci95 = (float(lo), float(hi))

        br_ctr = ctr_index.get((app, pk, br_key))
        sscc_ctr = ctr_index.get((app, pk, sscc_key))
        if br_ctr is None or sscc_ctr is None:
            raise ValueError(
                f"{path}: missing counter_rows for {app}({plabel}) lanes ({br_key}, {sscc_key})"
            )
        none_ctr = (
            ctr_index.get((app, pk, "talqor_llvm_sscc_no_elision"))
            or elision_idx.get((stem, pk))
            or elision_idx.get((stem, ()))
        )

        rec_id = f"{stem}({plabel.replace(' ', '')})" if plabel else stem
        feats, fmeta = extract_features_from_counters(br_ctr, sscc_ctr, none_ctr, context=rec_id)
        dedup_key, rec = _build_record(
            rec_id=rec_id,
            stem=stem,
            tier=tier,
            source_kind="external_json",
            params_key=pk,
            params_label=plabel,
            obs_br_ms=obs_br_ms,
            obs_sscc_ms=obs_sscc_ms,
            ci95=ci95,
            features=feats,
            feat_meta=fmeta,
            sweep_info=_infer_sweep_from_params(stem, params),
            br_lane_used=br_key,
            sscc_lane_used=sscc_key,
        )
        out[dedup_key] = rec
    return out


def ingest_n30_json(
    path: Path,
    tier_map: Mapping[str, str],
    elision_idx: Mapping[Tuple[str, Tuple[object, ...]], Mapping[str, object]],
    *,
    br_lane: str,
    sscc_lane: str,
    include_awfy: bool = False,
) -> Dict[Tuple[str, Tuple[object, ...]], Dict[str, object]]:
    """Ingest `run_phase6c_n30.py` schema (`cases` with `lanes`, `paired_comparisons`, `counters`)."""
    payload = json.loads(path.read_text(encoding="utf-8"))
    if "cases" not in payload or not isinstance(payload["cases"], list):
        raise ValueError(f"{path}: expected 'cases' list (run_phase6c_n30.py schema)")
    br_cands, sscc_cands = _lane_names(br_lane, sscc_lane)

    out: Dict[Tuple[str, Tuple[object, ...]], Dict[str, object]] = {}
    for case in payload["cases"]:
        fam = str(case.get("family") or "")
        if fam == "awfy" and not include_awfy:
            continue
        app_id = str(case.get("app_id") or "")
        stem, tier = classify_workload(app_id, tier_map)
        params = case.get("params") or {}
        pk = _params_key(params)
        plabel = _short_params_str(params)
        label = str(case.get("label") or f"{stem}({plabel})")
        lanes = case.get("lanes") or {}
        ctrs = case.get("counters") or {}

        br_key = _pick_first_key(lanes, br_cands)
        sscc_key = _pick_first_key(lanes, sscc_cands)
        if br_key is None or sscc_key is None:
            raise ValueError(
                f"{path}: case {label} missing BR ({br_cands}) or SSCC ({sscc_cands}) lane; "
                f"present={sorted(lanes)}"
            )

        obs_br_ms = float(lanes[br_key]["geomean_ms"])
        obs_sscc_ms = float(lanes[sscc_key]["geomean_ms"])

        cmp_key = f"{sscc_key}_over_{br_key}"
        cmp_d = (case.get("paired_comparisons") or {}).get(cmp_key)
        ci95: Optional[Tuple[float, float]] = None
        if isinstance(cmp_d, Mapping):
            pr = cmp_d.get("paired_ratio_cand_over_base")
            if isinstance(pr, Mapping):
                bounds = pr.get("ci95_bootstrap_bca") or pr.get("ci95_log_t")
                if isinstance(bounds, (list, tuple)) and len(bounds) == 2:
                    lo, hi = float(bounds[0]), float(bounds[1])
                    if math.isfinite(lo) and math.isfinite(hi):
                        ci95 = (lo, hi)

        br_ctr = ctrs.get(br_key)
        sscc_ctr = ctrs.get(sscc_key)
        if not isinstance(br_ctr, Mapping) or not isinstance(sscc_ctr, Mapping):
            raise ValueError(f"{path}: case {label} missing counters for ({br_key}, {sscc_key})")
        none_ctr = (
            ctrs.get("sscc_no_elision")
            if isinstance(ctrs.get("sscc_no_elision"), Mapping)
            else (elision_idx.get((stem, pk)) or elision_idx.get((stem, ())))
        )

        # Keep concise, readable IDs for TikZ phase-diagram labels.
        rec_id = f"{stem}({plabel})" if (plabel and len(plabel) <= 28) else label
        feats, fmeta = extract_features_from_counters(br_ctr, sscc_ctr, none_ctr, context=rec_id)
        dedup_key, rec = _build_record(
            rec_id=rec_id,
            stem=stem,
            tier=tier,
            source_kind="n30_json",
            params_key=pk,
            params_label=plabel,
            obs_br_ms=obs_br_ms,
            obs_sscc_ms=obs_sscc_ms,
            ci95=ci95,
            features=feats,
            feat_meta=fmeta,
            sweep_info=_infer_sweep_from_params(stem, params),
            br_lane_used=br_key,
            sscc_lane_used=sscc_key,
        )
        out[dedup_key] = rec
    return out


def ingest_scale_json(
    path: Path,
    tier_map: Mapping[str, str],
    elision_idx: Mapping[Tuple[str, Tuple[object, ...]], Mapping[str, object]],
    *,
    br_lane: str,
    sscc_lane: str,
    profile: Optional[str] = None,
) -> Dict[Tuple[str, Tuple[object, ...]], Dict[str, object]]:
    """Ingest `bench/scale/results/scale_latest.json` (`timing_rows` + `counter_rows`)."""
    payload = json.loads(path.read_text(encoding="utf-8"))
    if "timing_rows" not in payload or "counter_rows" not in payload:
        raise ValueError(f"{path}: expected 'timing_rows' and 'counter_rows' (scale_latest.json schema)")
    br_cands, sscc_cands = _lane_names(br_lane, sscc_lane)

    if profile is None:
        meta = payload.get("meta") or {}
        profile = str(meta.get("primary_profile") or "") or None

    timing_idx: Dict[Tuple[str, int, int, str], float] = {}
    for row in payload["timing_rows"]:
        if profile and row.get("profile") and str(row["profile"]) != profile:
            continue
        slug = str(row["slug"])
        n_val = int(row["n"])
        extra = int(row["extra"])
        cfg = str(row["config"])
        phases = row.get("phases") or {}
        tot = phases.get("total")
        if isinstance(tot, Mapping):
            # scale_latest.json stores phase times in microseconds (median_us / geomean_us) or ms.
            if "geomean_ms" in tot:
                ms = float(tot["geomean_ms"])
            elif "median_ms" in tot:
                ms = float(tot["median_ms"])
            elif "geomean_us" in tot:
                ms = float(tot["geomean_us"]) / 1000.0
            elif "median_us" in tot:
                ms = float(tot["median_us"]) / 1000.0
            elif "median" in tot:
                ms = float(tot["median"]) / 1000.0
            else:
                continue
            timing_idx[(slug, n_val, extra, cfg)] = ms

    ctr_idx: Dict[Tuple[str, int, int, str], Mapping[str, object]] = {}
    for crow in payload["counter_rows"]:
        c = crow.get("counters")
        if isinstance(c, Mapping):
            ctr_idx[(str(crow["slug"]), int(crow["n"]), int(crow["extra"]), str(crow["config"]))] = c

    combos = sorted({(s, n, ex) for (s, n, ex, _) in timing_idx})
    out: Dict[Tuple[str, Tuple[object, ...]], Dict[str, object]] = {}
    for slug, n_val, extra in combos:
        br_key = next((c for c in br_cands if (slug, n_val, extra, c) in timing_idx), None)
        sscc_key = next((c for c in sscc_cands if (slug, n_val, extra, c) in timing_idx), None)
        if br_key is None or sscc_key is None:
            continue
        br_ctr = ctr_idx.get((slug, n_val, extra, br_key))
        sscc_ctr = ctr_idx.get((slug, n_val, extra, sscc_key))
        if br_ctr is None or sscc_ctr is None:
            continue
        stem, tier = classify_workload(slug, tier_map)
        pk: Tuple[object, ...] = (("N", n_val), ("extra", extra))
        plabel = f"N={n_val},extra={extra}"
        none_ctr = elision_idx.get((stem, pk)) or elision_idx.get((stem, ()))
        rec_id = f"{stem}(N={n_val})"
        feats, fmeta = extract_features_from_counters(br_ctr, sscc_ctr, none_ctr, context=rec_id)
        dedup_key, rec = _build_record(
            rec_id=rec_id,
            stem=stem,
            tier=tier,
            source_kind="scale_json",
            params_key=pk,
            params_label=plabel,
            obs_br_ms=timing_idx[(slug, n_val, extra, br_key)],
            obs_sscc_ms=timing_idx[(slug, n_val, extra, sscc_key)],
            ci95=None,
            features=feats,
            feat_meta=fmeta,
            br_lane_used=br_key,
            sscc_lane_used=sscc_key,
        )
        out[dedup_key] = rec
    return out


def ingest_ir_opt_json(
    path: Path,
    tier_map: Mapping[str, str],
    elision_idx: Mapping[Tuple[str, Tuple[object, ...]], Mapping[str, object]],
    *,
    br_lane: str,
    sscc_lane: str,
) -> Dict[Tuple[str, Tuple[object, ...]], Dict[str, object]]:
    """Ingest `bench/real_app/results/real_app_latest.json` (`timing_rows` + `counter_rows`)."""
    payload = json.loads(path.read_text(encoding="utf-8"))
    if "timing_rows" not in payload or "counter_rows" not in payload:
        raise ValueError(f"{path}: expected 'timing_rows' and 'counter_rows' (real_app_latest.json schema)")
    br_cands, sscc_cands = _lane_names(br_lane, sscc_lane)
    stem, tier = classify_workload("ir_opt_engine", tier_map)

    timing_idx: Dict[Tuple[int, int, int, int, str], float] = {}
    for row in payload["timing_rows"]:
        key = (int(row["n"]), int(row["rho_write_pct"]), int(row["survival_pct"]), int(row["epochs"]), str(row["lane"]))
        timing_idx[key] = float(row["total_median_ms"])

    ctr_idx: Dict[Tuple[int, int, int, int, str], Mapping[str, object]] = {}
    for crow in payload["counter_rows"]:
        c = crow.get("counters")
        if isinstance(c, Mapping):
            key = (int(crow["n"]), int(crow["rho_write_pct"]), int(crow["survival_pct"]), int(crow["epochs"]), str(crow["lane"]))
            ctr_idx[key] = c

    combos = sorted({(k[0], k[1], k[2], k[3]) for k in timing_idx})
    out: Dict[Tuple[str, Tuple[object, ...]], Dict[str, object]] = {}
    for n_val, rho, surv, epochs in combos:
        br_key = next((c for c in br_cands if (n_val, rho, surv, epochs, c) in timing_idx), None)
        sscc_key = next((c for c in sscc_cands if (n_val, rho, surv, epochs, c) in timing_idx), None)
        if br_key is None or sscc_key is None:
            continue
        br_ctr = ctr_idx.get((n_val, rho, surv, epochs, br_key))
        sscc_ctr = ctr_idx.get((n_val, rho, surv, epochs, sscc_key))
        if br_ctr is None or sscc_ctr is None:
            continue
        pk: Tuple[object, ...] = (("N", n_val), ("epochs", epochs), ("rho", rho), ("survival_pct", surv))
        plabel = f"N={n_val},rho={rho},s={surv},e={epochs}"
        none_ctr = elision_idx.get((stem, pk)) or elision_idx.get((stem, ()))
        rec_id = f"ir_opt_engine({n_val},{rho},{surv},{epochs})"
        feats, fmeta = extract_features_from_counters(br_ctr, sscc_ctr, none_ctr, context=rec_id)
        dedup_key, rec = _build_record(
            rec_id=rec_id,
            stem=stem,
            tier=tier,
            source_kind="ir_opt_json",
            params_key=pk,
            params_label=plabel,
            obs_br_ms=timing_idx[(n_val, rho, surv, epochs, br_key)],
            obs_sscc_ms=timing_idx[(n_val, rho, surv, epochs, sscc_key)],
            ci95=None,
            features=feats,
            feat_meta=fmeta,
            sweep_info=_infer_sweep_from_params(stem, (n_val, rho, surv, epochs)),
            br_lane_used=br_key,
            sscc_lane_used=sscc_key,
        )
        out[dedup_key] = rec
    return out


def classify_regime(alpha_raw: object, beta_raw: object, *, delta: float = DEFAULT_PHASE_BAND_DELTA) -> str:
    a = float(alpha_raw)  # type: ignore[arg-type]
    b = float(beta_raw)   # type: ignore[arg-type]
    if (math.isinf(a) and a > 0.0) or (math.isfinite(a) and math.isfinite(b) and b < 1.0 + a - delta):
        return "I (SSCC)"
    if (math.isinf(a) and a < 0.0) or (math.isfinite(a) and math.isfinite(b) and b > 1.0 + a + delta):
        return "III (Degrad)"
    return "II/Cross"


def render_markdown_report(result: Mapping[str, object]) -> str:
    lines: List[str] = [
        f"# Phase 6D Out-of-Sample Cost-Model Blind-Test Report ({result.get('platform')})",
        "",
        f"- **Generated (UTC)**: `{result.get('generated_utc')}`",
        f"- **Schema**: `{result.get('schema_version')}`",
        f"- **Driver**: `{result.get('driver')}`",
        f"- **Calibration SHA-256**: `{result.get('calibration_sha256')}`",
        f"- **Manifest SHA-256 checks passed**: `{sum(1 for h in (result.get('hash_checks') or []) if h.get('ok'))}/{len(result.get('hash_checks') or [])}`",
        f"- **Inline fast-paths all exact**: `{result.get('inline_fastpaths_all_exact')}`",
        f"- **Elision source breakdown**: `{result.get('elision_source_counts')}`",
        "",
        "## Tier Accuracy Summary (Zero-Data-Leakage Out-of-Sample Evaluation)",
        "",
        "| Tier | Records ($m$) | Unique Apps | MAPE Ratio (%) | $R^2_{\\log}$ | log-RMSE | Acc All / Non-Tie | Macro-F1 | Regret Mean / Max (%) |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    ts = result.get("tier_scores") or {}
    uniq = result.get("tier_unique_app_counts") or {}
    for tkey in ("HELD_OUT_BLIND", "EXTERNAL_REMAINING", "ALL_EXTERNAL", "SEEN_DIAGNOSTIC"):
        sc = ts.get(tkey) if isinstance(ts, Mapping) else None
        if not isinstance(sc, Mapping) or int(sc.get("count", 0)) == 0:
            continue
        r2_s = f"{float(sc['r2_log_ratio']):.3f}" if sc.get("r2_log_ratio") is not None else "N/A"
        nt_s = f"{float(sc['selection_accuracy_nontie_pct']):.1f}%" if sc.get("selection_accuracy_nontie_pct") is not None else "N/A"
        lines.append(
            f"| `{tkey}` | {sc['count']} | {uniq.get(tkey, '?')} | "
            f"{float(sc['mape_ratio_pct']):.2f}% | {r2_s} | {float(sc['log_ratio_rmse']):.3f} | "
            f"{float(sc['selection_accuracy_all_pct']):.1f}% / {nt_s} | {float(sc['macro_f1']):.3f} | "
            f"{float(sc['mean_oracle_regret_pct']):.2f}% / {float(sc['max_oracle_regret_pct']):.2f}% |"
        )

    grades = result.get("primary_blind_grades") or {}
    if isinstance(grades, Mapping) and grades:
        lines.extend([
            "",
            "## Primary Pre-Registered Grades (`HELD_OUT_BLIND`)",
            "",
            "| Metric | Grade |",
            "|---|---|",
        ])
        for k, v in grades.items():
            lines.append(f"| `{k}` | **{v}** |")

    lines.extend([
        "",
        "## Per-Workload Phase Coordinates & Predictions",
        "",
        "| Workload | Tier | $e$ (`src`) | $\\alpha$ | $\\beta$ | Obs Ratio | 95% CI | Pred Ratio | Regime | Winner Match |",
        "|---|---|---|---:|---:|---:|---|---:|---|---|",
    ])
    for rec in result.get("enriched_records") or []:
        if not isinstance(rec, Mapping):
            continue
        feats = rec.get("features") or {}
        e_val = float(feats["e"]) if isinstance(feats, Mapping) and "e" in feats else 0.0
        a_raw = rec.get("alpha", 0.0)
        b_raw = rec.get("beta", 0.0)
        a_s = str(a_raw) if isinstance(a_raw, str) else f"{float(a_raw):.3f}"
        b_s = str(b_raw) if isinstance(b_raw, str) else f"{float(b_raw):.3f}"
        obs_r = float(rec["obs_ratio"])
        pred_r_raw = rec["pred_ratio"]
        pred_r = float(pred_r_raw)
        ci = rec.get("obs_ratio_ci95")
        ci_s = f"[{float(ci[0]):.3f}, {float(ci[1]):.3f}]" if isinstance(ci, list) and len(ci) == 2 else "N/A"
        win_ok = "YES" if ((obs_r < 1.0) == (pred_r < 1.0)) else "NO"
        lines.append(
            f"| `{rec['id']}` | `{rec['tier']}` | {e_val:.3f} (`{rec.get('e_source')}`) | "
            f"{a_s} | {b_s} | {obs_r:.3f}x | {ci_s} | {pred_r:.3f}x | "
            f"{classify_regime(a_raw, b_raw)} | {win_ok} |"
        )

    crossovers = result.get("crossover_reports") or []
    if crossovers:
        lines.extend([
            "",
            "## Parametric Sweep Crossover Accuracy",
            "",
            "| Sweep ID | Obs $x^*$ | Pred $x^*$ | Abs Error | Norm Error (%) |",
            "|---|---:|---:|---:|---:|",
        ])
        for cw in crossovers:
            ox = f"{float(cw['obs_crossover']):.2f}" if cw.get("obs_crossover") is not None else "none"
            px = f"{float(cw['pred_crossover']):.2f}" if cw.get("pred_crossover") is not None else "none"
            ae = f"{float(cw['abs_error']):.2f}" if cw.get("abs_error") is not None else "N/A"
            ne = f"{float(cw['norm_error_pct']):.2f}%" if cw.get("norm_error_pct") is not None else "N/A"
            lines.append(f"| `{cw['sweep_id']}` | {ox} | {px} | {ae} | {ne} |")

    lines.append("")
    return "\n".join(lines)


def run_evaluation(
    *,
    platform_name: str,
    manifest_path: Path,
    calibrated_path: Path,
    repo_root: Optional[Path],
    external_json: Optional[Path] = None,
    n30_json: Optional[Path] = None,
    scale_json: Optional[Path] = None,
    ir_opt_json: Optional[Path] = None,
    elision_json: Optional[Path] = None,
    br_lane: str = "adaptive",
    sscc_lane: str = "sscc",
    scale_profile: Optional[str] = None,
    include_awfy: bool = False,
) -> Dict[str, object]:
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    calibrated = json.loads(calibrated_path.read_text(encoding="utf-8"))
    tier_map = build_tier_map_from_manifest(manifest)
    elision_idx = _load_elision_none_index(elision_json)

    merged: Dict[Tuple[str, Tuple[object, ...]], Dict[str, object]] = {}
    input_sources: List[Dict[str, str]] = [
        {"kind": "manifest", "path": str(manifest_path), "sha256": sha256_file(manifest_path)},
        {"kind": "calibrated", "path": str(calibrated_path), "sha256": sha256_file(calibrated_path)},
    ]
    if elision_json is not None:
        input_sources.append({"kind": "elision_none", "path": str(elision_json), "sha256": sha256_file(elision_json)})

    # Precedence order: scale/ir_opt -> external -> n30 (highest statistical power wins on dupes).
    if scale_json is not None:
        input_sources.append({"kind": "scale_json", "path": str(scale_json), "sha256": sha256_file(scale_json)})
        merged.update(
            ingest_scale_json(
                scale_json, tier_map, elision_idx, br_lane=br_lane, sscc_lane=sscc_lane, profile=scale_profile
            )
        )
    if ir_opt_json is not None:
        input_sources.append({"kind": "ir_opt_json", "path": str(ir_opt_json), "sha256": sha256_file(ir_opt_json)})
        merged.update(
            ingest_ir_opt_json(ir_opt_json, tier_map, elision_idx, br_lane=br_lane, sscc_lane=sscc_lane)
        )
    if external_json is not None:
        input_sources.append({"kind": "external_json", "path": str(external_json), "sha256": sha256_file(external_json)})
        merged.update(
            ingest_external_json(external_json, tier_map, elision_idx, br_lane=br_lane, sscc_lane=sscc_lane)
        )
    if n30_json is not None:
        input_sources.append({"kind": "n30_json", "path": str(n30_json), "sha256": sha256_file(n30_json)})
        n30_recs = ingest_n30_json(
            n30_json, tier_map, elision_idx, br_lane=br_lane, sscc_lane=sscc_lane, include_awfy=include_awfy
        )
        overridden = set(merged.keys()) & set(n30_recs.keys())
        if overridden:
            print(
                f"[note] n30_json overrides {len(overridden)} duplicate workload case(s): "
                f"{sorted(k[0] for k in overridden)}",
                file=sys.stderr,
            )
        merged.update(n30_recs)

    if not merged:
        raise ValueError("No workload records ingested (provide at least one of --external-json, --n30-json, --scale-json, --ir-opt-json)")

    records = list(merged.values())
    # Drop singleton sweep tags (< 2 points) so single-point apps do not emit degenerate crossover reports.
    sweep_counts: Counter[str] = Counter(str(r["sweep_id"]) for r in records if "sweep_id" in r)
    for r in records:
        if "sweep_id" in r and sweep_counts[str(r["sweep_id"])] < 2:
            r.pop("sweep_id", None)
            r.pop("sweep_param", None)
    result = ebt.evaluate(manifest, calibrated, records, repo_root=repo_root)

    # Compute unique-app counts & instrumentation/elision summary fields.
    uniq_by_tier: Dict[str, set] = {
        "HELD_OUT_BLIND": set(),
        "EXTERNAL_REMAINING": set(),
        "ALL_EXTERNAL": set(),
        "SEEN_DIAGNOSTIC": set(),
    }
    elision_counts: Counter[str] = Counter()
    all_inline_exact = True
    for rec in result["enriched_records"]:  # type: ignore[index]
        stem = str(rec["app_stem"])
        tier = str(rec["tier"])
        uniq_by_tier[tier].add(stem)
        if tier in ("HELD_OUT_BLIND", "EXTERNAL_REMAINING"):
            uniq_by_tier["ALL_EXTERNAL"].add(stem)
        elision_counts[str(rec.get("e_source", "unknown"))] += 1
        if rec.get("inline_fastpaths_exact") is not True:
            all_inline_exact = False
        pr = rec.get("pred_ratio")
        if isinstance(pr, (int, float)) and pr <= 0.0:
            print(
                f"[warn] non-positive pred_ratio={pr} for {rec['id']} (check model saturation or constants)",
                file=sys.stderr,
            )

    result["driver"] = DRIVER_ID
    result["target_platform_arg"] = platform_name
    result["input_sources"] = input_sources
    result["tier_unique_app_counts"] = {k: len(v) for k, v in uniq_by_tier.items()}
    result["inline_fastpaths_all_exact"] = all_inline_exact
    result["elision_source_counts"] = dict(sorted(elision_counts.items()))
    return result


# ---------------------------------------------------------------------------
# Built-in end-to-end self-test (dual-schema + C17 + build_paper renderers)
# ---------------------------------------------------------------------------

def _make_mock_counters(
    *,
    d_nz: int,
    p_enq: int,
    s_full: int,
    i_w: int,
    w_br: int,
    w_sscc: int,
    m_w: int,
    f_minor: int = 1,
    f_major: int = 1,
    elim_total: int = 0,
    total_static: int = 100,
    is_sscc: bool = False,
    inline_exact: bool = True,
) -> Dict[str, object]:
    w = w_sscc if is_sscc else w_br
    v = int(w // 3)
    e = int(w - v)
    return {
        "arc_decref_nonzero": d_nz,
        "decref_nonzero_cycle_capable": d_nz,
        "decref_nonzero_acyclic": 0,
        "purple_enqueued": 0 if is_sscc else p_enq,
        "sscc_dyn_barriers_executed": s_full if is_sscc else 0,
        "sscc_barriers_eliminated_total": elim_total if is_sscc else 0,
        "sscc_barriers_total": total_static if is_sscc else 0,
        "sscc_witnesses_inserted": i_w if is_sscc else 0,
        "total_nodes_visited": v,
        "total_edges_visited": e,
        "sscc_witness_maint_ops": m_w if is_sscc else 0,
        "sscc_minor_collects": f_minor if is_sscc else 0,
        "sscc_major_collects": f_major if is_sscc else 0,
        "gc_collects": (f_minor + f_major) if is_sscc else 2,
        "gc_midrun_collects": 1,
        "gc_exit_cleanup_collects": 1,
        "gc_midrun_time_ns": 1_000_000,
        "gc_exit_cleanup_time_ns": 500_000,
        "inline_fastpaths_exact": inline_exact,
    }


def _synth_obs_ms(
    feats: Mapping[str, float],
    consts: Mapping[str, float],
    base_ms: float,
    noise_factor: float = 1.0,
) -> Tuple[float, float]:
    d_ns, _, _, _ = ebt.predict_delta_ns(feats, consts)
    t_br_ms = base_ms
    t_sscc_ms = max(1.0, (t_br_ms + d_ns / 1.0e6) * noise_factor)
    return t_br_ms, t_sscc_ms


def run_self_test() -> int:
    # Load artifact/verify_claims.py and paper/build_paper.py straight from repo.
    artifact_dir = REPO_ROOT / "artifact"
    paper_dir = REPO_ROOT / "paper"
    for p in (str(artifact_dir), str(paper_dir)):
        if p not in sys.path:
            sys.path.insert(0, p)
    import build_paper  # type: ignore[import-not-found]
    import verify_claims  # type: ignore[import-not-found]

    real_manifest = json.loads(DEFAULT_MANIFEST.read_text(encoding="utf-8"))
    tier_map = build_tier_map_from_manifest(real_manifest)
    blind_stems = sorted(k for k, v in tier_map.items() if v == "HELD_OUT_BLIND")
    assert blind_stems == ["cdcl_watched_sat", "jolden_mst", "jolden_perimeter"], blind_stems
    assert len([k for k, v in tier_map.items() if v == "EXTERNAL_REMAINING"]) == 5

    consts = {
        "c_d_chk": 2.0,
        "c_d_buf": 80.0,
        "c_s_chk": 3.0,
        "c_s_ins": 90.0,
        "c_scan_BR": 12.0,
        "c_scan_SSCC": 18.0,
        "c_maint": 110.0,
    }

    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        # Mirror all 24 real locked manifest files into temp repo root so verify_claims
        # C17 runs with `verify_file_hashes=True` against real repo digests!
        def _mirror(rel: str, src_base: Path) -> None:
            src = src_base / rel
            dst = root / (src.relative_to(REPO_ROOT))
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst)

        for rel in (real_manifest.get("locked_existing_external_apps") or {}):
            _mirror(rel, REPO_ROOT)
        pend = real_manifest["pending_phase6c_external_apps"]
        for grp in (pend["locked_blind_apps"], pend["locked_remaining_new_apps"]):
            for rel in grp:
                _mirror(rel, REPO_ROOT)
        for fname in real_manifest["locked_calibration_kernels"]:
            _mirror(fname, REPO_ROOT / "bench" / "cost_model" / "calibration_micros")

        man_dst = root / "bench" / "cost_model" / "preregistration_manifest.json"
        man_dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(DEFAULT_MANIFEST, man_dst)

        cal_payload = {
            "schema_version": "phase6d_calibrated_constants_v1",
            "platform": "windows_x64_raptor_lake_i7_13700H",
            "calibration_input_file": "cal_win_synth.json",
            "calibration_input_sha256": "a" * 64,
            "zero_data_leakage_verified": True,
            "core_7_constants_ns": consts,
        }
        cal_path = root / "bench" / "cost_model" / "calibrated_win.json"
        cal_path.write_text(json.dumps(cal_payload, indent=2) + "\n", encoding="utf-8", newline="\n")

        # 1. Mock `run_real_app_external.py` schema covering ALL 8 external apps
        # (including 3 HELD_OUT_BLIND apps + quad_edge survival sweep).
        ext_specs = [
            # (app, params, base_ms, noise, d_nz, p_enq, s_none, s_full, i_w, w_br, w_sscc, m_w)
            ("perimeter", [9, 4, 8, 19950303], 120.0, 1.02, 18_000_000, 150_000, 2_000_000, 200_000, 10_000, 100_000, 90_000, 8_000),
            ("mst", [128, 32, 4, 19950302], 180.0, 0.97, 8_000_000, 120_000, 4_000_000, 2_400_000, 40_000, 1_200_000, 900_000, 25_000),
            ("sat", [15, 60, 6, 20010618], 150.0, 1.03, 5_000_000, 80_000, 12_000_000, 9_000_000, 350_000, 500_000, 1_800_000, 120_000),
            ("splay", [1024, 4096, 40000, 19850701], 110.0, 1.01, 14_000_000, 200_000, 3_000_000, 400_000, 20_000, 150_000, 120_000, 10_000),
            ("tsp", [1023, 5, 2, 19950701], 140.0, 0.99, 6_000_000, 100_000, 2_500_000, 1_000_000, 50_000, 700_000, 850_000, 20_000),
            ("pagerank", [1200, 250, 6, 60, 12, 19991101], 210.0, 1.02, 10_000_000, 220_000, 6_000_000, 3_000_000, 100_000, 2_000_000, 1_200_000, 40_000),
            ("health", [5, 600, 19950301], 200.0, 1.01, 22_000_000, 400_000, 5_000_000, 1_500_000, 80_000, 3_000_000, 1_200_000, 30_000),
            ("quad_edge", [600, 250, 10, 6], 160.0, 0.98, 7_000_000, 160_000, 4_000_000, 2_000_000, 90_000, 900_000, 700_000, 30_000),
            ("quad_edge", [600, 250, 50, 6], 180.0, 1.02, 7_000_000, 180_000, 4_500_000, 2_500_000, 140_000, 1_100_000, 1_400_000, 60_000),
            ("quad_edge", [600, 250, 90, 6], 200.0, 1.00, 7_000_000, 200_000, 5_000_000, 3_000_000, 220_000, 1_300_000, 2_600_000, 120_000),
        ]
        timing_groups: List[Dict[str, object]] = []
        counter_rows: List[Dict[str, object]] = []
        for app, params, base_ms, nf, d_nz, p_enq, s_none, s_full, i_w, w_br, w_sscc, m_w in ext_specs:
            f = {"D_nz": d_nz, "P_enq": p_enq, "S": s_none, "e": 1.0 - s_full / s_none, "I_W": i_w, "W_scan_BR": w_br, "W_scan_SSCC": w_sscc, "M_W": m_w}
            br_ms, ss_ms = _synth_obs_ms(f, consts, base_ms, nf)
            ratio = ss_ms / br_ms
            plabel = ",".join(str(x) for x in params)
            timing_groups.append({
                "app": app,
                "params": params,
                "params_label": plabel,
                "lanes": {
                    "talqor_llvm_br_adaptive": {"summary": {"geomean_ms": br_ms}},
                    "talqor_llvm_sscc": {
                        "summary": {"geomean_ms": ss_ms},
                        "vs_br_adaptive": {"ratio_geomean": ratio, "boot_ci95_low": ratio * 0.96, "boot_ci95_high": ratio * 1.04},
                    },
                },
            })
            counter_rows.append({"app": app, "params": params, "params_label": plabel, "lane": "talqor_llvm_br_adaptive", "counters": _make_mock_counters(d_nz=d_nz, p_enq=p_enq, s_full=0, i_w=0, w_br=w_br, w_sscc=0, m_w=0, is_sscc=False)})
            counter_rows.append({"app": app, "params": params, "params_label": plabel, "lane": "talqor_llvm_sscc", "counters": _make_mock_counters(d_nz=d_nz, p_enq=0, s_full=s_full, i_w=i_w, w_br=0, w_sscc=w_sscc, m_w=m_w, elim_total=s_none - s_full, total_static=s_none, is_sscc=True)})
            counter_rows.append({"app": app, "params": params, "params_label": plabel, "lane": "talqor_llvm_sscc_no_elision", "counters": _make_mock_counters(d_nz=d_nz, p_enq=0, s_full=s_none, i_w=i_w, w_br=0, w_sscc=w_sscc, m_w=m_w, elim_total=0, total_static=s_none, is_sscc=True)})

        ext_path = root / "ext_mock.json"
        ext_path.write_text(json.dumps({"timing_groups": timing_groups, "counter_rows": counter_rows}), encoding="utf-8", newline="\n")

        # 2. Mock `run_phase6c_n30.py` schema covering `AcyclicLList` (6.33x highlight, alpha=-inf? no, real BR_scan=0 => +inf or neg),
        # `ir_opt_engine` (1.43x highlight), and one overlapping `health` case to test dedup override!
        n30_specs = [
            # AcyclicLList: BR scan = 0, mut_diff < 0 (SSCC pays barriers) -> let's test small positive w_br for plot readability
            ("scale", "acyclic_llist", {"N": 100000, "extra": 0}, "AcyclicLList(100000)", 40.0, 1.0, 1_000_000, 0, 8_000_000, 8_000_000, 2_000_000, 0, 0, 0),
            ("ir_opt", "ir_opt_engine", {"N": 20000, "rho": 50, "survival_pct": 50, "epochs": 4}, "ir_opt_engine(20000,50,50,4)", 150.0, 1.01, 6_000_000, 100_000, 8_000_000, 6_000_000, 280_000, 800_000, 1_500_000, 90_000),
            ("external", "health", {"max_level": 5, "max_time": 600, "seed": 19950301}, "health(5,600,19950301)", 200.0, 1.00, 22_000_000, 400_000, 5_000_000, 1_500_000, 80_000, 3_000_000, 1_200_000, 30_000),
        ]
        cases: List[Dict[str, object]] = []
        for fam, app_id, params, label, base_ms, nf, d_nz, p_enq, s_none, s_full, i_w, w_br, w_sscc, m_w in n30_specs:
            f = {"D_nz": d_nz, "P_enq": p_enq, "S": s_none, "e": 1.0 - s_full / s_none, "I_W": i_w, "W_scan_BR": w_br, "W_scan_SSCC": w_sscc, "M_W": m_w}
            # Note: evaluate_blind_test emits alpha=-inf when w_br==0 and mut_diff<0.
            # build_paper.render_phase_diagram_tikz expects finite alpha or +inf; use small w_br=50_000 in mock for AcyclicLList
            # OR check positive alpha case for +inf arrow rendering!
            br_ms, ss_ms = _synth_obs_ms(f, consts, base_ms, nf)
            if app_id == "acyclic_llist":
                # Keep finite coordinates for TikZ test parity (6.33x-style high overhead).
                w_br = 1_000_000
                f["W_scan_BR"] = w_br
                br_ms, ss_ms = _synth_obs_ms(f, consts, base_ms, nf)
            ratio = ss_ms / br_ms
            cases.append({
                "family": fam,
                "app_id": app_id,
                "case_id": f"{fam}:{app_id}",
                "label": label,
                "params": params,
                "lanes": {"br_adaptive": {"geomean_ms": br_ms}, "sscc": {"geomean_ms": ss_ms}},
                "paired_comparisons": {
                    "sscc_over_br_adaptive": {
                        "paired_ratio_cand_over_base": {
                            "geomean": ratio,
                            "ci95_bootstrap_bca": [ratio * 0.97, ratio * 1.03],
                        }
                    }
                },
                "counters": {
                    "br_adaptive": _make_mock_counters(d_nz=d_nz, p_enq=p_enq, s_full=0, i_w=0, w_br=w_br, w_sscc=0, m_w=0, is_sscc=False),
                    "sscc": _make_mock_counters(d_nz=d_nz, p_enq=0, s_full=s_full, i_w=i_w, w_br=0, w_sscc=w_sscc, m_w=m_w, elim_total=s_none - s_full, total_static=s_none, is_sscc=True),
                    "sscc_no_elision": _make_mock_counters(d_nz=d_nz, p_enq=0, s_full=s_none, i_w=i_w, w_br=0, w_sscc=w_sscc, m_w=m_w, elim_total=0, total_static=s_none, is_sscc=True),
                },
            })
        n30_path = root / "n30_mock.json"
        n30_path.write_text(json.dumps({"cases": cases}), encoding="utf-8", newline="\n")

        # Run full pipeline end-to-end.
        result = run_evaluation(
            platform_name="windows",
            manifest_path=man_dst,
            calibrated_path=cal_path,
            repo_root=root,
            external_json=ext_path,
            n30_json=n30_path,
        )
        # Strict RFC-8259 check.
        raw_json = json.dumps(result, indent=2, allow_nan=False) + "\n"
        out_json = root / "bench" / "cost_model" / "results" / "cost_model_blind_windows_latest.json"
        out_json.parent.mkdir(parents=True, exist_ok=True)
        out_json.write_text(raw_json, encoding="utf-8", newline="\n")
        md_text = render_markdown_report(result)
        assert "HELD_OUT_BLIND" in md_text and "jolden_mst" in md_text and "quad_edge_surv" in md_text

        # Assert manifest lock coverage = 24/24 and tier counts.
        assert len(result["hash_checks"]) == 24, f"Expected 24 hash checks, got {len(result['hash_checks'])}"  # type: ignore[arg-type]
        assert result["tier_unique_app_counts"]["HELD_OUT_BLIND"] == 3  # type: ignore[index]
        assert result["tier_unique_app_counts"]["ALL_EXTERNAL"] == 8  # type: ignore[index]
        assert result["tier_unique_app_counts"]["SEEN_DIAGNOSTIC"] == 2  # type: ignore[index]
        assert result["inline_fastpaths_all_exact"] is True
        assert result["elision_source_counts"] == {"dynamic_elision_ablation": len(result["enriched_records"])}  # type: ignore[index]
        assert len(result["crossover_reports"]) == 1  # type: ignore[arg-type]

        # Roundtrip 1: `artifact/verify_claims.py` C17 with REAL repo file hashes!
        c17_res = verify_claims.check_c17_cost_model_zero_leakage_and_blind_test(
            {
                "manifest": "bench/cost_model/preregistration_manifest.json",
                "calibrated": "bench/cost_model/calibrated_win.json",
                "blind_eval": "bench/cost_model/results/cost_model_blind_windows_latest.json",
            },
            repo_root=root,
            verify_file_hashes=True,
        )
        assert c17_res["status"] == "PASS", f"C17 failed: {c17_res}"

        # Roundtrip 2: `paper/build_paper.py` TikZ phase diagram, parity plot, & table!
        loaded_ev = json.loads(out_json.read_text(encoding="utf-8"))
        phase_tex = build_paper.render_phase_diagram_tikz(loaded_ev["enriched_records"])
        parity_tex = build_paper.render_parity_plot_tikz(loaded_ev, loaded_ev["enriched_records"])
        table_tex = build_paper.render_blind_test_metrics(loaded_ev)
        combined = "\n\n".join([phase_tex, parity_tex, table_tex])
        v_errs = build_paper.validate_phase6e_tex(combined)
        assert not v_errs, f"validate_phase6e_tex errors: {v_errs}"
        assert "llist_633" not in phase_tex and "AcyclicLList" in phase_tex
        assert "ir\\_opt\\_engine" in phase_tex

        # Negative test: tampered calibration filename must FAIL C17.
        bad_cal = dict(cal_payload)
        bad_cal["calibration_input_file"] = "jolden_mst_leak.json"
        bad_cal_path = root / "bench" / "cost_model" / "calibrated_bad.json"
        bad_cal_path.write_text(json.dumps(bad_cal), encoding="utf-8", newline="\n")
        c17_bad = verify_claims.check_c17_cost_model_zero_leakage_and_blind_test(
            {
                "manifest": "bench/cost_model/preregistration_manifest.json",
                "calibrated": "bench/cost_model/calibrated_bad.json",
                "blind_eval": "bench/cost_model/results/cost_model_blind_windows_latest.json",
            },
            repo_root=root,
            verify_file_hashes=True,
        )
        assert c17_bad["status"] == "FAIL", f"Expected FAIL on leakage, got {c17_bad}"

        # Negative test: unknown workload must raise ValueError.
        try:
            classify_workload("mystery_unregistered_app", tier_map)
            raise AssertionError("Expected ValueError for unknown workload")
        except ValueError:
            pass

    print(
        f"SELF_TEST_OK hashes=24/24 blind_apps=3 all_ext=8 seen=2 "
        f"c17={c17_res['status']} neg_leakage=FAIL tikz_and_table=PASS"
    )
    return 0


def parse_args(argv: Optional[Sequence[str]] = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--platform", choices=("windows", "linux"), default="windows")
    ap.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST)
    ap.add_argument("--calibrated", type=Path, default=None, help="Output JSON from calibration_micros/fit_constants.py")
    ap.add_argument("--external-json", type=Path, default=None, help="run_real_app_external.py JSON (timing_groups + counter_rows)")
    ap.add_argument("--n30-json", type=Path, default=None, help="run_phase6c_n30.py JSON (cases with lanes/paired_comparisons/counters)")
    ap.add_argument("--scale-json", type=Path, default=None, help="bench/scale/results/scale_latest.json")
    ap.add_argument("--scale-profile", default=None, help="Optional profile filter for --scale-json (default: meta.primary_profile)")
    ap.add_argument("--ir-opt-json", type=Path, default=None, help="bench/real_app/results/real_app_latest.json")
    ap.add_argument("--elision-json", type=Path, default=None, help="Optional --sscc-elision=none counter JSON for exact S and e")
    ap.add_argument("--br-lane", choices=("adaptive", "fixed"), default="adaptive")
    ap.add_argument("--sscc-lane", choices=("sscc", "sscc_fvs"), default="sscc")
    ap.add_argument("--include-awfy", action="store_true", help="Include AWFY cases from --n30-json (must exist in manifest)")
    ap.add_argument("--repo-root", type=Path, default=REPO_ROOT, help="Repo root for SHA-256 verification of all 24 locked files")
    ap.add_argument("--output", type=Path, default=None, help="Default: bench/cost_model/results/cost_model_blind_<platform>_latest.json")
    ap.add_argument("--md-out", type=Path, default=None, help="Default: bench/cost_model/results/cost_model_blind_<platform>_latest.md")
    ap.add_argument("--self-test", action="store_true", help="Run dual-schema + C17 + build_paper roundtrip self-test")
    return ap.parse_args(argv)


def main(argv: Optional[Sequence[str]] = None) -> int:
    args = parse_args(argv)
    if args.self_test:
        return run_self_test()

    if args.calibrated is None:
        raise SystemExit("--calibrated is required unless --self-test is set")

    out_json = args.output or (DEFAULT_RESULTS_DIR / f"cost_model_blind_{args.platform}_latest.json")
    out_md = args.md_out or (DEFAULT_RESULTS_DIR / f"cost_model_blind_{args.platform}_latest.md")

    result = run_evaluation(
        platform_name=args.platform,
        manifest_path=args.manifest,
        calibrated_path=args.calibrated,
        repo_root=args.repo_root,
        external_json=args.external_json,
        n30_json=args.n30_json,
        scale_json=args.scale_json,
        ir_opt_json=args.ir_opt_json,
        elision_json=args.elision_json,
        br_lane=args.br_lane,
        sscc_lane=args.sscc_lane,
        scale_profile=args.scale_profile,
        include_awfy=args.include_awfy,
    )

    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_md.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(result, indent=2, allow_nan=False) + "\n", encoding="utf-8", newline="\n")
    out_md.write_text(render_markdown_report(result), encoding="utf-8", newline="\n")
    blind = result["tier_scores"]["HELD_OUT_BLIND"]  # type: ignore[index]
    print(
        f"[done] platform={args.platform} json={out_json} md={out_md} "
        f"blind_count={blind.get('count', 0)} grades={result.get('primary_blind_grades')}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
