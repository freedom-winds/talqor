#!/usr/bin/env python3
"""Phase 7D Unseen Bidirectional Blind-Test Manifest Freezer & Dual-Platform Runner.

Pre-stages two strict, zero-leakage subcommands for the 6 unseen external apps
(3 topological strata x 2 apps):
  1. `freeze-manifest`:
       Copies the 6 `.tq` + 6 `.cpp` + `PREREGISTRATION_DESIGN.md` into
       `<repo-root>/bench/real_app_external/`, verifies UTF-8/no-BOM/LF and exact
       pre-freeze SHA-256 hashes from `PREREGISTRATION_DESIGN.md`, and writes
       `<repo-root>/bench/cost_model/preregistration_manifest_phase7d.json`
       locking all 12 source SHA-256s, `profile_args`, `test_args`, 3 strata,
       `STATS`-based logical survival specs, and all 5 pre-registered selectors
       (`Always-SSCC`, `Always-BR`, `1D_x_only`, `2D_xy`, `7_param_profile` —
       zero post-hoc threshold tuning) BEFORE any git freeze commit or timing run.
  2. `run-eval`:
       - Enforces SHA-256 lock verification AND git freeze commit verification
         (refusing to run if the manifest or any locked source is untracked,
         uncommitted, or modified relative to HEAD/manifest commit).
       - Compiles the 6 `.tq` apps (`br-adaptive`, `sscc`; ThinLTO on Windows,
         LLVM `-O2` on Linux Xeon; optional unified fixed-budget cells via
         `--include-unified-budget`), separate `--runtime-counters-json` binaries
         (`br-adaptive`, `sscc`, `sscc --sscc-elision=none`), and 6 C++17
         `std::shared_ptr` reference binaries (`clang++ -std=c++17 -O2 -flto`).
       - Verifies bit-for-bit `CHECKSUM` and `STATS` parity
         (`.tq sscc == .tq br-adaptive == .cpp`), `purple_enqueued == 0` on all
         SSCC runs, and bounded live-at-exit ARC deltas.
       - Runs independent `profile_args` counter & logical-ID/survival profiling
         (recording wall-clock profiling costs `obs_profile_{1d,2d,7param}_ns` for
         before/after profiling-cost regret).
       - Runs `n=30` counterbalanced paired pinned OS-process timings on
         `test_args` (`win_proc` PeakWorkingSetSize / optional Job Object on
         Windows; `measure_rss_exec.c` ru_maxrss on Linux Xeon).
       - Invokes `evaluate_cost_model_v7d.py` to compute predictions and
         app-weighted bidirectional regret before/after profiling cost (plus
         optional Audit README item 4 nearest-neighbor `(log2 x, y)` rule when
         `--rq7-grid-json` is passed, and optional post-timing diagnostic
         `test_args` counter ratio check segregated from selection).
       - Emits `bench/cost_model/results/phase7d_unseen_blind_{windows,linux_xeon}.json`
         + `.md` satisfying `verify_claims_phase7_ext.py:check_c21_*`.
  3. `--self-test`:
       Pure-Python synthetic mock end-to-end check verifying pre-freeze SHA-256
       hashes, `freeze-manifest`, git-freeze refusal negative tests, parity/purple
       negative gates, `evaluate_cost_model_v7d.py` compatibility, and
       `check_c21_*` PASS + single-direction FAIL checks. Zero `talqor`, `cargo`,
       or `clang++` invocations and zero writes inside the repository.

Pure Python 3.10+ stdlib. Writes UTF-8 (no BOM) + LF.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import platform
import random
import re
import shutil
import socket
import statistics
import subprocess
import sys
import tempfile
import time
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Tuple


MANIFEST_SCHEMA_VERSION = "phase7d_unseen_blind_preregistration_manifest_v1"
REPORT_SCHEMA_VERSION = "phase7d_unseen_blind_eval_v1"
DEFAULT_MANIFEST_REL = Path("bench") / "cost_model" / "preregistration_manifest_phase7d.json"
DEFAULT_EXT_REL = Path("bench") / "real_app_external"
DEFAULT_RESULTS_REL = Path("bench") / "cost_model" / "results"
DEFAULT_DESIGN_FILENAME = "PREREGISTRATION_DESIGN.md"

DEFAULT_REPEATS = 30
DEFAULT_WARMUP = 1
DEFAULT_HORIZONS: Tuple[int, ...] = (1, 10, 50, 100, 1000)
# Pre-specified geometric midpoint of RQ7 grid {2,4,8,16,32,64,128}; zero peeking.
DEFAULT_FROZEN_X_THRESHOLD = 16.0
DEFAULT_DELTA = 0.15
DEFAULT_EXIT_DELTA_MAX = 64
DEFAULT_LINUX_CPU = 206
RSS_WRAPPER_MAX_FLOOR_KB = 2560

FORBIDDEN_TIMING_FLAGS: Tuple[str, ...] = (
    "--runtime-counters-json",
    "--mir-stats-json",
    "--mir-stats",
    "--dump-mir",
    "--dump-mir-after-each-pass",
    "--sscc-site-profile",
    "--sscc-tcb-audit-json",
)

# Exact two-sided 95% Student-t critical values for df = 1..30.
T975_TABLE: Dict[int, float] = {
    1: 12.7062047364, 2: 4.3026527297, 3: 3.1824463053, 4: 2.7764451052,
    5: 2.5705818356, 6: 2.4469118511, 7: 2.3646242516, 8: 2.3060041352,
    9: 2.2621571629, 10: 2.2281388520, 11: 2.2009851601, 12: 2.1788128297,
    13: 2.1603686565, 14: 2.1447866879, 15: 2.1314495456, 16: 2.1199052992,
    17: 2.1098155778, 18: 2.1009220402, 19: 2.0930240544, 20: 2.0859634473,
    21: 2.0796138447, 22: 2.0738730679, 23: 2.0686576104, 24: 2.0638985616,
    25: 2.0595385528, 26: 2.0555294386, 27: 2.0518305165, 28: 2.0484071418,
    29: 2.0452296421, 30: 2.0422724563,
}

PHASE_RE = re.compile(
    r"^PHASE_US\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s*$"
)
STATS_RE = re.compile(r"^STATS\s+([0-9 ]+)\s*$")
CHECKSUM_RE = re.compile(r"^CHECKSUM\s+([0-9]+)\s*$")
RESULT_VERIFIED_RE = re.compile(r"^RESULT\b.*\bverified=true\b")

# RQ7 grid axes matching Audit README item 4 & analyze_rq7.py.
RQ7_X_AXIS: Tuple[int, ...] = (2, 4, 8, 16, 32, 64, 128)
RQ7_Y_AXIS: Tuple[int, ...] = (0, 10, 25, 50, 75, 90, 100)


@dataclass(frozen=True)
class UnseenAppSpec:
    app_stem: str
    stratum_id: str
    stratum_code: str
    stratum_label: str
    provenance: str
    param_names: Tuple[str, ...]
    profile_args: Tuple[int, ...]
    test_args: Tuple[int, ...]
    smoke_args: Tuple[int, ...]
    stats_columns: Tuple[str, ...]
    smoke_checksum: int
    expected_cpp_sha256: str
    expected_tq_sha256: str
    y_formula_id: str
    y_formula_desc: str


STRATA_METADATA: Dict[str, Dict[str, Any]] = {
    "stratum_1_acyclic_parent_linked_trees": {
        "label": "Stratum 1 — Acyclic Parent-Linked Trees (High-Write vs Cursor Churn)",
        "apps": ["avl_parent_index", "rope_cursor_editor"],
        "expected_mechanism": "Acyclic reclamation after clearing links; contrasts write-heavy rotations vs transient owning-cursor decref churn.",
    },
    "stratum_2_long_lived_cyclic_graphs": {
        "label": "Stratum 2 — Long-Lived High-Survival Cyclic Mutable Graphs (S_old Rescan Pressure)",
        "apps": ["dynamic_scc_backbone", "label_prop_mesh"],
        "expected_mechanism": "~85% surviving cyclic backbone across 32 epochs under low-rate churn; BR purple dedup can beat repeated SSCC S_old rescans.",
    },
    "stratum_3_high_transient_decref_cyclic_mixed": {
        "label": "Stratum 3 — High Transient-decref Cyclic/Mixed Traversal",
        "apps": ["egraph_congruence", "halfedge_poly_clip"],
        "expected_mechanism": "Heavy transient owning handle traffic alongside genuine cyclic garbage; high D_nz / S favors SSCC.",
    },
}


UNSEEN_APPS: Tuple[UnseenAppSpec, ...] = (
    UnseenAppSpec(
        app_stem="avl_parent_index",
        stratum_id="stratum_1_acyclic_parent_linked_trees",
        stratum_code="1-A",
        stratum_label=STRATA_METADATA["stratum_1_acyclic_parent_linked_trees"]["label"],
        provenance="Adelson-Velsky & Landis (1962), Doklady AN SSSR 146(2):263-266",
        param_names=("samples", "warmup", "init_keys", "epochs", "batch_inserts", "range_width", "lookups_per_epoch", "seed"),
        profile_args=(3, 1, 2048, 12, 256, 512, 128, 710101),
        test_args=(3, 1, 4096, 16, 512, 1024, 256, 710102),
        smoke_args=(1, 1, 8, 2, 4, 4, 4, 710100),
        stats_columns=("size", "height", "inserts", "updates", "deletes", "rot_left", "rot_right", "rebalance_steps", "lookups", "hits", "val_sum"),
        smoke_checksum=928595916,
        expected_cpp_sha256="4a74697fdf9eb2b36e7406c20897f1a4a58dbfe088f7810da4e07fe199490e93",
        expected_tq_sha256="1f1bb878419c17da7089e8c786d7a7c2f28fa9c49b1651e82b07d1230cf083f6",
        y_formula_id="acyclic_zero",
        y_formula_desc="0.0 (acyclic reclamation: deleted AvlNode links cleared; size/inserts logged separately as entity_retention)",
    ),
    UnseenAppSpec(
        app_stem="rope_cursor_editor",
        stratum_id="stratum_1_acyclic_parent_linked_trees",
        stratum_code="1-B",
        stratum_label=STRATA_METADATA["stratum_1_acyclic_parent_linked_trees"]["label"],
        provenance="Boehm, Atkinson & Plass (1995), Software-Practice & Experience 25(12):1315-1330",
        param_names=("samples", "warmup", "init_leaves", "leaf_cap", "epochs", "splices_per_epoch", "cursor_ops_per_epoch", "seed"),
        profile_args=(3, 1, 512, 16, 12, 32, 1024, 710201),
        test_args=(3, 1, 1024, 16, 16, 64, 2048, 710202),
        smoke_args=(1, 1, 8, 4, 2, 2, 16, 710200),
        stats_columns=("doc_len", "height", "splices", "splits", "concats", "rotations", "cursor_seeks", "cursor_steps", "leaf_hops", "bytes_read", "bytes_inserted"),
        smoke_checksum=298467201,
        expected_cpp_sha256="934eaf68da2d68f130a933eabc5a691acdce3fdba855fd32b9b2f3d84eea2e8b",
        expected_tq_sha256="5037f3cc1a41dab5ed044aff694f127a619462e764fe68651fa4962011500a7d",
        y_formula_id="acyclic_zero",
        y_formula_desc="0.0 (acyclic reclamation: replaced internal RopeNode links cleared)",
    ),
    UnseenAppSpec(
        app_stem="dynamic_scc_backbone",
        stratum_id="stratum_2_long_lived_cyclic_graphs",
        stratum_code="2-A",
        stratum_label=STRATA_METADATA["stratum_2_long_lived_cyclic_graphs"]["label"],
        provenance="Tarjan (1972), SIAM J. Comput. 1(2):146-160",
        param_names=("samples", "warmup", "backbone_nodes", "num_clusters", "epochs", "rewires_per_epoch", "churn_nodes_per_epoch", "bfs_queries_per_epoch", "seed"),
        profile_args=(3, 1, 512, 8, 32, 24, 4, 4, 720101),
        test_args=(3, 1, 1024, 16, 32, 48, 8, 8, 720102),
        smoke_args=(1, 1, 8, 2, 2, 2, 1, 2, 720100),
        stats_columns=("live_verts", "live_edges", "backbone_alive", "nodes_created", "nodes_evicted", "edges_added", "edges_rewired", "scc_runs", "last_scc_count", "last_max_scc", "bfs_visited"),
        smoke_checksum=345004335,
        expected_cpp_sha256="3dca3d848f055e9d518f69194a96421c58dd3f73bf3ca09f9bccdb3f53252680",
        expected_tq_sha256="52bba415dd4d01c3b4c1ebc1662d857e86ab73b5a9f838e4a1ec27a59ab67dae",
        y_formula_id="backbone_alive_over_live_verts",
        y_formula_desc="STATS[backbone_alive] / max(1, STATS[live_verts]) (logical backbone retention; live_verts/nodes_created also logged)",
    ),
    UnseenAppSpec(
        app_stem="label_prop_mesh",
        stratum_id="stratum_2_long_lived_cyclic_graphs",
        stratum_code="2-B",
        stratum_label=STRATA_METADATA["stratum_2_long_lived_cyclic_graphs"]["label"],
        provenance="Raghavan, Albert & Kumara (2007), Phys. Rev. E 76(3):036106",
        param_names=("samples", "warmup", "grid_side", "epochs", "churn_per_epoch", "chord_swaps_per_epoch", "lpa_iters", "seed"),
        profile_args=(3, 1, 24, 32, 8, 16, 4, 720201),
        test_args=(3, 1, 32, 32, 12, 24, 4, 720202),
        smoke_args=(1, 1, 3, 2, 1, 1, 2, 720200),
        stats_columns=("live_cells", "live_links", "anchors_alive", "cells_created", "cells_evicted", "links_created", "chord_swaps", "lpa_sweeps", "label_changes", "cut_weight", "epochs"),
        smoke_checksum=307827890,
        expected_cpp_sha256="a4fe73907d5a5f2a3ea744f6ca84f328bb244760893f4adf0083f3ca90c1f3d6",
        expected_tq_sha256="f2d9c3e846ab1cce671cf2679e4388e198f7741ceafd03206db1b1fab8e74a55",
        y_formula_id="anchors_alive_over_live_cells",
        y_formula_desc="STATS[anchors_alive] / max(1, STATS[live_cells]) (logical anchor retention; live_cells/cells_created also logged)",
    ),
    UnseenAppSpec(
        app_stem="egraph_congruence",
        stratum_id="stratum_3_high_transient_decref_cyclic_mixed",
        stratum_code="3-A",
        stratum_label=STRATA_METADATA["stratum_3_high_transient_decref_cyclic_mixed"]["label"],
        provenance="Nelson & Oppen (1980), JACM 27(2):356-364; Willsey et al. (2021), POPL '21",
        param_names=("samples", "warmup", "init_terms", "epochs", "rewrites_per_epoch", "probes_per_epoch", "seed"),
        profile_args=(3, 1, 128, 6, 100, 1000, 730101),
        test_args=(3, 1, 256, 8, 200, 2000, 730102),
        smoke_args=(1, 1, 8, 2, 4, 8, 730100),
        stats_columns=("live_classes", "live_nodes", "nodes_created", "nodes_deduped", "merges", "rebuilds", "rewrites_applied", "probes_done", "probe_hits", "probe_acc", "epochs"),
        smoke_checksum=178573607,
        expected_cpp_sha256="33bb3ddb6b7e069f77395e966565136260f15ec26da8248797510d6f052e027f",
        expected_tq_sha256="27e37d955327673cd074e4d31cb60cd5e7521870cc099196c66231ce6a0478b4",
        y_formula_id="live_nodes_over_created",
        y_formula_desc="STATS[live_nodes] / max(1, STATS[nodes_created]) (logical e-node survival fraction)",
    ),
    UnseenAppSpec(
        app_stem="halfedge_poly_clip",
        stratum_id="stratum_3_high_transient_decref_cyclic_mixed",
        stratum_code="3-B",
        stratum_label=STRATA_METADATA["stratum_3_high_transient_decref_cyclic_mixed"]["label"],
        provenance="Weiler (1985), IEEE CG&A 5(1):21-40; Sutherland & Hodgman (1974), CACM 17(1):32-42",
        param_names=("samples", "warmup", "init_polys", "epochs", "splits_per_epoch", "walks_per_epoch", "seed"),
        profile_args=(3, 1, 64, 8, 24, 1000, 730201),
        test_args=(3, 1, 128, 12, 48, 2000, 730202),
        smoke_args=(1, 1, 4, 2, 2, 8, 730200),
        stats_columns=("live_faces", "faces_created", "faces_retired", "splits_attempted", "splits_succeeded", "walks_done", "edge_steps", "pip_inside", "walk_acc", "total_area2_mask30", "epochs"),
        smoke_checksum=678633940,
        expected_cpp_sha256="098e3dbac20373dca31d26add4f64caddd2a62bbb1d1f96f936c53021640af76",
        expected_tq_sha256="ab4fd0fba5be613a8f6741d62dd6180876924b81c3c03016449ce7f8c9dd31c2",
        y_formula_id="live_faces_over_created",
        y_formula_desc="STATS[live_faces] / max(1, STATS[faces_created]) (logical DCEL face survival fraction)",
    ),
)

UNSEEN_BY_STEM: Dict[str, UnseenAppSpec] = {a.app_stem: a for a in UNSEEN_APPS}


# ---------------------------------------------------------------------------
# Generic helpers (UTF-8/LF, hashing, RFC-8259 JSON, paired stats)
# ---------------------------------------------------------------------------

def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def check_text_encoding(path: Path) -> None:
    raw = path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError(f"UTF-8 BOM detected in {path}")
    if b"\r" in raw:
        raise ValueError(f"CR line ending detected in {path}")
    raw.decode("utf-8")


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


def write_json_lf(path: Path, payload: Mapping[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(_json_safe(dict(payload)), indent=2, allow_nan=False) + "\n"
    path.write_text(text, encoding="utf-8", newline="\n")


def write_text_lf(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text.replace("\r\n", "\n").replace("\r", "\n"), encoding="utf-8", newline="\n")


def assert_uninstrumented_cmd(cmd: Sequence[str], *, label: str) -> None:
    for tok in cmd:
        for bad in FORBIDDEN_TIMING_FLAGS:
            if tok == bad or tok.startswith(bad + "="):
                raise ValueError(
                    f"Refusing to mix instrumented flag {tok!r} into uninstrumented {label}"
                )


def _is_finite_num(v: Any) -> bool:
    return isinstance(v, (int, float)) and not isinstance(v, bool) and math.isfinite(float(v))


def t_crit_95(df: int) -> float:
    if df in T975_TABLE:
        return T975_TABLE[df]
    if df > 30:
        z = 1.959963984540054
        return z + (z ** 3 + z) / (4.0 * df) + (5 * z ** 5 + 16 * z ** 3 + 3 * z) / (96.0 * df * df)
    return 1.959963984540054


def geom_mean(xs: Sequence[float]) -> float:
    if not xs:
        raise ValueError("geom_mean requires non-empty input")
    return math.exp(math.fsum(math.log(max(float(x), 1e-12)) for x in xs) / len(xs))


def paired_log_stats(
    numer_ms: Sequence[float],
    denom_ms: Sequence[float],
    *,
    boot_resamples: int = 10_000,
    seed: int = 20261221,
) -> Dict[str, Any]:
    """Paired ratio `numer / denom` (< 1.0 means `numer` faster) with Student-t & bootstrap 95% CIs."""
    if len(numer_ms) != len(denom_ms) or not numer_ms:
        raise ValueError("paired_log_stats requires equal non-empty sequences")
    n = len(numer_ms)
    ratios = [max(float(a), 1e-12) / max(float(b), 1e-12) for a, b in zip(numer_ms, denom_ms)]
    logs = [math.log(r) for r in ratios]
    mean_log = math.fsum(logs) / n
    gm_ratio = math.exp(mean_log)
    med_ratio = float(statistics.median(ratios))
    if n >= 2:
        var_log = math.fsum((x - mean_log) ** 2 for x in logs) / (n - 1)
        sd_log = math.sqrt(var_log)
        se_log = sd_log / math.sqrt(n)
        tc = t_crit_95(n - 1)
        t_lo = math.exp(mean_log - tc * se_log)
        t_hi = math.exp(mean_log + tc * se_log)
        rng = random.Random(seed)
        boots: List[float] = []
        for _ in range(boot_resamples):
            s = math.fsum(logs[rng.randrange(n)] for _ in range(n)) / n
            boots.append(math.exp(s))
        boots.sort()
        b_lo = boots[int(0.025 * (boot_resamples - 1))]
        b_hi = boots[int(0.975 * (boot_resamples - 1))]
    else:
        t_lo = t_hi = b_lo = b_hi = gm_ratio
    return {
        "n_pairs": n,
        "ratio_geomean": round(gm_ratio, 6),
        "ratio_median": round(med_ratio, 6),
        "speedup_denom_over_numer": round(1.0 / gm_ratio, 6),
        "t_ci95_low": round(t_lo, 6),
        "t_ci95_high": round(t_hi, 6),
        "boot_ci95_low": round(b_lo, 6),
        "boot_ci95_high": round(b_hi, 6),
        "ci_spans_1": bool(b_lo <= 1.0 <= b_hi),
        "paired_ratios": [round(r, 6) for r in ratios],
    }


def summarize_ms(xs: Sequence[float]) -> Dict[str, Any]:
    vals = [float(x) for x in xs]
    n = len(vals)
    gm = geom_mean(vals)
    med = float(statistics.median(vals))
    mn = float(statistics.mean(vals))
    sd = float(statistics.stdev(vals)) if n >= 2 else 0.0
    cv = (sd / mn) if mn > 0.0 else 0.0
    return {
        "n": n,
        "geomean_ms": round(gm, 4),
        "median_ms": round(med, 4),
        "mean_ms": round(mn, 4),
        "stdev_ms": round(sd, 4),
        "cv_pct": round(cv * 100.0, 2),
        "min_ms": round(min(vals), 4),
        "max_ms": round(max(vals), 4),
    }


def build_counterbalanced_schedule(lanes: Sequence[str], n_repeats: int) -> List[Tuple[int, int, str]]:
    """Build counterbalanced schedule `[(pair_idx, pos_idx, lane), ...]`.

    Rotates start position across rounds and reverses on odd rounds so every
    lane occupies positions symmetrically across `n_repeats` independent processes.
    """
    k = len(lanes)
    if k == 0 or n_repeats <= 0:
        raise ValueError("lanes must be non-empty and n_repeats > 0")
    out: List[Tuple[int, int, str]] = []
    for r in range(n_repeats):
        rot = (r // 2) % k
        order = list(lanes[rot:]) + list(lanes[:rot])
        if r % 2 == 1:
            order.reverse()
        for pos, ln in enumerate(order):
            out.append((r, pos, ln))
    return out


# ---------------------------------------------------------------------------
# Parse & cross-verify PREREGISTRATION_DESIGN.md
# ---------------------------------------------------------------------------

def parse_preregistration_design(design_path: Path) -> Dict[str, Dict[str, Any]]:
    """Extract pre-freeze SHA-256 hashes, args, and smoke checksums from PREREGISTRATION_DESIGN.md."""
    check_text_encoding(design_path)
    text = design_path.read_text(encoding="utf-8")

    table_re = re.compile(
        r"^\|\s*([123]-[AB])\s*\|\s*`([a-z0-9_]+)`\s*\|\s*`([0-9a-f]{64})`\s*\|\s*`([0-9a-f]{64})`\s*\|\s*`([0-9 ]+)`\s*\|\s*`([0-9]+)`\s*\|$",
        re.MULTILINE,
    )
    args_re = re.compile(
        r"^- \*\*`([a-z0-9_]+)\.tq`\*\*.*\n"
        r"  - `profile_args`: `([0-9 ]+)`.*\n"
        r"  - `test_args`: `([0-9 ]+)`.*\n"
        r"  - `smoke_args`: `([0-9 ]+)`.*\n"
        r"  - `STATS` columns: `([^`]+)`",
        re.MULTILINE,
    )

    parsed: Dict[str, Dict[str, Any]] = {}
    for m in table_re.finditer(text):
        code, stem, cpp_h, tq_h, smoke_s, chk_s = m.groups()
        parsed[stem] = {
            "stratum_code": code,
            "cpp_sha256": cpp_h,
            "tq_sha256": tq_h,
            "smoke_args_table": tuple(int(x) for x in smoke_s.split()),
            "smoke_checksum": int(chk_s),
        }

    for m in args_re.finditer(text):
        stem, prof_s, test_s, smoke_s, stats_s = m.groups()
        entry = parsed.setdefault(stem, {})
        entry["profile_args"] = tuple(int(x) for x in prof_s.split())
        entry["test_args"] = tuple(int(x) for x in test_s.split())
        entry["smoke_args"] = tuple(int(x) for x in smoke_s.split())
        entry["stats_columns"] = tuple(stats_s.split())

    for spec in UNSEEN_APPS:
        st = spec.app_stem
        if st not in parsed:
            raise ValueError(f"PREREGISTRATION_DESIGN.md missing app entry: {st}")
        p = parsed[st]
        if p.get("stratum_code") != spec.stratum_code:
            raise ValueError(f"{st}: stratum_code mismatch {p.get('stratum_code')} != {spec.stratum_code}")
        if p.get("cpp_sha256") != spec.expected_cpp_sha256:
            raise ValueError(f"{st}: cpp_sha256 mismatch in design doc vs locked table")
        if p.get("tq_sha256") != spec.expected_tq_sha256:
            raise ValueError(f"{st}: tq_sha256 mismatch in design doc vs locked table")
        if p.get("profile_args") != spec.profile_args:
            raise ValueError(f"{st}: profile_args mismatch {p.get('profile_args')} != {spec.profile_args}")
        if p.get("test_args") != spec.test_args:
            raise ValueError(f"{st}: test_args mismatch {p.get('test_args')} != {spec.test_args}")
        if p.get("smoke_args") != spec.smoke_args or p.get("smoke_args_table") != spec.smoke_args:
            raise ValueError(f"{st}: smoke_args mismatch in design doc")
        if p.get("stats_columns") != spec.stats_columns:
            raise ValueError(f"{st}: stats_columns mismatch {p.get('stats_columns')} != {spec.stats_columns}")
        if p.get("smoke_checksum") != spec.smoke_checksum:
            raise ValueError(f"{st}: smoke_checksum mismatch {p.get('smoke_checksum')} != {spec.smoke_checksum}")
    return parsed


def compute_logical_y_from_stats(
    spec: UnseenAppSpec,
    stats_line: Sequence[int],
    external_y_entry: Optional[Mapping[str, Any]] = None,
) -> Tuple[float, str, Optional[float]]:
    """Compute pre-registered `y_survival_logical` in [0, 1] (never from GC scan survival!).

    Returns `(y_survival_logical, y_source, stats_entity_retention)`.
    """
    if external_y_entry is not None:
        yv = float(external_y_entry["y_survival_logical"])
        if not (math.isfinite(yv) and 0.0 <= yv <= 1.0):
            raise ValueError(f"{spec.app_stem}: external y_survival_logical out of [0,1]: {yv}")
        src = str(external_y_entry.get("source") or "external_logical_id_probe")
        return yv, src, None

    if len(stats_line) != len(spec.stats_columns):
        raise ValueError(f"{spec.app_stem}: STATS length {len(stats_line)} != {len(spec.stats_columns)}")
    smap = {name: int(val) for name, val in zip(spec.stats_columns, stats_line)}
    fid = spec.y_formula_id
    if fid == "acyclic_zero":
        retention: Optional[float] = None
        if "size" in smap and "inserts" in smap:
            retention = float(smap["size"]) / float(max(1, smap["inserts"]))
        return 0.0, "prereg_stats_acyclic_zero", retention
    if fid == "backbone_alive_over_live_verts":
        y_val = float(smap["backbone_alive"]) / float(max(1, smap["live_verts"]))
        ret = float(smap["live_verts"]) / float(max(1, smap["nodes_created"]))
        return max(0.0, min(1.0, y_val)), "prereg_stats_backbone_alive_over_live_verts", ret
    if fid == "anchors_alive_over_live_cells":
        y_val = float(smap["anchors_alive"]) / float(max(1, smap["live_cells"]))
        ret = float(smap["live_cells"]) / float(max(1, smap["cells_created"]))
        return max(0.0, min(1.0, y_val)), "prereg_stats_anchors_alive_over_live_cells", ret
    if fid == "live_nodes_over_created":
        y_val = float(smap["live_nodes"]) / float(max(1, smap["nodes_created"]))
        return max(0.0, min(1.0, y_val)), "prereg_stats_live_nodes_over_created", y_val
    if fid == "live_faces_over_created":
        y_val = float(smap["live_faces"]) / float(max(1, smap["faces_created"]))
        return max(0.0, min(1.0, y_val)), "prereg_stats_live_faces_over_created", y_val
    raise ValueError(f"Unknown y_formula_id: {fid}")


# ---------------------------------------------------------------------------
# Subcommand 1: freeze-manifest
# ---------------------------------------------------------------------------

def build_manifest_payload(
    *,
    source_dir: Path,
    repo_root: Path,
    design_dest_name: str = DEFAULT_DESIGN_FILENAME,
    ext_rel: Path = DEFAULT_EXT_REL,
) -> Tuple[Dict[str, Any], List[Tuple[Path, Path, str]]]:
    """Validate all 12 sources + PREREGISTRATION_DESIGN.md and construct manifest dict."""
    design_src = source_dir / DEFAULT_DESIGN_FILENAME
    if not design_src.is_file():
        raise FileNotFoundError(f"Missing {design_src}")
    parse_preregistration_design(design_src)

    copy_plan: List[Tuple[Path, Path, str]] = []
    locked_apps: Dict[str, Dict[str, Any]] = {}
    digest_pairs: List[Tuple[str, str]] = []

    design_sha = sha256_file(design_src)
    design_rel = (ext_rel / design_dest_name).as_posix()
    copy_plan.append((design_src, repo_root / design_rel, design_sha))
    digest_pairs.append((design_rel, design_sha))

    for spec in UNSEEN_APPS:
        tq_src = source_dir / f"{spec.app_stem}.tq"
        cpp_src = source_dir / f"{spec.app_stem}.cpp"
        for p, expected_h in ((tq_src, spec.expected_tq_sha256), (cpp_src, spec.expected_cpp_sha256)):
            if not p.is_file():
                raise FileNotFoundError(f"Missing pre-freeze source file: {p}")
            check_text_encoding(p)
            actual_h = sha256_file(p)
            if actual_h != expected_h:
                raise ValueError(
                    f"Pre-freeze SHA-256 mismatch for {p.name}: actual={actual_h} != expected={expected_h}"
                )
        tq_rel = (ext_rel / f"{spec.app_stem}.tq").as_posix()
        cpp_rel = (ext_rel / f"{spec.app_stem}.cpp").as_posix()
        copy_plan.append((tq_src, repo_root / tq_rel, spec.expected_tq_sha256))
        copy_plan.append((cpp_src, repo_root / cpp_rel, spec.expected_cpp_sha256))
        digest_pairs.append((tq_rel, spec.expected_tq_sha256))
        digest_pairs.append((cpp_rel, spec.expected_cpp_sha256))

        locked_apps[spec.app_stem] = {
            "stratum_id": spec.stratum_id,
            "stratum_code": spec.stratum_code,
            "stratum_label": spec.stratum_label,
            "tier": "HELD_OUT_BLIND",
            "provenance": spec.provenance,
            "tq_file": tq_rel,
            "tq_sha256": spec.expected_tq_sha256,
            "tq_bytes": tq_src.stat().st_size,
            "cpp_file": cpp_rel,
            "cpp_sha256": spec.expected_cpp_sha256,
            "cpp_bytes": cpp_src.stat().st_size,
            "param_names": list(spec.param_names),
            "profile_args": list(spec.profile_args),
            "test_args": list(spec.test_args),
            "smoke_args": list(spec.smoke_args),
            "stats_columns": list(spec.stats_columns),
            "smoke_checksum": spec.smoke_checksum,
            "y_survival_spec": {
                "formula_id": spec.y_formula_id,
                "description": spec.y_formula_desc,
                "gc_scan_survival_substituted": False,
                "external_probe_override_allowed": True,
            },
        }

    digest_pairs.sort()
    canonical_digest_blob = "\n".join(f"{rel}:{h}" for rel, h in digest_pairs).encode("utf-8")
    sources_lock_sha256 = sha256_bytes(canonical_digest_blob)

    manifest: Dict[str, Any] = {
        "schema_version": MANIFEST_SCHEMA_VERSION,
        "registered_utc": datetime.now(timezone.utc).isoformat(),
        "status": "LOCKED_PRE_COMMIT_PRE_TIMING",
        "scientific_integrity_lock": {
            "prior_sscc_vs_br_timing_performed": False,
            "prior_profile_or_test_args_run": False,
            "post_hoc_threshold_tuning_allowed": False,
            "calibration_source": "calibration_micros_only",
            "unseen_apps_used_in_fitting": 0,
            "smoke_check_only_mode": "single default collector on tiny smoke_args",
        },
        "target_platforms": [
            "windows_x64_raptor_lake_i7_13700H",
            "linux_x64_sapphire_rapids_xeon_8470Q",
        ],
        "design_document": {
            "file": design_rel,
            "sha256": design_sha,
            "bytes": design_src.stat().st_size,
        },
        "locked_file_count": len(copy_plan),
        "sources_lock_sha256": sources_lock_sha256,
        "strata": STRATA_METADATA,
        "locked_unseen_apps": locked_apps,
        "locked_selectors": {
            "Always-SSCC": {
                "rule": "always select SSCC regardless of profile features",
                "profiling_cost_field": None,
                "tunable_parameters": 0,
            },
            "Always-BR": {
                "rule": "always select br-adaptive regardless of profile features",
                "profiling_cost_field": None,
                "tunable_parameters": 0,
            },
            "1D_x_only": {
                "rule": f"select SSCC iff x = D_nz / S >= {DEFAULT_FROZEN_X_THRESHOLD:g} (or S == 0); pre-registered geometric midpoint of RQ7 x-grid {{2,4,8,16,32,64,128}}",
                "x_threshold_frozen": DEFAULT_FROZEN_X_THRESHOLD,
                "profiling_cost_field": "obs_profile_1d_ns",
                "tunable_parameters": 0,
            },
            "2D_xy": {
                "rule": "frozen external rule (--xy-rule-json committed pre-timing) OR Audit README item 4 nearest-neighbor in (log2 x, y) with smaller-value tie-break and BR fallback from same-(platform, schedule) locked RQ7 49-cell grid JSON",
                "rq7_x_axis": list(RQ7_X_AXIS),
                "rq7_y_axis": list(RQ7_Y_AXIS),
                "tie_break": "smaller_value",
                "out_of_grid_or_missing_fallback": "BR",
                "profiling_cost_field": "obs_profile_2d_ns",
                "tunable_parameters": 0,
            },
            "7_param_profile": {
                "rule": "select SSCC iff pred_delta_T_ns = S_hat - B_hat < 0 using zero-leakage calibrated_constants_{win_raptorlake,linux_xeon8470q}.json",
                "delta_band": DEFAULT_DELTA,
                "profiling_cost_field": "obs_profile_7param_ns",
                "tunable_parameters": 0,
            },
        },
        "profiling_cost_definitions": {
            "profile_run_config": {"samples": 1, "warmup": 0, "args_source": "profile_args"},
            "obs_profile_1d_ns": "wall_ns(br_adaptive_counters) + wall_ns(sscc_no_elision_counters) on profile_args",
            "obs_profile_2d_ns": "obs_profile_1d_ns + y_probe_wall_ns (0 if derived directly from profile_args STATS)",
            "obs_profile_7param_ns": "wall_ns(br_adaptive_counters) + wall_ns(sscc_counters) + wall_ns(sscc_no_elision_counters) on profile_args",
            "horizons_K": list(DEFAULT_HORIZONS),
            "primary_regret_aggregation": "app_weighted",
            "primary_after_profiling_horizon_K": 1,
        },
        "timing_protocol": {
            "n_repeats": DEFAULT_REPEATS,
            "samples_per_proc": 1,
            "warmup_per_proc": DEFAULT_WARMUP,
            "args_source": "test_args (structural args[2:] immutable; args[0:2] overridden uniformly across lanes)",
            "schedule": "counterbalanced_rotated_reversing_independent_os_processes",
            "windows_build": "talqor build --backend=llvm -O2 --thinlto; clang++ -std=c++17 -O2 -flto -fuse-ld=lld",
            "linux_build": "talqor build --backend=llvm -O2; clang++ -std=c++17 -O2 -flto",
            "windows_pinning": "bench/awfy/win_proc.py e_core (PeakWorkingSetSize / optional Job Object)",
            "linux_pinning": "bench/linux_nim_orc/measure_rss_exec.c --core <cpu> (ru_maxrss_kb)",
        },
        "parity_gates": {
            "checksum_parity": "talqor_sscc == talqor_br_adaptive == cpp_clang_o2_lto (and unified budget lanes if enabled)",
            "stats_parity": "exact 11-column STATS equality across all lanes and repeats",
            "sscc_purple_enqueued_must_be_zero": True,
            "max_exit_delta": DEFAULT_EXIT_DELTA_MAX,
        },
    }
    return manifest, copy_plan


def cmd_freeze_manifest(args: argparse.Namespace) -> int:
    source_dir = Path(args.source_dir).resolve()
    repo_root = Path(args.repo_root).resolve()
    manifest_out = Path(args.manifest_out) if args.manifest_out else (repo_root / DEFAULT_MANIFEST_REL)
    manifest_out = manifest_out.resolve()

    manifest, copy_plan = build_manifest_payload(
        source_dir=source_dir,
        repo_root=repo_root,
        design_dest_name=args.design_dest_name,
    )

    if args.dry_run:
        print(f"[freeze-manifest DRY-RUN] verified {len(copy_plan)} files (12 sources + design doc)")
        print(f"[freeze-manifest DRY-RUN] sources_lock_sha256={manifest['sources_lock_sha256']}")
        print(f"[freeze-manifest DRY-RUN] would write {manifest_out}")
        return 0

    for src, dst, expected_h in copy_plan:
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)
        copied_h = sha256_file(dst)
        if copied_h != expected_h:
            raise RuntimeError(f"Copy hash verification failed for {dst}: {copied_h} != {expected_h}")
        check_text_encoding(dst)

    write_json_lf(manifest_out, manifest)
    m_sha = sha256_file(manifest_out)
    print(
        f"[freeze-manifest OK] copied={len(copy_plan)} files to {repo_root / DEFAULT_EXT_REL}, "
        f"manifest={manifest_out} (sha256={m_sha}, sources_lock={manifest['sources_lock_sha256']})"
    )
    print("[NEXT] Commit all 13 copied files + manifest in git BEFORE running run-eval!")
    return 0


# ---------------------------------------------------------------------------
# Pre-eval Manifest SHA-256 & Git Freeze Commit Verification
# ---------------------------------------------------------------------------

def _run_git(repo_root: Path, git_args: Sequence[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", "-C", str(repo_root), *git_args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )


def verify_manifest_and_git_freeze(
    manifest_path: Path,
    repo_root: Path,
    *,
    expected_commit: Optional[str] = None,
) -> Tuple[Dict[str, Any], List[Dict[str, Any]], str, str]:
    """Verify all locked source SHA-256s and enforce committed git freeze state."""
    if not manifest_path.is_file():
        raise FileNotFoundError(f"Missing manifest: {manifest_path}")
    manifest_sha = sha256_file(manifest_path)
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    if manifest.get("schema_version") != MANIFEST_SCHEMA_VERSION:
        raise ValueError(f"Unexpected manifest schema_version: {manifest.get('schema_version')!r}")

    locked_apps = manifest.get("locked_unseen_apps") or {}
    if len(locked_apps) != len(UNSEEN_APPS):
        raise ValueError(f"Manifest locked_unseen_apps count {len(locked_apps)} != {len(UNSEEN_APPS)}")

    hash_checks: List[Dict[str, Any]] = []
    rel_paths_to_verify: List[str] = []
    digest_pairs: List[Tuple[str, str]] = []

    design = manifest["design_document"]
    for rel, exp_sha in [(str(design["file"]), str(design["sha256"]))]:
        fp = repo_root / rel
        if not fp.is_file():
            raise FileNotFoundError(f"Missing locked design doc: {fp}")
        check_text_encoding(fp)
        act = sha256_file(fp)
        ok = act == exp_sha
        hash_checks.append({"file": rel, "ok": ok, "expected": exp_sha, "actual": act})
        if not ok:
            raise ValueError(f"SHA-256 mismatch for {rel}: {act} != {exp_sha}")
        rel_paths_to_verify.append(rel)
        digest_pairs.append((rel, act))

    for stem in sorted(locked_apps.keys()):
        entry = locked_apps[stem]
        for fk, hk in (("tq_file", "tq_sha256"), ("cpp_file", "cpp_sha256")):
            rel = str(entry[fk])
            exp_sha = str(entry[hk])
            fp = repo_root / rel
            if not fp.is_file():
                raise FileNotFoundError(f"Missing locked source file: {fp}")
            check_text_encoding(fp)
            act = sha256_file(fp)
            ok = act == exp_sha
            hash_checks.append({"file": rel, "ok": ok, "expected": exp_sha, "actual": act})
            if not ok:
                raise ValueError(f"SHA-256 mismatch for {rel}: {act} != {exp_sha}")
            rel_paths_to_verify.append(rel)
            digest_pairs.append((rel, act))

    digest_pairs.sort()
    recomputed_lock = sha256_bytes("\n".join(f"{r}:{h}" for r, h in digest_pairs).encode("utf-8"))
    if recomputed_lock != manifest.get("sources_lock_sha256"):
        raise ValueError(
            f"sources_lock_sha256 mismatch: {recomputed_lock} != {manifest.get('sources_lock_sha256')}"
        )

    # Git freeze verification: manifest + all 13 locked files must be tracked & clean.
    head_cp = _run_git(repo_root, ["rev-parse", "HEAD"])
    if head_cp.returncode != 0:
        raise RuntimeError(f"REFUSING run-eval: {repo_root} is not a valid git repository with a commit ({head_cp.stderr.strip()})")

    try:
        manifest_rel = manifest_path.resolve().relative_to(repo_root.resolve()).as_posix()
    except ValueError as exc:
        raise RuntimeError(
            f"REFUSING run-eval: manifest {manifest_path} must reside inside git repo {repo_root}"
        ) from exc

    all_git_paths = [manifest_rel, *rel_paths_to_verify]
    ls_cp = _run_git(repo_root, ["ls-files", "--error-unmatch", "--", *all_git_paths])
    if ls_cp.returncode != 0:
        raise RuntimeError(
            f"REFUSING run-eval: pre-registration manifest or locked source(s) are UNTRACKED in git:\n{ls_cp.stderr.strip()}"
        )

    st_cp = _run_git(repo_root, ["status", "--porcelain", "--", *all_git_paths])
    if st_cp.returncode != 0:
        raise RuntimeError(f"REFUSING run-eval: git status failed: {st_cp.stderr.strip()}")
    if st_cp.stdout.strip():
        raise RuntimeError(
            "REFUSING run-eval: pre-registration manifest or locked source(s) have UNCOMMITTED modifications:\n"
            + st_cp.stdout.strip()
        )

    if expected_commit:
        cat_cp = _run_git(repo_root, ["cat-file", "-e", f"{expected_commit}^{{commit}}"])
        if cat_cp.returncode != 0:
            raise RuntimeError(f"REFUSING run-eval: --expected-commit {expected_commit!r} does not exist")
        anc_cp = _run_git(repo_root, ["merge-base", "--is-ancestor", expected_commit, "HEAD"])
        if anc_cp.returncode != 0:
            raise RuntimeError(f"REFUSING run-eval: --expected-commit {expected_commit!r} is not an ancestor of HEAD")
        prereg_commit = _run_git(repo_root, ["rev-parse", expected_commit]).stdout.strip()
    else:
        log_cp = _run_git(repo_root, ["log", "-1", "--format=%H", "--", manifest_rel])
        prereg_commit = log_cp.stdout.strip()
        if log_cp.returncode != 0 or not prereg_commit:
            raise RuntimeError(f"REFUSING run-eval: manifest {manifest_rel} has no git commit history")

    # Confirm manifest bytes at prereg_commit match working tree verbatim.
    show_cp = subprocess.run(
        ["git", "-C", str(repo_root), "show", f"{prereg_commit}:{manifest_rel}"],
        capture_output=True,
        check=False,
    )
    if show_cp.returncode != 0:
        raise RuntimeError(f"REFUSING run-eval: could not read {manifest_rel} at commit {prereg_commit}")
    committed_manifest_sha = sha256_bytes(show_cp.stdout)
    if committed_manifest_sha != manifest_sha:
        raise RuntimeError(
            f"REFUSING run-eval: manifest SHA-256 ({manifest_sha}) != committed SHA-256 at "
            f"{prereg_commit} ({committed_manifest_sha})"
        )

    return manifest, hash_checks, prereg_commit, manifest_sha


# ---------------------------------------------------------------------------
# Dual-platform compilation, pinning, RSS, and execution
# ---------------------------------------------------------------------------

def resolve_platform(requested: str) -> str:
    if requested in ("windows", "linux"):
        return requested
    return "windows" if sys.platform == "win32" else "linux"


def load_win_proc_module(repo_root: Path) -> Any:
    wp_path = repo_root / "bench" / "awfy" / "win_proc.py"
    if not wp_path.is_file():
        return None
    spec = importlib.util.spec_from_file_location("talqor_win_proc", str(wp_path))
    if spec is None or spec.loader is None:
        return None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


def load_windows_msvc_llvm_env(base_env: Mapping[str, str], vcvars: Optional[Path], llvm_bin: Optional[Path]) -> Dict[str, str]:
    env = dict(base_env)
    if sys.platform != "win32":
        return env
    if vcvars is not None and vcvars.is_file():
        cmd = f'call "{vcvars}" >nul && set'
        cp = subprocess.run(["cmd.exe", "/d", "/s", "/c", cmd], env=env, capture_output=True, text=True, check=False)
        if cp.returncode == 0:
            new_env: Dict[str, str] = {}
            for line in cp.stdout.splitlines():
                if "=" in line and not line.startswith("="):
                    k, v = line.split("=", 1)
                    new_env[k] = v
            if new_env:
                env = new_env
    if llvm_bin is not None and llvm_bin.is_dir():
        env["PATH"] = f"{llvm_bin}{os.pathsep}{env.get('PATH', '')}"
    return env


def detect_thinlto_available(talqor_bin: Path, env: Mapping[str, str]) -> bool:
    explicit = env.get("TALQOR_RT_THINLTO")
    if explicit and Path(explicit).is_file():
        return True
    exe_dir = talqor_bin.resolve().parent
    for cand in (
        exe_dir / "talqor_rt_thinlto.lib",
        exe_dir / "libtalqor_rt_thinlto.a",
        exe_dir / ".." / "lib" / "talqor_rt_thinlto.lib",
        exe_dir / ".." / "lib" / "libtalqor_rt_thinlto.a",
    ):
        if cand.is_file():
            return True
    return False


def build_linux_rss_wrapper(repo_root: Path, build_dir: Path, env: Mapping[str, str], prebuilt: Optional[Path]) -> Tuple[Path, Dict[str, Any]]:
    if prebuilt is not None:
        wrapper = prebuilt
        if not wrapper.is_file():
            raise RuntimeError(f"--rss-wrapper-bin not found: {wrapper}")
    else:
        src = repo_root / "bench" / "linux_nim_orc" / "measure_rss_exec.c"
        if not src.is_file():
            raise RuntimeError(f"Missing RSS wrapper source: {src}")
        build_dir.mkdir(parents=True, exist_ok=True)
        wrapper = build_dir / "measure_rss_exec"
        if not wrapper.is_file() or wrapper.stat().st_mtime < src.stat().st_mtime:
            cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
            if not cc:
                raise RuntimeError("No C compiler found on PATH for measure_rss_exec.c")
            cp = subprocess.run(
                [cc, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-o", str(wrapper), str(src)],
                env=dict(env), capture_output=True, text=True, check=False,
            )
            if cp.returncode != 0:
                raise RuntimeError(f"Failed to compile measure_rss_exec.c:\n{cp.stdout}\n{cp.stderr}")
    cp = subprocess.run([str(wrapper), "--self-test"], env=dict(env), capture_output=True, text=True, check=False)
    if cp.returncode != 0:
        raise RuntimeError(f"measure_rss_exec --self-test failed:\n{cp.stdout}\n{cp.stderr}")
    meta = json.loads(cp.stdout.strip().splitlines()[-1])
    rss_kb = int(meta.get("ru_maxrss_kb", -1))
    if not (0 < rss_kb < RSS_WRAPPER_MAX_FLOOR_KB):
        raise RuntimeError(f"measure_rss_exec floor out of bounds: {rss_kb} KB")
    return wrapper, meta


def probe_host_metadata(plat: str, cpu_sel: Mapping[str, Any]) -> Dict[str, Any]:
    meta: Dict[str, Any] = {
        "platform_mode": plat,
        "sys_platform": sys.platform,
        "os_release": platform.platform(),
        "machine": platform.machine(),
        "hostname": socket.gethostname(),
        "python_version": platform.python_version(),
        "logical_cpus": os.cpu_count(),
        "cpu_selection": dict(cpu_sel),
    }
    if plat == "linux" and Path("/proc/cpuinfo").is_file():
        for line in Path("/proc/cpuinfo").read_text(encoding="utf-8", errors="replace").splitlines():
            if line.lower().startswith("model name"):
                meta["cpu_model"] = line.split(":", 1)[1].strip()
                break
    return meta


def parse_last_json_object(text: str) -> Optional[Dict[str, Any]]:
    for line in reversed(text.splitlines()):
        s = line.strip()
        for prefix in ("RUNTIME_COUNTERS_JSON ", "MIR_STATS_JSON "):
            if s.startswith(prefix):
                s = s[len(prefix):].strip()
                break
        if s.startswith("{") and s.endswith("}"):
            try:
                obj = json.loads(s)
            except json.JSONDecodeError:
                continue
            if isinstance(obj, dict):
                return obj
    return None


def parse_app_output(
    stdout: str,
    *,
    expected_samples: int,
    label: str,
) -> Dict[str, Any]:
    phases: List[Tuple[float, float, float, float]] = []
    stats_line: Optional[List[int]] = None
    checksum: Optional[int] = None
    verified = False
    for raw in stdout.splitlines():
        line = raw.strip()
        mp = PHASE_RE.match(line)
        if mp:
            phases.append((float(mp.group(1)), float(mp.group(2)), float(mp.group(3)), float(mp.group(4))))
            continue
        ms = STATS_RE.match(line)
        if ms:
            cur = [int(tok) for tok in ms.group(1).split()]
            if stats_line is None:
                stats_line = cur
            elif cur != stats_line:
                raise RuntimeError(f"{label}: non-deterministic STATS {cur} != {stats_line}")
            continue
        mc = CHECKSUM_RE.match(line)
        if mc:
            checksum = int(mc.group(1))
            continue
        if RESULT_VERIFIED_RE.match(line):
            verified = True
    if not verified or checksum is None or stats_line is None or len(phases) != expected_samples:
        raise RuntimeError(
            f"{label}: malformed output (verified={verified}, samples={len(phases)}/{expected_samples}, "
            f"checksum={checksum}, has_stats={stats_line is not None})"
        )
    last = phases[-1]
    return {
        "build_ms": last[0] / 1000.0,
        "work_ms": last[1] / 1000.0,
        "drop_ms": last[2] / 1000.0,
        "total_ms": last[3] / 1000.0,
        "checksum": checksum,
        "stats": stats_line,
    }


def compile_app_binary(
    *,
    stem: str,
    lane: str,
    src_path: Path,
    build_dir: Path,
    talqor_bin: Path,
    clang_bin: Path,
    plat: str,
    use_thinlto: bool,
    cpp_use_lld: bool,
    env: Mapping[str, str],
    cwd: Path,
    timeout_sec: float,
) -> Tuple[Path, float, int]:
    build_dir.mkdir(parents=True, exist_ok=True)
    ext = ".exe" if plat == "windows" else ""
    exe = build_dir / f"{stem}_{lane}{ext}"
    if lane == "cpp_clang_o2_lto":
        cmd = [str(clang_bin), "-std=c++17", "-O2", "-flto"]
        if cpp_use_lld:
            cmd.append("-fuse-ld=lld")
        cmd.extend(["-Wall", "-Wextra", "-Werror", str(src_path), "-o", str(exe)])
    else:
        spec_map: Dict[str, Tuple[str, Tuple[str, ...]]] = {
            "br_adaptive": ("br-adaptive", ()),
            "sscc": ("sscc", ()),
            "br_adaptive_counters": ("br-adaptive", ("--runtime-counters-json",)),
            "sscc_counters": ("sscc", ("--runtime-counters-json",)),
            "sscc_no_elision_counters": ("sscc", ("--sscc-elision=none", "--runtime-counters-json")),
        }
        cc, extra = spec_map[lane]
        cmd = [
            str(talqor_bin), "build", str(src_path),
            "--backend=llvm", f"--cycle-collector={cc}", "-O2",
            *extra, "-o", str(exe),
        ]
        if use_thinlto and plat == "windows":
            cmd.append("--thinlto")

    t0 = time.perf_counter()
    cp = subprocess.run(
        cmd, cwd=str(cwd), env=dict(env),
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        timeout=timeout_sec, check=False,
    )
    elapsed = time.perf_counter() - t0
    if cp.returncode != 0 or not exe.is_file():
        raise RuntimeError(
            f"Build failed for {stem}/{lane} (rc={cp.returncode}):\n"
            f"CMD: {' '.join(cmd)}\nSTDOUT:\n{cp.stdout}\nSTDERR:\n{cp.stderr}"
        )
    return exe, elapsed, exe.stat().st_size


def run_pinned_proc(
    cmd: Sequence[str],
    *,
    cwd: Path,
    env: Mapping[str, str],
    plat: str,
    win_proc_mod: Any,
    win_cpu_mask: Optional[int],
    win_measure_job_rss: bool,
    linux_cpu_id: Optional[int],
    linux_rss_wrapper: Optional[Path],
    timeout_sec: float,
    label: str,
) -> Dict[str, Any]:
    if plat == "windows" and win_proc_mod is not None:
        t0_ns = time.perf_counter_ns()
        res = win_proc_mod.run_process(
            list(cmd),
            cwd=cwd,
            env=env,
            timeout_sec=timeout_sec,
            label=label,
            cpu_affinity_mask=win_cpu_mask,
            measure_job_rss=win_measure_job_rss,
        )
        wall_ns = max(time.perf_counter_ns() - t0_ns, int(round(res.elapsed_sec * 1e9)))
        peak_rss = res.peak_job_mem_bytes if (win_measure_job_rss and res.peak_job_mem_bytes) else res.peak_rss_bytes
        return {
            "stdout": res.stdout,
            "stderr": res.stderr,
            "wall_ns": wall_ns,
            "peak_rss_bytes": peak_rss,
            "rss_source": "win32_job_object" if (win_measure_job_rss and res.job_object_ok) else "win32_peak_working_set",
            "affinity_verified": bool(res.affinity_verified),
        }

    if plat == "linux" and linux_rss_wrapper is not None:
        with tempfile.TemporaryDirectory(prefix="talqor_7d_rss_") as md:
            meta_path = Path(md) / "meta.json"
            wrapped = [str(linux_rss_wrapper), "--meta-file", str(meta_path)]
            if linux_cpu_id is not None:
                wrapped.extend(["--core", str(linux_cpu_id)])
            wrapped.extend(["--", *cmd])
            t0_ns = time.perf_counter_ns()
            cp = subprocess.run(
                wrapped, cwd=str(cwd), env=dict(env),
                capture_output=True, text=True, encoding="utf-8", errors="replace",
                timeout=timeout_sec, check=False,
            )
            outer_wall_ns = time.perf_counter_ns() - t0_ns
            if not meta_path.is_file():
                raise RuntimeError(f"{label}: measure_rss_exec wrote no meta (rc={cp.returncode}):\n{cp.stderr}")
            rmeta = json.loads(meta_path.read_text(encoding="utf-8"))
            rc = int(rmeta.get("exit_code", cp.returncode))
            if rc != 0:
                raise RuntimeError(f"{label} failed (rc={rc}):\n{cp.stdout}\n{cp.stderr}")
            rss_kb = int(rmeta.get("ru_maxrss_kb", -1))
            return {
                "stdout": cp.stdout,
                "stderr": cp.stderr,
                "wall_ns": int(rmeta.get("wall_ns", outer_wall_ns)),
                "peak_rss_bytes": rss_kb * 1024 if rss_kb > 0 else None,
                "rss_source": "measure_rss_exec",
                "affinity_verified": (linux_cpu_id is not None),
            }

    wrapped = (
        ["taskset", "-c", str(linux_cpu_id), *cmd]
        if (plat == "linux" and linux_cpu_id is not None and shutil.which("taskset"))
        else list(cmd)
    )
    t0_ns = time.perf_counter_ns()
    cp = subprocess.run(
        wrapped, cwd=str(cwd), env=dict(env),
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        timeout=timeout_sec, check=False,
    )
    wall_ns = time.perf_counter_ns() - t0_ns
    if cp.returncode != 0:
        raise RuntimeError(f"{label} failed (rc={cp.returncode}):\n{cp.stdout}\n{cp.stderr}")
    return {
        "stdout": cp.stdout,
        "stderr": cp.stderr,
        "wall_ns": wall_ns,
        "peak_rss_bytes": None,
        "rss_source": "none",
        "affinity_verified": (plat == "linux" and linux_cpu_id is not None and bool(shutil.which("taskset"))),
    }


# ---------------------------------------------------------------------------
# Feature extraction & parity validation
# ---------------------------------------------------------------------------

def _get_num(d: Mapping[str, Any], keys: Sequence[str], default: Optional[float] = None) -> Optional[float]:
    for k in keys:
        if k in d and d[k] is not None and not isinstance(d[k], bool):
            return float(d[k])
    return default


def _require_num(d: Mapping[str, Any], keys: Sequence[str], ctx: str) -> float:
    v = _get_num(d, keys, None)
    if v is None or not math.isfinite(v):
        raise ValueError(f"{ctx}: missing/non-finite counter key(s) {list(keys)}")
    return v


def extract_features_from_counters(
    br_ctr: Mapping[str, Any],
    sscc_ctr: Mapping[str, Any],
    sscc_none_ctr: Optional[Mapping[str, Any]],
    *,
    context: str,
) -> Tuple[Dict[str, float], Dict[str, Any]]:
    d_nz = _get_num(br_ctr, ("arc_decref_nonzero",), None)
    if d_nz is None:
        cyc = _get_num(br_ctr, ("decref_nonzero_cycle_capable",), None)
        acy = _get_num(br_ctr, ("decref_nonzero_acyclic",), None)
        if cyc is not None and acy is not None:
            d_nz = cyc + acy
        else:
            raise ValueError(f"{context}: missing arc_decref_nonzero on BR lane")
    p_enq = _require_num(br_ctr, ("purple_enqueued",), f"{context}:BR")
    s_full = _require_num(sscc_ctr, ("sscc_dyn_barriers_executed", "witness_checks"), f"{context}:SSCC")

    if sscc_none_ctr is not None:
        s_none = _require_num(sscc_none_ctr, ("sscc_dyn_barriers_executed", "witness_checks"), f"{context}:SSCC_NONE")
        if s_none > 0.0:
            raw_e = 1.0 - (s_full / s_none)
            if raw_e < -0.05:
                raise ValueError(f"{context}: S_full={s_full} >> S_none={s_none} (e={raw_e:.3f})")
            e_dyn = min(1.0, max(0.0, raw_e))
            s_tot = s_none if raw_e >= 0.0 else s_full
        else:
            e_dyn = 0.0
            s_tot = 0.0
        e_source = "dynamic_elision_ablation"
    else:
        elim = _get_num(sscc_ctr, ("sscc_barriers_eliminated_total",), None)
        tot_st = _get_num(sscc_ctr, ("sscc_barriers_total",), None)
        if elim is not None and tot_st is not None and tot_st > 0.0:
            e_stat = max(0.0, min(1.0, elim / tot_st))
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
        else:
            s_tot = s_full
            e_dyn = 0.0
            e_source = "zero_none_unavailable"

    i_w = _require_num(sscc_ctr, ("sscc_witnesses_inserted", "sscc_witness_inserted", "witness_insertions"), f"{context}:SSCC")
    w_br = _require_num(br_ctr, ("total_nodes_visited",), f"{context}:BR") + _require_num(br_ctr, ("total_edges_visited",), f"{context}:BR")
    w_sscc = _require_num(sscc_ctr, ("total_nodes_visited",), f"{context}:SSCC") + _require_num(sscc_ctr, ("total_edges_visited",), f"{context}:SSCC")
    m_w = _get_num(sscc_ctr, ("sscc_witness_maint_ops",), None)
    if m_w is None:
        m_w = sum(
            _get_num(sscc_ctr, (k,), 0.0) or 0.0
            for k in (
                "sscc_witness_promotions",
                "sscc_witness_acyclic_discards",
                "sscc_witness_compressed_discards",
                "sscc_witness_removed_from_old",
                "sscc_witness_unbuffered_on_arc_free",
                "sscc_witness_unbuffered_on_white_free",
            )
        )
    f_minor = _get_num(sscc_ctr, ("sscc_minor_collects",), 0.0) or 0.0
    f_major = _get_num(sscc_ctr, ("sscc_major_collects",), 0.0) or 0.0
    f_br = _get_num(br_ctr, ("gc_collects",), 0.0) or 0.0

    # Strict honest reporting matching run_blind_evaluation.py: never assert exact unless emitted.
    inline_exact = bool(
        (br_ctr.get("inline_fastpaths_exact") is True or br_ctr.get("inline_arc_fast_paths_disabled") is True)
        and (sscc_ctr.get("inline_fastpaths_exact") is True or sscc_ctr.get("inline_arc_fast_paths_disabled") is True)
    )
    feats: Dict[str, float] = {
        "D_nz": float(d_nz),
        "P_enq": float(p_enq),
        "S": float(s_tot),
        "e": float(e_dyn),
        "I_W": float(i_w),
        "W_scan_BR": float(w_br),
        "W_scan_SSCC": float(w_sscc),
        "M_W": float(m_w),
        "F_BR": float(f_br),
        "F_minor": float(f_minor),
        "F_major": float(f_major),
    }
    meta: Dict[str, Any] = {
        "e_source": e_source,
        "S_full_executed": float(s_full),
        "inline_fastpaths_exact": inline_exact,
        "inline_fastpaths_note": (
            "Explicitly attested by counter JSON" if inline_exact
            else "Counter JSON does not emit inline_fastpaths_exact flag; note lib.rs disables inline_arc_fast_paths under --runtime-counters-json"
        ),
        "sscc_purple_enqueued": _get_num(sscc_ctr, ("purple_enqueued",), None),
        "allocation_count_br": _get_num(br_ctr, ("allocation_count",), None),
        "allocation_bytes_br": _get_num(br_ctr, ("allocation_bytes",), None),
        "allocation_count_sscc": _get_num(sscc_ctr, ("allocation_count",), None),
        "arc_deallocations_br": _get_num(br_ctr, ("arc_deallocations",), None),
        "arc_deallocations_sscc": _get_num(sscc_ctr, ("arc_deallocations",), None),
    }
    return feats, meta


def validate_counter_gates(
    label: str,
    br_ctr: Mapping[str, Any],
    sscc_ctr: Mapping[str, Any],
    sscc_none_ctr: Optional[Mapping[str, Any]] = None,
    *,
    max_exit_delta: int = DEFAULT_EXIT_DELTA_MAX,
) -> List[str]:
    errs: List[str] = []
    for name, c in (("sscc", sscc_ctr), ("sscc_no_elision", sscc_none_ctr)):
        if c is None:
            continue
        pe = int(c.get("purple_enqueued", -1))
        if pe != 0:
            errs.append(f"{label}/{name}: purple_enqueued={pe} != 0")
    for name, c in (("br_adaptive", br_ctr), ("sscc", sscc_ctr), ("sscc_no_elision", sscc_none_ctr)):
        if c is None:
            continue
        alloc = c.get("allocation_count")
        dealloc = c.get("arc_deallocations")
        if alloc is not None and dealloc is not None:
            delta = int(alloc) - int(dealloc)
            if delta < 0 or delta > max_exit_delta:
                errs.append(f"{label}/{name}: live-at-exit delta={delta} out of [0, {max_exit_delta}] (alloc={alloc}, dealloc={dealloc})")
    ba, bd = br_ctr.get("allocation_count"), br_ctr.get("arc_deallocations")
    sa, sd = sscc_ctr.get("allocation_count"), sscc_ctr.get("arc_deallocations")
    if None not in (ba, bd, sa, sd) and (int(ba), int(bd)) != (int(sa), int(sd)):
        errs.append(f"{label}: alloc/dealloc mismatch BR=({ba},{bd}) vs SSCC=({sa},{sd})")
    return errs


# ---------------------------------------------------------------------------
# Audit README item 4: optional RQ7 nearest-neighbor (log2 x, y) selector
# ---------------------------------------------------------------------------

def _nearest_smaller_tie(val: float, grid: Sequence[float]) -> int:
    best_i = 0
    best_d = abs(val - grid[0])
    for i in range(1, len(grid)):
        d = abs(val - grid[i])
        if d < best_d - 1e-12:
            best_d = d
            best_i = i
    return best_i


def evaluate_rq7_nearest_neighbor(
    rq7_payload: Mapping[str, Any],
    records: Sequence[Mapping[str, Any]],
    *,
    pair_id: str,
    horizons: Sequence[int] = DEFAULT_HORIZONS,
) -> Dict[str, Any]:
    """Apply frozen Audit README item 4 nearest-neighbor rule from `analyze_rq7.py` JSON."""
    comps = rq7_payload.get("comparisons") or {}
    if pair_id not in comps:
        raise ValueError(f"RQ7 grid JSON missing comparison {pair_id!r}; present={sorted(comps)}")
    cells = comps[pair_id]["cells"]
    log2_x_grid = [math.log2(x) for x in RQ7_X_AXIS]
    y_pct_grid = [float(y) for y in RQ7_Y_AXIS]

    def _cid(x: int, y: int) -> str:
        return f"X{x:03d}Y{y:03d}"

    col_mean_L: Dict[int, Optional[float]] = {}
    for x in RQ7_X_AXIS:
        vals = [
            float(cells[_cid(x, y)]["L_mean"])
            for y in RQ7_Y_AXIS
            if cells.get(_cid(x, y), {}).get("L_mean") is not None
        ]
        col_mean_L[x] = (math.fsum(vals) / len(vals)) if vals else None

    out: Dict[str, Dict[str, Any]] = {}
    for pol, use_2d in (("1D_x_nn_rq7", False), ("2D_xy_nn_rq7", True)):
        per_app: Dict[str, Any] = {}
        accs: List[float] = []
        nt_accs: List[float] = []
        regs_before: List[float] = []
        regs_k: Dict[str, List[float]] = {str(k): [] for k in horizons}
        covered = 0

        for r in records:
            feats = r["features"]
            s_val = float(feats["S"])
            px = (float(feats["D_nz"]) / s_val) if s_val > 0.0 else None
            py_frac = r.get("y_survival_logical")
            py_pct = (float(py_frac) * 100.0) if py_frac is not None else None
            in_x = px is not None and math.isfinite(px) and (RQ7_X_AXIS[0] <= px <= RQ7_X_AXIS[-1])
            in_y = py_pct is not None and math.isfinite(py_pct) and (RQ7_Y_AXIS[0] <= py_pct <= RQ7_Y_AXIS[-1])
            pick_sscc = False
            cov_ok = False
            nearest: Any = None
            if use_2d:
                if in_x and in_y and px is not None and py_pct is not None:
                    xn = RQ7_X_AXIS[_nearest_smaller_tie(math.log2(px), log2_x_grid)]
                    yn = RQ7_Y_AXIS[_nearest_smaller_tie(py_pct, y_pct_grid)]
                    nearest = [xn, yn]
                    rg = cells.get(_cid(xn, yn), {}).get("R_gm")
                    if rg is not None:
                        pick_sscc = float(rg) < 1.0
                        cov_ok = True
            else:
                if in_x and px is not None:
                    xn = RQ7_X_AXIS[_nearest_smaller_tie(math.log2(px), log2_x_grid)]
                    nearest = [xn]
                    cm = col_mean_L.get(xn)
                    if cm is not None:
                        pick_sscc = float(cm) < 0.0
                        cov_ok = True
            if cov_ok:
                covered += 1

            t_br = float(r["obs_T_BR_ns"])
            t_sscc = float(r["obs_T_SSCC_ns"])
            chosen = t_sscc if pick_sscc else t_br
            oracle = min(t_br, t_sscc)
            obs_sscc = t_sscc < t_br
            prof_ns = float(r.get("obs_profile_2d_ns" if use_2d else "obs_profile_1d_ns") or 0.0)
            reg_b = 100.0 * (chosen - oracle) / oracle
            reg_by_k = {str(k): 100.0 * ((chosen + prof_ns / float(k)) - oracle) / oracle for k in horizons}
            acc = 100.0 if (pick_sscc == obs_sscc) else 0.0
            accs.append(acc)
            if not bool(r.get("obs_ratio_ci_spans_1", False)):
                nt_accs.append(acc)
            regs_before.append(reg_b)
            for k in horizons:
                regs_k[str(k)].append(reg_by_k[str(k)])
            per_app[str(r["app_stem"])] = {
                "nearest_grid": nearest,
                "covered": cov_ok,
                "pick": "SSCC" if pick_sscc else "BR",
                "obs_winner": "SSCC" if obs_sscc else "BR",
                "regret_before_prof_pct": reg_b,
                "regret_after_prof_pct_by_K": reg_by_k,
            }

        n = len(records)
        out[pol] = {
            "pair_id": pair_id,
            "coverage_pct": (100.0 * covered / n) if n else 0.0,
            "before_profiling": {
                "mean_regret_pct": math.fsum(regs_before) / n if n else 0.0,
                "acc_all_pct": math.fsum(accs) / n if n else 0.0,
                "acc_nontie_pct": (math.fsum(nt_accs) / len(nt_accs)) if nt_accs else None,
            },
            "after_profiling": {
                "mean_regret_pct": math.fsum(regs_k["1"]) / n if n else 0.0,
                "horizon_K": 1,
                "by_horizon_K": {str(k): math.fsum(regs_k[str(k)]) / n for k in horizons} if n else {},
            },
            "per_app": per_app,
        }
    return out


# ---------------------------------------------------------------------------
# Invoke evaluate_cost_model_v7d.py & build C21-compliant report
# ---------------------------------------------------------------------------

def default_evaluator_script() -> Path:
    here = Path(__file__).resolve().parent
    for cand in (
        here.parent / "phase7d_costmodel" / "evaluate_cost_model_v7d.py",
        here / "evaluate_cost_model_v7d.py",
    ):
        if cand.is_file():
            return cand
    return here.parent / "phase7d_costmodel" / "evaluate_cost_model_v7d.py"


def invoke_cost_model_v7d(
    *,
    evaluator_script: Path,
    manifest_path: Path,
    calibrated_path: Path,
    observations_path: Path,
    output_path: Path,
    delta: float = DEFAULT_DELTA,
    x_threshold: float = DEFAULT_FROZEN_X_THRESHOLD,
    xy_rule_json: Optional[Path] = None,
    cal_raw_json: Optional[Path] = None,
) -> Dict[str, Any]:
    if not evaluator_script.is_file():
        raise FileNotFoundError(f"Missing evaluate_cost_model_v7d.py: {evaluator_script}")
    cmd = [
        sys.executable, str(evaluator_script),
        "--manifest", str(manifest_path),
        "--calibrated", str(calibrated_path),
        "--observations", str(observations_path),
        "--delta", str(delta),
        "--x-threshold", str(x_threshold),
        "--output", str(output_path),
    ]
    if xy_rule_json is not None:
        cmd.extend(["--xy-rule-json", str(xy_rule_json)])
    if cal_raw_json is not None:
        cmd.extend(["--cal-raw", str(cal_raw_json)])
    cp = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False)
    if cp.returncode != 0:
        raise RuntimeError(f"evaluate_cost_model_v7d.py failed (rc={cp.returncode}):\n{cp.stdout}\n{cp.stderr}")
    return json.loads(output_path.read_text(encoding="utf-8"))


def build_c21_selector_comparison(
    v7d_payload: Mapping[str, Any],
    *,
    rq7_nn_result: Optional[Mapping[str, Any]] = None,
) -> Tuple[Dict[str, Any], Dict[str, str]]:
    """Translate `evaluate_cost_model_v7d.py` policy outputs into C21 `selector_comparison`."""
    policies = (
        v7d_payload["result"]["selector_comparisons"]["HELD_OUT_BLIND"]["policies"]
    )
    sel_cmp: Dict[str, Any] = {}
    unavailable: Dict[str, str] = {}

    for pkey in ("Always-SSCC", "Always-BR", "1D_x_only", "2D_xy", "7_param_profile"):
        pobj = policies.get(pkey)
        if not isinstance(pobj, Mapping):
            unavailable[pkey] = "missing from evaluate_cost_model_v7d output"
            continue
        if pobj.get("status") != "OK":
            if pkey == "2D_xy" and rq7_nn_result and "2D_xy_nn_rq7" in rq7_nn_result:
                nn = rq7_nn_result["2D_xy_nn_rq7"]
                sel_cmp["2D_xy"] = {
                    "source": "rq7_nearest_neighbor_audit_item4",
                    "coverage_pct": nn["coverage_pct"],
                    "before_profiling": nn["before_profiling"],
                    "after_profiling": nn["after_profiling"],
                    "per_app": nn["per_app"],
                }
            else:
                unavailable[pkey] = str(pobj.get("reason") or pobj.get("status"))
            continue
        aw = pobj["app_weighted"]
        cw = pobj["config_weighted"]
        after_k = aw["mean_regret_after_prof_pct_by_horizon_K"]
        sel_cmp[pkey] = {
            "source": "evaluate_cost_model_v7d",
            "before_profiling": {
                "mean_regret_pct": aw["mean_regret_before_prof_pct"],
                "max_app_regret_pct": aw["max_app_regret_before_prof_pct"],
                "config_weighted_mean_regret_pct": cw["mean_regret_before_prof_pct"],
                "acc_all_pct": aw["acc_all_pct"],
                "acc_nontie_pct": aw["acc_nontie_pct"],
            },
            "after_profiling": {
                "mean_regret_pct": after_k["1"],
                "horizon_K": 1,
                "config_weighted_mean_regret_pct": cw["mean_regret_after_prof_pct_by_horizon_K"]["1"],
                "by_horizon_K": after_k,
                "breakeven_runs_vs_always_sscc": cw["breakeven_runs_vs_always_sscc"],
                "breakeven_runs_vs_always_br": cw["breakeven_runs_vs_always_br"],
                "profiling_cost_sources": cw["profiling_cost_sources"],
            },
            "per_app": aw["per_app"],
        }
    return sel_cmp, unavailable


def render_markdown_report(report: Mapping[str, Any]) -> str:
    lines: List[str] = [
        f"# Phase 7D Unseen Bidirectional Blind-Test Report (`{report['platform_tag']}`)",
        "",
        f"- Generated UTC: `{report['generated_utc']}`",
        f"- Pre-registration commit: `{report['preregistration_git_commit']}`",
        f"- Pre-registration manifest SHA-256: `{report['preregistration_sha256']}`",
        f"- Hash checks passed: `{sum(1 for h in report['hash_checks'] if h['ok'])}/{len(report['hash_checks'])}`",
        f"- Zero-data-leakage verified: `{report['zero_data_leakage_verified']}`",
        f"- Bidirectional winner coverage: `SSCC_faster={report['bidirectional_coverage']['sscc_faster']}`, `BR_faster={report['bidirectional_coverage']['br_faster']}`",
        f"- All parity/purple/exit gates OK: **`{report['all_gates_ok']}`**",
        "",
        "## Per-App Blind Evaluation (`test_args` Paired Timing, `profile_args` Features)",
        "",
        "| Stratum | App | `obs_T_BR` (ms) | `obs_T_SSCC` (ms) | Obs `SSCC/BR` [95% CI] | Winner | `x = D_nz/S` | `y` (`source`) | `e` (`source`) | 7-param Pred | Prof 1D/2D/7p (ms) |",
        "| --- | --- | ---: | ---: | --- | :---: | ---: | --- | --- | :---: | --- |",
    ]
    for r in report["unseen_records"]:
        ci = r.get("obs_ratio_ci95")
        ci_s = f"[{ci[0]:.3f}, {ci[1]:.3f}]" if isinstance(ci, list) and len(ci) == 2 else "n/a"
        x_s = f"{r['x_Dnz_over_S']:.3f}" if r.get("x_Dnz_over_S") is not None else "inf"
        y_s = f"{r['y_survival_logical']:.3f} (`{r.get('y_source')}`)" if r.get("y_survival_logical") is not None else "n/a"
        p1 = float(r.get("obs_profile_1d_ns") or 0.0) / 1e6
        p2 = float(r.get("obs_profile_2d_ns") or 0.0) / 1e6
        p7 = float(r.get("obs_profile_7param_ns") or 0.0) / 1e6
        lines.append(
            f"| `{r['stratum_code']}` | `{r['app_stem']}` | {r['obs_T_BR_ns'] / 1e6:.2f} | "
            f"{r['obs_T_SSCC_ns'] / 1e6:.2f} | {r['obs_ratio']:.3f}x {ci_s} | `{r['obs_winner']}` | "
            f"{x_s} | {y_s} | {r['e']:.3f} (`{r['e_source']}`) | `{r['pred_winner']}` | "
            f"{p1:.1f}/{p2:.1f}/{p7:.1f} |"
        )

    lines.extend([
        "",
        "## App-Weighted Selector Regret (Before & After Measured Profiling Cost)",
        "",
        "| Selector | Acc All / Non-Tie | Regret Before (%) | Regret After K=1 (%) | K=10 (%) | K=50 (%) | K=100 (%) |",
        "| --- | --- | ---: | ---: | ---: | ---: | ---: |",
    ])
    for name, s in report["selector_comparison"].items():
        bf = s["before_profiling"]
        af = s["after_profiling"]
        bk = af.get("by_horizon_K") or {}
        nt_s = f"{bf['acc_nontie_pct']:.1f}%" if bf.get("acc_nontie_pct") is not None else "n/a"
        lines.append(
            f"| `{name}` | {bf.get('acc_all_pct', 0.0):.1f}% / {nt_s} | "
            f"{bf['mean_regret_pct']:.2f}% | {af['mean_regret_pct']:.2f}% | "
            f"{bk.get('10', af['mean_regret_pct']):.2f}% | {bk.get('50', af['mean_regret_pct']):.2f}% | "
            f"{bk.get('100', af['mean_regret_pct']):.2f}% |"
        )
    if report.get("selector_comparison_unavailable"):
        lines.extend(["", "Unavailable selectors:"])
        for k, reason in report["selector_comparison_unavailable"].items():
            lines.append(f"- `{k}`: {reason}")
    if report.get("gate_errors"):
        lines.extend(["", "## Gate Errors", ""])
        for err in report["gate_errors"]:
            lines.append(f"- {err}")
    lines.append("")
    return "\n".join(lines)


def assemble_final_report(
    *,
    platform_tag: str,
    prereg_commit: str,
    manifest_sha: str,
    manifest_path: Path,
    calibrated_payload: Mapping[str, Any],
    calibrated_path: Path,
    hash_checks: List[Dict[str, Any]],
    profile_records: Sequence[Mapping[str, Any]],
    v7d_payload: Mapping[str, Any],
    rq7_nn_result: Optional[Mapping[str, Any]],
    test_diag_v7d: Optional[Mapping[str, Any]],
    compile_meta: Mapping[str, Any],
    host_meta: Mapping[str, Any],
    timing_details: Mapping[str, Any],
    unified_budget_results: Optional[Mapping[str, Any]],
    gate_errors: Sequence[str],
) -> Dict[str, Any]:
    sel_cmp, sel_unavail = build_c21_selector_comparison(v7d_payload, rq7_nn_result=rq7_nn_result)
    enriched_by_id = {
        str(r["id"]): r for r in v7d_payload["result"]["per_config_table"]
    }
    raw_by_id = {str(r["id"]): r for r in profile_records}

    unseen_records: List[Dict[str, Any]] = []
    sscc_faster = 0
    br_faster = 0
    for rec_id, enr in enriched_by_id.items():
        raw = raw_by_id[rec_id]
        ci = enr.get("obs_ratio_ci95")
        if isinstance(ci, list) and len(ci) == 2:
            if float(ci[1]) < 1.0:
                sscc_faster += 1
            elif float(ci[0]) > 1.0:
                br_faster += 1
        elif float(enr["obs_ratio"]) < 0.95:
            sscc_faster += 1
        elif float(enr["obs_ratio"]) > 1.05:
            br_faster += 1

        merged_rec = dict(enr)
        merged_rec.update({
            "stratum_id": raw["stratum_id"],
            "stratum_code": raw["stratum_code"],
            "y_source": raw["y_source"],
            "stats_entity_retention": raw.get("stats_entity_retention"),
            "obs_profile_1d_ns": raw["obs_profile_1d_ns"],
            "obs_profile_2d_ns": raw["obs_profile_2d_ns"],
            "obs_profile_7param_ns": raw["obs_profile_7param_ns"],
            "profile_cost_breakdown": raw["profile_cost_breakdown"],
            "rss_median_mb_by_lane": raw.get("rss_median_mb_by_lane"),
            "checksum": raw.get("checksum"),
            "stats": raw.get("stats"),
            "vs_br_adaptive_stats": raw.get("vs_br_adaptive_stats"),
            "vs_cpp_stats": raw.get("vs_cpp_stats"),
        })
        unseen_records.append(merged_rec)

    all_ok = (
        len(gate_errors) == 0
        and all(bool(h["ok"]) for h in hash_checks)
        and bool(calibrated_payload.get("zero_data_leakage_verified") is True)
    )
    return _json_safe({
        "schema_version": REPORT_SCHEMA_VERSION,
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "platform_tag": platform_tag,
        "platform": calibrated_payload.get("platform"),
        "zero_data_leakage_verified": bool(calibrated_payload.get("zero_data_leakage_verified") is True),
        "preregistration_manifest": str(manifest_path),
        "preregistration_git_commit": prereg_commit,
        "preregistration_sha256": manifest_sha,
        "calibration_file": str(calibrated_path),
        "calibration_sha256": calibrated_payload.get("calibration_input_sha256"),
        "hash_checks": hash_checks,
        "bidirectional_coverage": {
            "sscc_faster": sscc_faster,
            "br_faster": br_faster,
            "n_apps": len(unseen_records),
            "bidirectional_ok": (sscc_faster >= 1 and br_faster >= 1),
        },
        "unseen_records": unseen_records,
        "selector_comparison": sel_cmp,
        "selector_comparison_unavailable": sel_unavail,
        "cost_model_v7d_eval": v7d_payload,
        "rq7_nearest_neighbor_extrapolation": rq7_nn_result,
        "test_args_ratio_accuracy_diagnostic": {
            "diagnostic_only_not_used_for_selection": True,
            "eval": test_diag_v7d,
        } if test_diag_v7d is not None else None,
        "unified_budget_results": unified_budget_results,
        "compile_metadata": compile_meta,
        "host_metadata": host_meta,
        "timing_protocol": timing_details,
        "all_gates_ok": all_ok,
        "gate_errors": list(gate_errors),
    })


# ---------------------------------------------------------------------------
# Subcommand 2: run-eval
# ---------------------------------------------------------------------------

def cmd_run_eval(args: argparse.Namespace) -> int:
    repo_root = Path(args.repo_root).resolve()
    manifest_path = Path(args.manifest) if args.manifest else (repo_root / DEFAULT_MANIFEST_REL)
    manifest_path = manifest_path.resolve()
    calibrated_path = Path(args.calibrated).resolve()
    plat = resolve_platform(args.platform)
    platform_tag = "windows" if plat == "windows" else "linux_xeon"
    out_json = Path(args.out_json) if args.out_json else (repo_root / DEFAULT_RESULTS_REL / f"phase7d_unseen_blind_{platform_tag}.json")
    out_md = Path(args.out_md) if args.out_md else (repo_root / DEFAULT_RESULTS_REL / f"phase7d_unseen_blind_{platform_tag}.md")
    obs_json = out_json.parent / f"observations_phase7d_{platform_tag}.json"
    v7d_json = out_json.parent / f"cost_model_v7d_phase7d_{platform_tag}.json"
    build_dir = Path(args.build_dir) if args.build_dir else (repo_root / DEFAULT_EXT_REL / "build" / f"phase7d_blind_{platform_tag}")
    evaluator_script = Path(args.evaluator_script).resolve() if args.evaluator_script else default_evaluator_script()

    # 1. Strict manifest SHA-256 + git freeze commit enforcement BEFORE compiling/running!
    manifest, hash_checks, prereg_commit, manifest_sha = verify_manifest_and_git_freeze(
        manifest_path, repo_root, expected_commit=args.expected_commit
    )
    calibrated_payload = json.loads(calibrated_path.read_text(encoding="utf-8"))
    if calibrated_payload.get("zero_data_leakage_verified") is not True:
        raise ValueError("REFUSING run-eval: calibrated constants missing zero_data_leakage_verified == true")

    ext_y_map: Dict[str, Any] = {}
    if args.y_profiles_json:
        ext_y_map = json.loads(Path(args.y_profiles_json).read_text(encoding="utf-8"))

    talqor_bin = Path(args.talqor_bin).resolve() if args.talqor_bin else (
        repo_root / "target" / "release" / ("talqor.exe" if plat == "windows" else "talqor")
    )
    clang_bin = Path(args.clang_bin) if args.clang_bin else (
        Path(shutil.which("clang++") or (r"G:\Programs\LLVM\bin\clang++.exe" if plat == "windows" else "clang++"))
    )
    vcvars = Path(args.vcvars) if args.vcvars else Path(r"C:\Program Files\Microsoft Visual Studio\2022\Enterprise\VC\Auxiliary\Build\vcvars64.bat")
    llvm_bin = Path(args.llvm_bin) if args.llvm_bin else Path(r"G:\Programs\LLVM\bin")

    base_env = load_windows_msvc_llvm_env(os.environ, vcvars, llvm_bin) if plat == "windows" else dict(os.environ)
    thinlto_avail = detect_thinlto_available(talqor_bin, base_env) if plat == "windows" else False
    if args.thinlto_mode == "required" and plat == "windows" and not thinlto_avail:
        raise RuntimeError("Windows --thinlto-mode=required but talqor_rt_thinlto archive was not found")
    use_thinlto = (plat == "windows") and (args.thinlto_mode == "required" or (args.thinlto_mode == "auto" and thinlto_avail))
    cpp_use_lld = (plat == "windows") or bool(shutil.which("ld.lld") or shutil.which("lld"))

    # 2. CPU pinning & RSS helper setup.
    win_proc_mod = load_win_proc_module(repo_root) if plat == "windows" else None
    win_cpu_mask: Optional[int] = None
    linux_cpu_id: Optional[int] = None
    linux_rss_wrapper: Optional[Path] = None
    cpu_sel: Dict[str, Any] = {"profile": "none"}
    if plat == "windows" and args.pin_core != "none" and win_proc_mod is not None:
        sel = win_proc_mod.select_core_for_profile(args.pin_core, explicit_cpu=args.cpu_id)
        win_cpu_mask = sel.mask
        cpu_sel = sel.to_dict()
    elif plat == "linux":
        linux_cpu_id = DEFAULT_LINUX_CPU if args.cpu_id is None else args.cpu_id
        cpu_sel = {"profile": "explicit_linux_cpu", "cpu_index": linux_cpu_id}
        if not args.no_rss_wrapper:
            prebuilt = Path(args.rss_wrapper_bin) if args.rss_wrapper_bin else None
            linux_rss_wrapper, wmeta = build_linux_rss_wrapper(repo_root, build_dir, base_env, prebuilt)
            cpu_sel["measure_rss_exec_floor_kb"] = wmeta.get("ru_maxrss_kb")

    host_meta = probe_host_metadata(plat, cpu_sel)

    # 3. Compile all 6 apps across timed + counter + C++17 reference lanes.
    locked_apps = manifest["locked_unseen_apps"]
    selected_stems = sorted(locked_apps.keys())
    build_lanes = ("cpp_clang_o2_lto", "br_adaptive", "sscc", "br_adaptive_counters", "sscc_counters", "sscc_no_elision_counters")
    tasks: List[Tuple[str, str, Path]] = []
    for stem in selected_stems:
        entry = locked_apps[stem]
        for ln in build_lanes:
            src_rel = entry["cpp_file"] if ln == "cpp_clang_o2_lto" else entry["tq_file"]
            tasks.append((stem, ln, repo_root / src_rel))

    built_exes: Dict[Tuple[str, str], Path] = {}
    compile_meta: Dict[str, Dict[str, Any]] = {st: {} for st in selected_stems}
    workers = max(1, min(int(args.build_jobs), len(tasks)))
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = {
            ex.submit(
                compile_app_binary,
                stem=st, lane=ln, src_path=sp, build_dir=build_dir,
                talqor_bin=talqor_bin, clang_bin=clang_bin, plat=plat,
                use_thinlto=use_thinlto, cpp_use_lld=cpp_use_lld,
                env=base_env, cwd=repo_root, timeout_sec=args.timeout,
            ): (st, ln)
            for (st, ln, sp) in tasks
        }
        for fut in as_completed(futs):
            st, ln = futs[fut]
            exe, bsec, bbytes = fut.result()
            built_exes[(st, ln)] = exe
            compile_meta[st][ln] = {"build_sec": round(bsec, 4), "binary_bytes": bbytes, "thinlto": use_thinlto and ln != "cpp_clang_o2_lto"}
            print(f"[build] {st}/{ln}: {bsec:.2f}s ({bbytes / 1024.0:.1f} KB)", flush=True)

    # 4. Independent `profile_args` profiling (separate counter runs, samples=1, warmup=0).
    gate_errors: List[str] = []
    profile_data: Dict[str, Dict[str, Any]] = {}
    for stem in selected_stems:
        spec = UNSEEN_BY_STEM[stem]
        p_args = [1, 0, *[int(x) for x in locked_apps[stem]["profile_args"][2:]]]
        str_args = [str(x) for x in p_args]
        ctrs: Dict[str, Dict[str, Any]] = {}
        walls: Dict[str, int] = {}
        ref_chk: Optional[int] = None
        ref_stats: Optional[List[int]] = None

        for ln in ("br_adaptive_counters", "sscc_counters", "sscc_no_elision_counters", "cpp_clang_o2_lto"):
            res = run_pinned_proc(
                [str(built_exes[(stem, ln)]), *str_args],
                cwd=repo_root / DEFAULT_EXT_REL, env=base_env, plat=plat,
                win_proc_mod=win_proc_mod, win_cpu_mask=win_cpu_mask,
                win_measure_job_rss=args.measure_job_rss,
                linux_cpu_id=linux_cpu_id, linux_rss_wrapper=linux_rss_wrapper,
                timeout_sec=args.timeout, label=f"profile:{stem}/{ln}",
            )
            parsed = parse_app_output(res["stdout"], expected_samples=1, label=f"profile:{stem}/{ln}")
            walls[ln] = int(res["wall_ns"])
            if ref_chk is None:
                ref_chk, ref_stats = parsed["checksum"], parsed["stats"]
            elif parsed["checksum"] != ref_chk or parsed["stats"] != ref_stats:
                gate_errors.append(
                    f"profile parity mismatch {stem}/{ln}: got=({parsed['checksum']}, {parsed['stats']}) vs ({ref_chk}, {ref_stats})"
                )
            if ln != "cpp_clang_o2_lto":
                cobj = parse_last_json_object(res["stderr"])
                if not isinstance(cobj, dict):
                    raise RuntimeError(f"profile:{stem}/{ln}: missing RUNTIME_COUNTERS_JSON on stderr")
                ctrs[ln] = cobj

        gate_errors.extend(
            validate_counter_gates(
                f"profile:{stem}",
                ctrs["br_adaptive_counters"],
                ctrs["sscc_counters"],
                ctrs["sscc_no_elision_counters"],
            )
        )
        feats, fmeta = extract_features_from_counters(
            ctrs["br_adaptive_counters"],
            ctrs["sscc_counters"],
            ctrs["sscc_no_elision_counters"],
            context=f"profile:{stem}",
        )
        ext_y = ext_y_map.get(stem)
        y_val, y_src, retention = compute_logical_y_from_stats(spec, ref_stats or [], ext_y)
        y_probe_ns = int(ext_y.get("profile_probe_ns", 0)) if isinstance(ext_y, Mapping) else 0
        prof_1d = walls["br_adaptive_counters"] + walls["sscc_no_elision_counters"]
        prof_2d = prof_1d + y_probe_ns
        prof_7p = walls["br_adaptive_counters"] + walls["sscc_counters"] + walls["sscc_no_elision_counters"]
        profile_data[stem] = {
            "features": feats,
            "fmeta": fmeta,
            "y_survival_logical": y_val,
            "y_source": y_src,
            "stats_entity_retention": retention,
            "obs_profile_1d_ns": prof_1d,
            "obs_profile_2d_ns": prof_2d,
            "obs_profile_7param_ns": prof_7p,
            "profile_cost_breakdown": {
                "br_counters_wall_ns": walls["br_adaptive_counters"],
                "sscc_counters_wall_ns": walls["sscc_counters"],
                "sscc_no_elision_counters_wall_ns": walls["sscc_no_elision_counters"],
                "y_probe_wall_ns": y_probe_ns,
            },
            "profile_alloc_count": int(ctrs["br_adaptive_counters"].get("allocation_count", 0)),
            "profile_alloc_bytes": int(ctrs["br_adaptive_counters"].get("allocation_bytes", 0)),
        }
        print(f"[profile] {stem}: x={feats['D_nz']/max(1.0, feats['S']):.2f} y={y_val:.3f} e={feats['e']:.3f} prof7p={prof_7p/1e6:.1f}ms", flush=True)

    # 5. Counterbalanced paired pinned OS-process timing on `test_args` (n=30 default).
    timing_lanes = ("cpp_clang_o2_lto", "br_adaptive", "sscc")
    schedule = build_counterbalanced_schedule(timing_lanes, args.repeats)
    obs_records: List[Dict[str, Any]] = []
    unified_results: Dict[str, Any] = {}
    test_diag_records: List[Dict[str, Any]] = []

    for stem in selected_stems:
        entry = locked_apps[stem]
        t_args = [1, int(args.warmup), *[int(x) for x in entry["test_args"][2:]]]
        str_args = [str(x) for x in t_args]
        per_lane_ms: Dict[str, List[float]] = {ln: [] for ln in timing_lanes}
        per_lane_rss: Dict[str, List[int]] = {ln: [] for ln in timing_lanes}
        ref_chk: Optional[int] = None
        ref_stats: Optional[List[int]] = None

        for r, _pos, ln in schedule:
            cmd = [str(built_exes[(stem, ln)]), *str_args]
            assert_uninstrumented_cmd(cmd, label=f"test:{stem}/{ln}")
            res = run_pinned_proc(
                cmd, cwd=repo_root / DEFAULT_EXT_REL, env=base_env, plat=plat,
                win_proc_mod=win_proc_mod, win_cpu_mask=win_cpu_mask,
                win_measure_job_rss=args.measure_job_rss,
                linux_cpu_id=linux_cpu_id, linux_rss_wrapper=linux_rss_wrapper,
                timeout_sec=args.timeout, label=f"test:{stem}[r={r},{ln}]",
            )
            parsed = parse_app_output(res["stdout"], expected_samples=1, label=f"test:{stem}[r={r},{ln}]")
            if ref_chk is None:
                ref_chk, ref_stats = parsed["checksum"], parsed["stats"]
            elif parsed["checksum"] != ref_chk or parsed["stats"] != ref_stats:
                gate_errors.append(
                    f"test parity mismatch {stem}[r={r},{ln}]: got=({parsed['checksum']}, {parsed['stats']}) vs ({ref_chk}, {ref_stats})"
                )
            per_lane_ms[ln].append(float(parsed["total_ms"]))
            if isinstance(res["peak_rss_bytes"], int) and res["peak_rss_bytes"] > 0:
                per_lane_rss[ln].append(res["peak_rss_bytes"])

        br_sum = summarize_ms(per_lane_ms["br_adaptive"])
        ss_sum = summarize_ms(per_lane_ms["sscc"])
        vs_br = paired_log_stats(per_lane_ms["sscc"], per_lane_ms["br_adaptive"])
        vs_cpp = paired_log_stats(per_lane_ms["sscc"], per_lane_ms["cpp_clang_o2_lto"])
        rss_med_mb = {
            ln: round(float(statistics.median(v)) / (1024.0 * 1024.0), 3) if v else None
            for ln, v in per_lane_rss.items()
        }

        pd = profile_data[stem]
        obs_records.append({
            "id": stem,
            "app_stem": stem,
            "tier": "HELD_OUT_BLIND",
            "stratum_id": entry["stratum_id"],
            "stratum_code": entry["stratum_code"],
            "obs_T_BR_ns": float(br_sum["geomean_ms"]) * 1e6,
            "obs_T_SSCC_ns": float(ss_sum["geomean_ms"]) * 1e6,
            "obs_ratio_ci95": [float(vs_br["boot_ci95_low"]), float(vs_br["boot_ci95_high"])],
            "obs_ratio_ci_spans_1": bool(vs_br["ci_spans_1"]),
            "y_survival_logical": pd["y_survival_logical"],
            "y_source": pd["y_source"],
            "stats_entity_retention": pd["stats_entity_retention"],
            "e_source": pd["fmeta"]["e_source"],
            "inline_fastpaths_exact": pd["fmeta"]["inline_fastpaths_exact"],
            "features": pd["features"],
            "diagnostics": pd["fmeta"],
            "obs_profile_1d_ns": pd["obs_profile_1d_ns"],
            "obs_profile_2d_ns": pd["obs_profile_2d_ns"],
            "obs_profile_7param_ns": pd["obs_profile_7param_ns"],
            "profile_cost_breakdown": pd["profile_cost_breakdown"],
            "rss_median_mb_by_lane": rss_med_mb,
            "checksum": ref_chk,
            "stats": ref_stats,
            "vs_br_adaptive_stats": vs_br,
            "vs_cpp_stats": vs_cpp,
        })
        print(
            f"[test] {stem}: BR={br_sum['geomean_ms']:.2f}ms SSCC={ss_sum['geomean_ms']:.2f}ms "
            f"ratio={vs_br['ratio_geomean']:.3f}x [{vs_br['boot_ci95_low']:.3f}, {vs_br['boot_ci95_high']:.3f}]",
            flush=True,
        )

        # Optional Unified Fixed Budget paired check derived from profile_args footprint.
        if args.include_unified_budget:
            budget_bytes = max(65536, int(pd["profile_alloc_bytes"] // 4))
            u_env = dict(base_env)
            u_env["TALQOR_GC_BUDGET_BYTES"] = str(budget_bytes)
            u_env["TALQOR_GC_BUDGET_OBJECTS"] = "0"
            u_sched = build_counterbalanced_schedule(("br_adaptive", "sscc"), args.repeats)
            u_ms: Dict[str, List[float]] = {"br_adaptive": [], "sscc": []}
            for r, _pos, ln in u_sched:
                cmd = [str(built_exes[(stem, ln)]), *str_args]
                assert_uninstrumented_cmd(cmd, label=f"unified:{stem}/{ln}")
                res = run_pinned_proc(
                    cmd, cwd=repo_root / DEFAULT_EXT_REL, env=u_env, plat=plat,
                    win_proc_mod=win_proc_mod, win_cpu_mask=win_cpu_mask,
                    win_measure_job_rss=args.measure_job_rss,
                    linux_cpu_id=linux_cpu_id, linux_rss_wrapper=linux_rss_wrapper,
                    timeout_sec=args.timeout, label=f"unified:{stem}[r={r},{ln}]",
                )
                parsed = parse_app_output(res["stdout"], expected_samples=1, label=f"unified:{stem}[r={r},{ln}]")
                if parsed["checksum"] != ref_chk or parsed["stats"] != ref_stats:
                    gate_errors.append(f"unified parity mismatch {stem}[r={r},{ln}]")
                u_ms[ln].append(float(parsed["total_ms"]))
            unified_results[stem] = {
                "budget_bytes": budget_bytes,
                "br_adaptive": summarize_ms(u_ms["br_adaptive"]),
                "sscc": summarize_ms(u_ms["sscc"]),
                "sscc_over_br_adaptive": paired_log_stats(u_ms["sscc"], u_ms["br_adaptive"]),
            }

        # Optional post-timing diagnostic test_args counters (strictly segregated from selection!).
        if args.with_test_counters:
            t_ctrs: Dict[str, Dict[str, Any]] = {}
            tc_args = [str(x) for x in [1, 0, *[int(v) for v in entry["test_args"][2:]]]]
            for ln in ("br_adaptive_counters", "sscc_counters", "sscc_no_elision_counters"):
                res = run_pinned_proc(
                    [str(built_exes[(stem, ln)]), *tc_args],
                    cwd=repo_root / DEFAULT_EXT_REL, env=base_env, plat=plat,
                    win_proc_mod=win_proc_mod, win_cpu_mask=win_cpu_mask,
                    win_measure_job_rss=False,
                    linux_cpu_id=linux_cpu_id, linux_rss_wrapper=linux_rss_wrapper,
                    timeout_sec=args.timeout, label=f"test_counters:{stem}/{ln}",
                )
                parsed = parse_app_output(res["stdout"], expected_samples=1, label=f"test_counters:{stem}/{ln}")
                if parsed["checksum"] != ref_chk or parsed["stats"] != ref_stats:
                    gate_errors.append(f"test_counters parity mismatch {stem}/{ln}")
                cobj = parse_last_json_object(res["stderr"])
                if not isinstance(cobj, dict):
                    raise RuntimeError(f"test_counters:{stem}/{ln}: missing RUNTIME_COUNTERS_JSON")
                t_ctrs[ln] = cobj
            gate_errors.extend(
                validate_counter_gates(
                    f"test_counters:{stem}",
                    t_ctrs["br_adaptive_counters"],
                    t_ctrs["sscc_counters"],
                    t_ctrs["sscc_no_elision_counters"],
                )
            )
            tf, tm = extract_features_from_counters(
                t_ctrs["br_adaptive_counters"],
                t_ctrs["sscc_counters"],
                t_ctrs["sscc_no_elision_counters"],
                context=f"test_counters:{stem}",
            )
            test_diag_records.append({
                "id": stem,
                "app_stem": stem,
                "tier": "HELD_OUT_BLIND",
                "obs_T_BR_ns": float(br_sum["geomean_ms"]) * 1e6,
                "obs_T_SSCC_ns": float(ss_sum["geomean_ms"]) * 1e6,
                "obs_ratio_ci95": [float(vs_br["boot_ci95_low"]), float(vs_br["boot_ci95_high"])],
                "obs_ratio_ci_spans_1": bool(vs_br["ci_spans_1"]),
                "e_source": tm["e_source"],
                "inline_fastpaths_exact": tm["inline_fastpaths_exact"],
                "features": tf,
            })

    # 6. Run evaluate_cost_model_v7d.py on zero-leakage profile_args observations.
    write_json_lf(obs_json, {"records": obs_records})
    v7d_payload = invoke_cost_model_v7d(
        evaluator_script=evaluator_script,
        manifest_path=manifest_path,
        calibrated_path=calibrated_path,
        observations_path=obs_json,
        output_path=v7d_json,
        delta=args.delta,
        x_threshold=DEFAULT_FROZEN_X_THRESHOLD,
        xy_rule_json=Path(args.xy_rule_json).resolve() if args.xy_rule_json else None,
        cal_raw_json=Path(args.cal_raw).resolve() if args.cal_raw else None,
    )

    test_diag_v7d: Optional[Dict[str, Any]] = None
    if test_diag_records:
        td_obs = out_json.parent / f"observations_test_diag_phase7d_{platform_tag}.json"
        td_out = out_json.parent / f"cost_model_v7d_test_diag_phase7d_{platform_tag}.json"
        write_json_lf(td_obs, {"records": test_diag_records})
        test_diag_v7d = invoke_cost_model_v7d(
            evaluator_script=evaluator_script,
            manifest_path=manifest_path,
            calibrated_path=calibrated_path,
            observations_path=td_obs,
            output_path=td_out,
            delta=args.delta,
            x_threshold=DEFAULT_FROZEN_X_THRESHOLD,
            xy_rule_json=Path(args.xy_rule_json).resolve() if args.xy_rule_json else None,
            cal_raw_json=Path(args.cal_raw).resolve() if args.cal_raw else None,
        )

    rq7_nn_res: Optional[Dict[str, Any]] = None
    if args.rq7_grid_json:
        rq7_payload = json.loads(Path(args.rq7_grid_json).read_text(encoding="utf-8"))
        rq7_nn_res = evaluate_rq7_nearest_neighbor(rq7_payload, obs_records, pair_id=args.rq7_pair_id)

    report = assemble_final_report(
        platform_tag=platform_tag,
        prereg_commit=prereg_commit,
        manifest_sha=manifest_sha,
        manifest_path=manifest_path,
        calibrated_payload=calibrated_payload,
        calibrated_path=calibrated_path,
        hash_checks=hash_checks,
        profile_records=obs_records,
        v7d_payload=v7d_payload,
        rq7_nn_result=rq7_nn_res,
        test_diag_v7d=test_diag_v7d,
        compile_meta=compile_meta,
        host_meta=host_meta,
        timing_details={
            "repeats": args.repeats,
            "warmup": args.warmup,
            "schedule": "counterbalanced_rotated_reversing",
            "thinlto_used": use_thinlto,
            "cpp_use_lld": cpp_use_lld,
            "include_unified_budget": bool(args.include_unified_budget),
        },
        unified_budget_results=unified_results if args.include_unified_budget else None,
        gate_errors=gate_errors,
    )
    write_json_lf(out_json, report)
    write_text_lf(out_md, render_markdown_report(report))
    print(
        f"[run-eval DONE] all_gates_ok={report['all_gates_ok']} "
        f"bidirectional={report['bidirectional_coverage']} json={out_json} md={out_md}",
        flush=True,
    )
    return 0 if report["all_gates_ok"] else 1


# ---------------------------------------------------------------------------
# Pure-Python synthetic mock self-test (zero talqor/cargo/clang++ calls!)
# ---------------------------------------------------------------------------

def _mk_mock_rq7_grid() -> Dict[str, Any]:
    """Synthetic 49-cell grid matching both `analyze_rq7.py` and `check_c21_*` schemas."""
    cells_list: List[Dict[str, Any]] = []
    cells_map: Dict[str, Dict[str, Any]] = {}
    for x in RQ7_X_AXIS:
        for y in RQ7_Y_AXIS:
            r = 0.82 if (x >= 16 and y <= 50) else (1.18 if (x <= 8 and y >= 75) else 0.98)
            cid = f"X{x:03d}Y{y:03d}"
            cells_list.append({
                "x_target": x, "y_target_pct": y, "status": "ok",
                "mean_log2_r": math.log2(r),
                "ci95_ratio_lo": r * 0.98, "ci95_ratio_hi": r * 1.02,
            })
            cells_map[cid] = {"L_mean": math.log2(r), "R_gm": r}
    return {
        "schema_version": "rq7-grid-v1",
        "schedules": {
            "common_per_epoch": {"cells": cells_list},
            "adaptive": {"cells": cells_list},
        },
        "comparisons": {
            "AC_vs_AB": {"cells": cells_map},
            "UC_vs_UB": {"cells": cells_map},
        },
    }


def _load_c21_checker() -> Callable[..., Dict[str, Any]]:
    here = Path(__file__).resolve().parent
    c21_path = here.parent / "phase7e_stage" / "verify_claims_phase7_ext.py"
    if not c21_path.is_file():
        raise FileNotFoundError(f"Missing verify_claims_phase7_ext.py: {c21_path}")
    spec = importlib.util.spec_from_file_location("verify_claims_phase7_ext", str(c21_path))
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.check_c21_rq7_2d_grid_and_bidirectional_blind_test


def run_self_test() -> int:
    source_dir = Path(__file__).resolve().parent
    evaluator_script = default_evaluator_script()
    assert evaluator_script.is_file(), f"Missing {evaluator_script}"

    # 1. Verify all 12 source files + PREREGISTRATION_DESIGN.md in scratch.
    manifest_chk, copy_plan = build_manifest_payload(
        source_dir=source_dir, repo_root=Path("."),
    )
    assert manifest_chk["locked_file_count"] == 13
    assert len(copy_plan) == 13
    assert len(manifest_chk["locked_selectors"]) == 5

    # 2. Verify counterbalanced schedule symmetry.
    sched = build_counterbalanced_schedule(("cpp_clang_o2_lto", "br_adaptive", "sscc"), 30)
    assert len(sched) == 90
    for ln in ("cpp_clang_o2_lto", "br_adaptive", "sscc"):
        positions = [pos for (_r, pos, lane) in sched if lane == ln]
        assert len(positions) == 30 and abs((sum(positions) / 30.0) - 1.0) < 1e-9, (ln, positions)

    # 3. Verify assert_uninstrumented_cmd rejects counter flags.
    try:
        assert_uninstrumented_cmd(["app", "--runtime-counters-json"], label="selftest")
        raise AssertionError("Expected ValueError for instrumented flag")
    except ValueError:
        pass

    # 4. Verify counter & purple_enqueued negative gates.
    bad_br = {"purple_enqueued": 5, "allocation_count": 100, "arc_deallocations": 100}
    bad_ss = {"purple_enqueued": 1, "allocation_count": 100, "arc_deallocations": 99}
    errs = validate_counter_gates("neg", bad_br, bad_ss)
    assert any("purple_enqueued=1" in e for e in errs), errs
    assert any("alloc/dealloc mismatch" in e for e in errs), errs

    # 5. Test freeze-manifest + git commit lock + negative uncommitted refusal inside temp dir.
    with tempfile.TemporaryDirectory(prefix="talqor_7d_selftest_") as td:
        root = Path(td)
        subprocess.run(["git", "-C", str(root), "init", "-q"], check=True)
        subprocess.run(["git", "-C", str(root), "config", "user.email", "test@example.invalid"], check=True)
        subprocess.run(["git", "-C", str(root), "config", "user.name", "SelfTest"], check=True)

        rc_freeze = cmd_freeze_manifest(argparse.Namespace(
            source_dir=str(source_dir),
            repo_root=str(root),
            manifest_out=None,
            design_dest_name=DEFAULT_DESIGN_FILENAME,
            dry_run=False,
        ))
        assert rc_freeze == 0
        manifest_path = root / DEFAULT_MANIFEST_REL
        assert manifest_path.is_file()

        # Negative test: uncommitted manifest & files MUST be refused!
        try:
            verify_manifest_and_git_freeze(manifest_path, root)
            raise AssertionError("Expected RuntimeError for uncommitted manifest")
        except RuntimeError:
            pass

        subprocess.run(["git", "-C", str(root), "add", "."], check=True)
        subprocess.run(["git", "-C", str(root), "commit", "-q", "-m", "Phase 7D.0 freeze"], check=True)
        manifest, hash_checks, prereg_commit, manifest_sha = verify_manifest_and_git_freeze(manifest_path, root)
        assert len(hash_checks) == 13 and all(h["ok"] for h in hash_checks)
        assert len(prereg_commit) == 40

        # Negative test: modifying a locked source file MUST fail SHA-256 verification!
        tampered = root / DEFAULT_EXT_REL / "avl_parent_index.tq"
        orig_bytes = tampered.read_bytes()
        tampered.write_bytes(orig_bytes + b"\n// tamper\n")
        try:
            verify_manifest_and_git_freeze(manifest_path, root)
            raise AssertionError("Expected ValueError on tampered source SHA-256")
        except ValueError:
            pass
        tampered.write_bytes(orig_bytes)

        # 6. Synthetic mock bidirectional observations (3 SSCC-faster + 3 BR-faster!).
        cal_payload = {
            "schema_version": "phase6d_calibrated_constants_v1",
            "platform": "win_raptorlake",
            "cpu_model": "SyntheticMock",
            "calibration_input_file": "cal_mock.json",
            "calibration_input_sha256": "b" * 64,
            "zero_data_leakage_verified": True,
            "core_7_constants_ns": {
                "c_d_chk": 0.52, "c_d_buf": 105.0, "c_s_chk": 0.35,
                "c_s_ins": 92.6, "c_scan_BR": 83.5, "c_scan_SSCC": 80.3, "c_maint": 132.1,
            },
        }
        cal_path = root / "calibrated_mock.json"
        write_json_lf(cal_path, cal_payload)

        mock_specs = [
            # (stem, obs_br_ms, obs_ss_ms, D_nz, P_enq, S, e, I_W, M_W, W_br, W_sscc, stats_11)
            ("avl_parent_index", 100.0, 92.0, 1_500_000, 100_000, 80_000, 0.90, 5_000, 1_000, 50_000, 30_000, [4096, 14, 12000, 500, 8000, 3000, 3000, 8000, 3000, 1500, 42]),
            ("rope_cursor_editor", 120.0, 88.0, 3_000_000, 250_000, 90_000, 0.85, 4_000, 800, 80_000, 40_000, [8000, 12, 300, 600, 600, 200, 12000, 40000, 15000, 9000, 5000]),
            ("dynamic_scc_backbone", 140.0, 182.0, 400_000, 10_000, 200_000, 0.10, 80_000, 20_000, 300_000, 800_000, [512, 2048, 435, 640, 128, 3000, 768, 32, 8, 64, 128]),
            ("label_prop_mesh", 150.0, 198.0, 350_000, 8_000, 220_000, 0.12, 90_000, 25_000, 320_000, 900_000, [576, 3456, 490, 832, 256, 5000, 512, 128, 900, 400, 32]),
            ("egraph_congruence", 160.0, 124.0, 4_000_000, 300_000, 110_000, 0.45, 20_000, 6_000, 400_000, 200_000, [200, 450, 1800, 1350, 120, 12, 600, 6000, 3000, 99, 6]),
            ("halfedge_poly_clip", 130.0, 98.0, 3_600_000, 280_000, 100_000, 0.40, 18_000, 5_000, 350_000, 180_000, [180, 720, 540, 192, 192, 8000, 32000, 4000, 77, 1234, 8]),
        ]
        obs_recs: List[Dict[str, Any]] = []
        for stem, br_ms, ss_ms, d_nz, p_enq, s_tot, e_val, i_w, m_w, w_br, w_ss, sts in mock_specs:
            sp = UNSEEN_BY_STEM[stem]
            y_val, y_src, ret = compute_logical_y_from_stats(sp, sts)
            ratio = ss_ms / br_ms
            obs_recs.append({
                "id": stem,
                "app_stem": stem,
                "tier": "HELD_OUT_BLIND",
                "stratum_id": sp.stratum_id,
                "stratum_code": sp.stratum_code,
                "obs_T_BR_ns": br_ms * 1e6,
                "obs_T_SSCC_ns": ss_ms * 1e6,
                "obs_ratio_ci95": [ratio * 0.96, ratio * 1.04],
                "obs_ratio_ci_spans_1": False,
                "y_survival_logical": y_val,
                "y_source": y_src,
                "stats_entity_retention": ret,
                "e_source": "dynamic_elision_ablation",
                "inline_fastpaths_exact": False,
                "features": {
                    "D_nz": d_nz, "P_enq": p_enq, "S": s_tot, "e": e_val,
                    "I_W": i_w, "M_W": m_w, "W_scan_BR": w_br, "W_scan_SSCC": w_ss,
                    "F_BR": 4, "F_minor": 3, "F_major": 1,
                },
                "obs_profile_1d_ns": br_ms * 0.35 * 1e6,
                "obs_profile_2d_ns": br_ms * 0.35 * 1e6,
                "obs_profile_7param_ns": br_ms * 0.55 * 1e6,
                "profile_cost_breakdown": {
                    "br_counters_wall_ns": int(br_ms * 0.2 * 1e6),
                    "sscc_counters_wall_ns": int(br_ms * 0.2 * 1e6),
                    "sscc_no_elision_counters_wall_ns": int(br_ms * 0.15 * 1e6),
                    "y_probe_wall_ns": 0,
                },
                "rss_median_mb_by_lane": {"cpp_clang_o2_lto": 12.1, "br_adaptive": 15.4, "sscc": 16.0},
                "checksum": sp.smoke_checksum,
                "stats": sts,
            })

        obs_path = root / "obs_mock.json"
        v7d_out = root / "v7d_mock.json"
        xy_rule_path = root / "xy_rule_mock.json"
        rq7_path = root / "rq7_mock.json"
        write_json_lf(obs_path, {"records": obs_recs})
        write_json_lf(xy_rule_path, {"type": "box", "x_min": 16.0, "y_max": 0.5})
        rq7_mock = _mk_mock_rq7_grid()
        write_json_lf(rq7_path, rq7_mock)

        # Case A: with frozen --xy-rule-json (all 5 selectors present in selector_comparison!)
        v7d_a = invoke_cost_model_v7d(
            evaluator_script=evaluator_script,
            manifest_path=manifest_path,
            calibrated_path=cal_path,
            observations_path=obs_path,
            output_path=v7d_out,
            xy_rule_json=xy_rule_path,
        )
        rq7_nn = evaluate_rq7_nearest_neighbor(rq7_mock, obs_recs, pair_id="AC_vs_AB")
        rep_a = assemble_final_report(
            platform_tag="windows", prereg_commit=prereg_commit, manifest_sha=manifest_sha,
            manifest_path=manifest_path, calibrated_payload=cal_payload, calibrated_path=cal_path,
            hash_checks=hash_checks, profile_records=obs_recs, v7d_payload=v7d_a,
            rq7_nn_result=rq7_nn, test_diag_v7d=None,
            compile_meta={}, host_meta={"platform_mode": "selftest"},
            timing_details={"repeats": 30, "warmup": 1}, unified_budget_results=None,
            gate_errors=[],
        )
        assert set(rep_a["selector_comparison"].keys()) == {"Always-SSCC", "Always-BR", "1D_x_only", "2D_xy", "7_param_profile"}
        assert rep_a["bidirectional_coverage"]["bidirectional_ok"] is True
        assert rep_a["all_gates_ok"] is True
        rep_path = root / "phase7d_unseen_blind_windows.json"
        write_json_lf(rep_path, rep_a)
        md_txt = render_markdown_report(rep_a)
        assert "avl_parent_index" in md_txt and "halfedge_poly_clip" in md_txt and "7_param_profile" in md_txt

        # Verify directly against verify_claims_phase7_ext.py:check_c21_*!
        check_c21 = _load_c21_checker()
        c21_srcs = {
            "rq7_windows": "rq7_mock.json",
            "rq7_linux": "rq7_mock.json",
            "bidirectional_blind": "phase7d_unseen_blind_windows.json",
            "paper_pdf": "paper/main.pdf",
        }
        clean_pdf = "Anonymous Submission 2026. Formal model matches SPEC.md v1.4."
        c21_ok = check_c21(c21_srcs, repo_root=root, pdf_text_override=clean_pdf)
        assert c21_ok["status"] == "PASS", f"check_c21 failed on Case A: {c21_ok}"

        # Case B: without --xy-rule-json, using RQ7 nearest-neighbor fallback for 2D_xy!
        v7d_b = invoke_cost_model_v7d(
            evaluator_script=evaluator_script,
            manifest_path=manifest_path,
            calibrated_path=cal_path,
            observations_path=obs_path,
            output_path=root / "v7d_b.json",
            xy_rule_json=None,
        )
        rep_b = assemble_final_report(
            platform_tag="windows", prereg_commit=prereg_commit, manifest_sha=manifest_sha,
            manifest_path=manifest_path, calibrated_payload=cal_payload, calibrated_path=cal_path,
            hash_checks=hash_checks, profile_records=obs_recs, v7d_payload=v7d_b,
            rq7_nn_result=rq7_nn, test_diag_v7d=None,
            compile_meta={}, host_meta={"platform_mode": "selftest"},
            timing_details={"repeats": 30, "warmup": 1}, unified_budget_results=None,
            gate_errors=[],
        )
        assert rep_b["selector_comparison"]["2D_xy"]["source"] == "rq7_nearest_neighbor_audit_item4"
        write_json_lf(root / "blind_b.json", rep_b)
        assert check_c21({**c21_srcs, "bidirectional_blind": "blind_b.json"}, repo_root=root, pdf_text_override=clean_pdf)["status"] == "PASS"

        # Case C: without --xy-rule-json AND without --rq7-grid-json -> 2D_xy parked in unavailable, still PASS C21.
        rep_c = assemble_final_report(
            platform_tag="windows", prereg_commit=prereg_commit, manifest_sha=manifest_sha,
            manifest_path=manifest_path, calibrated_payload=cal_payload, calibrated_path=cal_path,
            hash_checks=hash_checks, profile_records=obs_recs, v7d_payload=v7d_b,
            rq7_nn_result=None, test_diag_v7d=None,
            compile_meta={}, host_meta={"platform_mode": "selftest"},
            timing_details={"repeats": 30, "warmup": 1}, unified_budget_results=None,
            gate_errors=[],
        )
        assert "2D_xy" in rep_c["selector_comparison_unavailable"]
        assert "2D_xy" not in rep_c["selector_comparison"]
        write_json_lf(root / "blind_c.json", rep_c)
        assert check_c21({**c21_srcs, "bidirectional_blind": "blind_c.json"}, repo_root=root, pdf_text_override=clean_pdf)["status"] == "PASS"

        # Negative test: single-direction blind set (all SSCC faster) MUST fail C21!
        rep_neg = json.loads(json.dumps(rep_a))
        for rec in rep_neg["unseen_records"]:
            rec["obs_ratio"] = 0.80
            rec["obs_ratio_ci95"] = [0.76, 0.84]
        write_json_lf(root / "blind_neg.json", rep_neg)
        c21_neg = check_c21({**c21_srcs, "bidirectional_blind": "blind_neg.json"}, repo_root=root, pdf_text_override=clean_pdf)
        assert c21_neg["status"] == "FAIL", f"Expected FAIL on single-direction blind set, got {c21_neg}"

    print(
        "[self-test] run_phase7d_unseen_blind: PASS "
        "(12/12 hashes verified, freeze-manifest+git-commit lock OK, "
        "uncommitted/tamper/purple/parity/single-dir negative checks FAIL as expected, "
        "evaluate_cost_model_v7d + check_c21 PASS for Cases A/B/C)"
    )
    return 0


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--self-test", action="store_true", help="Run pure-Python synthetic mock end-to-end self-test.")
    sub = p.add_subparsers(dest="command")

    p_fr = sub.add_parser("freeze-manifest", help="Copy 6 .tq + 6 .cpp + design doc and emit SHA-256 locked manifest.")
    p_fr.add_argument("--source-dir", default=str(Path(__file__).resolve().parent))
    p_fr.add_argument("--repo-root", required=True)
    p_fr.add_argument("--manifest-out", default=None)
    p_fr.add_argument("--design-dest-name", default=DEFAULT_DESIGN_FILENAME)
    p_fr.add_argument("--dry-run", action="store_true")

    p_ev = sub.add_parser("run-eval", help="Verify git freeze lock, build/profile/time 6 unseen apps, run cost-model v7d.")
    p_ev.add_argument("--repo-root", required=True)
    p_ev.add_argument("--manifest", default=None)
    p_ev.add_argument("--calibrated", required=True, help="Zero-leakage calibrated_constants_*.json")
    p_ev.add_argument("--cal-raw", default=None, help="Optional raw calibration sweep JSON for scan CIs")
    p_ev.add_argument("--expected-commit", default=None, help="Optional pre-registration git commit to assert")
    p_ev.add_argument("--platform", choices=("auto", "windows", "linux"), default="auto")
    p_ev.add_argument("--repeats", type=int, default=DEFAULT_REPEATS)
    p_ev.add_argument("--warmup", type=int, default=DEFAULT_WARMUP)
    p_ev.add_argument("--build-jobs", type=int, default=4)
    p_ev.add_argument("--timeout", type=float, default=300.0)
    p_ev.add_argument("--talqor-bin", default=None)
    p_ev.add_argument("--clang-bin", default=None)
    p_ev.add_argument("--vcvars", default=None)
    p_ev.add_argument("--llvm-bin", default=None)
    p_ev.add_argument("--thinlto-mode", choices=("auto", "required", "off"), default="auto")
    p_ev.add_argument("--pin-core", choices=("none", "p_core", "e_core"), default="e_core")
    p_ev.add_argument("--cpu-id", type=int, default=None)
    p_ev.add_argument("--measure-job-rss", action="store_true", help="Use Windows Job Object peak memory on Windows")
    p_ev.add_argument("--rss-wrapper-bin", default=None, help="Optional prebuilt Linux measure_rss_exec binary")
    p_ev.add_argument("--no-rss-wrapper", action="store_true")
    p_ev.add_argument("--include-unified-budget", action="store_true", help="Also run unified fixed-budget paired timing")
    p_ev.add_argument("--with-test-counters", action="store_true", help="Run segregated post-timing test_args counter diagnostic")
    p_ev.add_argument("--y-profiles-json", default=None, help="Optional external logical-ID survival probes JSON")
    p_ev.add_argument("--xy-rule-json", default=None, help="Optional frozen 2D (x,y) linear/box rule JSON for evaluate_cost_model_v7d.py")
    p_ev.add_argument("--rq7-grid-json", default=None, help="Optional analyze_rq7.py JSON for Audit README item 4 nearest-neighbor rule")
    p_ev.add_argument("--rq7-pair-id", default="AC_vs_AB")
    p_ev.add_argument("--delta", type=float, default=DEFAULT_DELTA)
    p_ev.add_argument("--evaluator-script", default=None)
    p_ev.add_argument("--build-dir", default=None)
    p_ev.add_argument("--out-json", default=None)
    p_ev.add_argument("--out-md", default=None)
    return p


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.self_test:
        return run_self_test()
    if args.command == "freeze-manifest":
        return cmd_freeze_manifest(args)
    if args.command == "run-eval":
        return cmd_run_eval(args)
    parser.error("Specify --self-test, 'freeze-manifest', or 'run-eval'")
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
