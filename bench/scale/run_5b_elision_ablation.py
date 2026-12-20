#!/usr/bin/env python3
"""Phase 5B Deliverable 1 — 5-Tier `--sscc-elision` Static & Dynamic Ablation Runner.

Evaluates all 5 compile-time SSCC write-barrier elision tiers (R2):
  1. `none`                 : 0 rules (all strong mutable store barriers emitted)
  2. `type-scc`             : `DiffScc` only
  3. `type-scc-leaf`        : `DiffScc + LeafVal` (pure type layer)
  4. `type-scc-leaf-fresh`  : `DiffScc + LeafVal + FreshDisjoint`
  5. `full`                 : `DiffScc + LeafVal + FreshDisjoint + UniqueOwnedDisjoint`

Across 4 workload families:
  - `awfy`              : AWFY macro (5) & pointer/cyclic micro benchmarks (default 10; `--awfy-all` for 14)
  - `scale`             : All 6 `bench/scale/` synthetic/adversarial workloads
  - `real_app`          : `bench/real_app/ir_opt_engine.tq` (explicitly labeled *in-house application-scale benchmark*)
  - `real_app_external` : Auto-discovered external fixed-input workloads under `bench/real_app_external/` (once present)

Strictly separates measurement classes (R10, R11):
  1. Compile-time static store-site counts & shares (`sscc_barriers_emitted`,
     `sscc_barriers_eliminated_{diffscc,leaf,fresh,unique}` — both marginal tier-by-tier
     deltas and `full`-tier priority-order attribution `LeafVal > DiffScc > FreshDisjoint > UniqueOwnedDisjoint`).
  2. Dynamic execution-weighted barrier elimination rates from SEPARATE
     `--runtime-counters-json` binaries/processes (`samples=1, warmup=0`), deriving:
       - `sscc_dyn_barriers_eliminated_diffscc` = `dyn(none) - dyn(type-scc)`
       - `sscc_dyn_barriers_eliminated_leaf`    = `dyn(type-scc) - dyn(type-scc-leaf)`
       - `sscc_dyn_barriers_eliminated_pure_type` = `dyn(none) - dyn(type-scc-leaf)`
       - `sscc_dyn_barriers_eliminated_fresh`   = `dyn(type-scc-leaf) - dyn(type-scc-leaf-fresh)`
       - `sscc_dyn_barriers_eliminated_unique`  = `dyn(type-scc-leaf-fresh) - dyn(full)`
       - `sscc_dyn_barriers_eliminated_ownership` = `dyn(type-scc-leaf) - dyn(full)`
     (Also ingests native `sscc_dyn_barriers_eliminated_*` fields if ever emitted directly by runtime.)
  3. Uninstrumented paired alternating timings (`n >= 10` independent OS processes per tier)
     on pinned P-core/E-core with HT sibling-idle verification via `bench/stats_paired_ci.py`
     and `bench/awfy/win_proc.py`, reporting geometric mean, median, paired speedup ratio,
     paired Student-t 95% CI on log-ratios, and 10,000-resample BCa + percentile bootstrap 95% CIs.
     Counter-process wall times are NEVER mixed with or used to split uninstrumented timings.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import importlib.util
import json
import platform
import re
import statistics
import sys
import types
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

SCALE_DIR = Path(__file__).resolve().parent
BENCH_DIR = SCALE_DIR.parent
REPO_ROOT = BENCH_DIR.parent
AWFY_DIR = BENCH_DIR / "awfy"
REAL_APP_DIR = BENCH_DIR / "real_app"
EXT_APP_DIR = BENCH_DIR / "real_app_external"
BUILD_DIR = SCALE_DIR / "build_5b_elision"
RESULTS_DIR = SCALE_DIR / "results"

for _p in (str(BENCH_DIR), str(SCALE_DIR), str(AWFY_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

if "tokens" not in sys.modules:
    try:
        import tiktoken  # noqa: F401
    except ModuleNotFoundError:
        _tok_stub = types.ModuleType("tokens")
        _tok_stub.compute_token_report = None  # type: ignore[attr-defined]
        _tok_stub.geomean = None  # type: ignore[attr-defined]
        _tok_stub.render_markdown_table = None  # type: ignore[attr-defined]
        sys.modules["tokens"] = _tok_stub

import stats_paired_ci as spci  # noqa: E402
import win_proc  # noqa: E402


def _load_module_from_path(mod_name: str, path: Path):
    spec = importlib.util.spec_from_file_location(mod_name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Unable to load module {mod_name} from {path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


_awfy_suite = _load_module_from_path("talqor_awfy_suite_5b", AWFY_DIR / "suite.py")
_scale_suite = _load_module_from_path("talqor_scale_suite_5b", SCALE_DIR / "suite.py")

DEFAULT_TALQOR_BIN = (
    REPO_ROOT
    / "target"
    / "release"
    / ("talqor.exe" if platform.system() == "Windows" else "talqor")
)
DEFAULT_VCVARS = Path(
    r"C:\Program Files\Microsoft Visual Studio\2022\Enterprise\VC\Auxiliary\Build\vcvars64.bat"
)
DEFAULT_LLVM_BIN_DIR = Path(r"G:\Programs\LLVM\bin")

# Ordered from least elision (baseline) to full elision.
ELISION_TIERS: Tuple[Tuple[str, str, Tuple[str, ...]], ...] = (
    ("none", "0 rules (all barriers emitted)", ("--cycle-collector=sscc", "--sscc-adj=csr", "--sscc-elision=none")),
    ("type-scc", "DiffScc only", ("--cycle-collector=sscc", "--sscc-adj=csr", "--sscc-elision=type-scc")),
    ("type-scc-leaf", "DiffScc + LeafVal (pure type layer)", ("--cycle-collector=sscc", "--sscc-adj=csr", "--sscc-elision=type-scc-leaf")),
    ("type-scc-leaf-fresh", "DiffScc + LeafVal + FreshDisjoint", ("--cycle-collector=sscc", "--sscc-adj=csr", "--sscc-elision=type-scc-leaf-fresh")),
    ("full", "DiffScc + LeafVal + FreshDisjoint + UniqueOwnedDisjoint", ("--cycle-collector=sscc", "--sscc-adj=csr", "--sscc-elision=full")),
)
TIER_NAMES: Tuple[str, ...] = tuple(t[0] for t in ELISION_TIERS)
TIER_META: Dict[str, Tuple[str, Tuple[str, ...]]] = {n: (d, f) for n, d, f in ELISION_TIERS}

# Key paired contrasts reported for timed workloads.
KEY_CONTRASTS: Tuple[Tuple[str, str, str], ...] = (
    ("none", "type-scc", "DiffScc vs none"),
    ("none", "type-scc-leaf", "Pure type (DiffScc+LeafVal) vs none"),
    ("type-scc", "type-scc-leaf", "LeafVal marginal over DiffScc"),
    ("type-scc-leaf", "type-scc-leaf-fresh", "FreshDisjoint marginal over pure type"),
    ("type-scc-leaf-fresh", "full", "UniqueOwnedDisjoint marginal over Fresh"),
    ("type-scc-leaf", "full", "Ownership (Fresh+Unique) over pure type"),
    ("none", "full", "Full elision vs none"),
)

DEFAULT_AWFY_SUBSET: Tuple[str, ...] = (
    "json",
    "havlak",
    "cd",
    "richards",
    "deltablue",
    "towers",
    "list",
    "storage",
    "bounce",
    "nbody",
)

DEFAULT_TIMING_WORKLOADS: Tuple[str, ...] = (
    "awfy:havlak",
    "awfy:deltablue",
    "awfy:richards",
    "awfy:cd",
    "awfy:towers",
    "awfy:storage",
    "scale:acyclic_btree",
    "scale:acyclic_llist",
    "scale:acyclic_rbtree",
    "scale:cyclic_mixed_graph",
    "scale:cyclic_figure8_split",
    "scale:adversarial_store_heavy",
    "real_app:ir_opt_engine_10k",
)

SAMPLE_US_RE = re.compile(r"^SAMPLE_US=\s*([0-9eE+\-.]+)\s*$")
PHASE_US_RE = re.compile(
    r"^PHASE_US\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s*$"
)
RESULT_VERIFIED_RE = re.compile(r"^RESULT\b.*\bverified=true\b")
COUNTERS_PREFIX = "RUNTIME_COUNTERS_JSON "
MIR_STATS_PREFIX = "MIR_STATS_JSON "

NATIVE_DYN_ELIM_KEYS: Tuple[str, ...] = (
    "sscc_dyn_barriers_eliminated_diffscc",
    "sscc_dyn_barriers_eliminated_leaf",
    "sscc_dyn_barriers_eliminated_fresh",
    "sscc_dyn_barriers_eliminated_unique",
)


@dataclass(frozen=True)
class WorkloadSpec:
    workload_id: str  # e.g. "awfy:havlak", "scale:acyclic_btree", "real_app:ir_opt_engine_10k"
    suite: str        # "awfy" | "scale" | "real_app" | "real_app_external"
    name: str
    slug: str
    provenance: str
    source_path: Path
    cwd: Path
    output_kind: str  # "sample_us" | "phase_us"
    timed_args: Tuple[str, ...]   # Passed for uninstrumented timed process (1 measured sample)
    counter_args: Tuple[str, ...] # Passed for `--runtime-counters-json` process (samples=1, warmup=0)
    expected_timed_samples: int = 1


def _load_env_if_available(vcvars_path: Path) -> Dict[str, str]:
    if sys.platform != "win32":
        return {}
    try:
        from run_awfy import load_msvc_llvm_env  # type: ignore[import-not-found]
        return dict(load_msvc_llvm_env(vcvars_path=vcvars_path, llvm_bin_dir=DEFAULT_LLVM_BIN_DIR))
    except Exception:
        return {}


def _has_thinlto(talqor_bin: Path) -> bool:
    try:
        from run_awfy import has_thinlto_runtime  # type: ignore[import-not-found]
        return bool(has_thinlto_runtime(talqor_bin)[0])
    except Exception:
        return False


def _query_version(talqor_bin: Path) -> str:
    try:
        from run_awfy import query_version  # type: ignore[import-not-found]
        return str(query_version([str(talqor_bin), "--version"]))
    except Exception:
        return "unknown"


def _parse_real_app_points(raw: str) -> List[Tuple[int, int, int, int]]:
    pts: List[Tuple[int, int, int, int]] = []
    for item in raw.split(","):
        s = item.strip()
        if not s:
            continue
        parts = s.split(":")
        if len(parts) != 4:
            raise ValueError(
                f"Invalid --real-app-points entry {s!r} (expected N:rho:survival:epochs)"
            )
        pts.append((int(parts[0]), int(parts[1]), int(parts[2]), int(parts[3])))
    return pts


def _discover_external_workloads(ext_args_override: str) -> Tuple[List[WorkloadSpec], str]:
    """Discover external fixed-input workloads under `bench/real_app_external/`."""
    if not EXT_APP_DIR.is_dir():
        return [], "not_available_yet (bench/real_app_external/ does not exist)"
    manifest_path = EXT_APP_DIR / "elision_manifest.json"
    specs: List[WorkloadSpec] = []
    if manifest_path.is_file():
        data = json.loads(manifest_path.read_text(encoding="utf-8"))
        for item in data.get("workloads", []):
            src = EXT_APP_DIR / item["source"]
            if not src.is_file():
                continue
            slug = str(item.get("slug", src.stem))
            specs.append(
                WorkloadSpec(
                    workload_id=f"real_app_external:{slug}",
                    suite="real_app_external",
                    name=str(item.get("name", src.stem)),
                    slug=slug,
                    provenance=str(item.get("provenance", "external independent-source benchmark")),
                    source_path=src,
                    cwd=src.parent,
                    output_kind=str(item.get("output_kind", "phase_us")),
                    timed_args=tuple(str(x) for x in item.get("timed_args", ["1", "1"])),
                    counter_args=tuple(str(x) for x in item.get("counter_args", ["1", "0"])),
                    expected_timed_samples=int(item.get("expected_timed_samples", 1)),
                )
            )
        if specs:
            return specs, "manifest"

    # Fallback auto-discovery of runnable top-level *.tq files in bench/real_app_external/.
    tq_files = sorted(
        p for p in EXT_APP_DIR.glob("*.tq")
        if p.stem.lower() not in ("harness", "common", "util", "utils")
    )
    if not tq_files:
        return [], "not_available_yet (no .tq files in bench/real_app_external/)"

    extra_args = tuple(ext_args_override.split()) if ext_args_override.strip() else ()
    for src in tq_files:
        slug = src.stem
        text = src.read_text(encoding="utf-8", errors="replace")
        out_kind = "phase_us" if "PHASE_US" in text or "report_phase_sample" in text else "sample_us"
        t_args = ("1", "1") + extra_args
        c_args = ("1", "0") + extra_args
        specs.append(
            WorkloadSpec(
                workload_id=f"real_app_external:{slug}",
                suite="real_app_external",
                name=slug,
                slug=slug,
                provenance="external independent-source benchmark (auto-discovered)",
                source_path=src,
                cwd=src.parent,
                output_kind=out_kind,
                timed_args=t_args,
                counter_args=c_args,
                expected_timed_samples=1,
            )
        )
    return specs, "auto_discovered"


def build_workload_list(args: argparse.Namespace) -> Tuple[List[WorkloadSpec], str]:
    suites = {s.strip().lower() for s in args.suites.split(",") if s.strip()}
    known_suites = {"awfy", "scale", "real_app", "real_app_external"}
    unknown = sorted(suites - known_suites)
    if unknown:
        raise ValueError(f"Unknown --suites value(s): {', '.join(unknown)}")

    workloads: List[WorkloadSpec] = []
    ext_status = "skipped"

    if "awfy" in suites:
        if args.awfy_all:
            awfy_specs = _awfy_suite.select_suite("all14", "")
        else:
            only = args.awfy_benchmarks.strip() or ",".join(DEFAULT_AWFY_SUBSET)
            awfy_specs = _awfy_suite.select_suite("all14", only)
        tq_dir = AWFY_DIR / "talqor"
        for spec in awfy_specs:
            src = _awfy_suite.source_path("talqor", spec.slug)
            if not src.is_file():
                continue
            workloads.append(
                WorkloadSpec(
                    workload_id=f"awfy:{spec.slug}",
                    suite="awfy",
                    name=f"AWFY/{spec.name}",
                    slug=spec.slug,
                    provenance=f"AWFY official {spec.tier} benchmark",
                    source_path=src,
                    cwd=tq_dir,
                    output_kind="sample_us",
                    timed_args=("1", "1", str(spec.default_batch), str(spec.inner_param)),
                    counter_args=("1", "0", str(spec.default_batch), str(spec.inner_param)),
                    expected_timed_samples=1,
                )
            )

    if "scale" in suites:
        scale_specs = _scale_suite.select_scale_suite(args.scale_benchmarks, implemented_only=True)
        tq_dir = SCALE_DIR / "talqor"
        for spec in scale_specs:
            src = _scale_suite.source_path("talqor", spec.slug)
            tiers: List[Tuple[str, int]] = []
            if args.scale_tier in ("quick", "both"):
                tiers.append(("quick", int(spec.quick_ns[-1])))
            if args.scale_tier in ("full", "both"):
                full_n = int(spec.default_ns[-1])
                if not tiers or full_n != tiers[0][1]:
                    tiers.append(("full", full_n))
            for t_label, n_val in tiers:
                wid = (
                    f"scale:{spec.slug}"
                    if len(tiers) == 1
                    else f"scale:{spec.slug}_{t_label}"
                )
                label_name = (
                    f"Scale/{spec.name}(N={n_val})"
                    if len(tiers) == 1
                    else f"Scale/{spec.name}[{t_label}](N={n_val})"
                )
                workloads.append(
                    WorkloadSpec(
                        workload_id=wid,
                        suite="scale",
                        name=label_name,
                        slug=f"{spec.slug}_{n_val}",
                        provenance=f"bench/scale/ {spec.category} workload",
                        source_path=src,
                        cwd=tq_dir,
                        output_kind="phase_us",
                        timed_args=("1", "1", str(n_val), str(spec.default_extra)),
                        counter_args=("1", "0", str(n_val), str(spec.default_extra)),
                        expected_timed_samples=1,
                    )
                )

    if "real_app" in suites:
        src = REAL_APP_DIR / "ir_opt_engine.tq"
        if src.is_file():
            for n_val, rho, surv, epochs in _parse_real_app_points(args.real_app_points):
                n_tag = f"{n_val // 1000}k" if n_val % 1000 == 0 else str(n_val)
                slug = f"ir_opt_engine_{n_tag}" if (rho, surv, epochs) == (50, 50, 3) else f"ir_opt_engine_{n_tag}_r{rho}_s{surv}_e{epochs}"
                workloads.append(
                    WorkloadSpec(
                        workload_id=f"real_app:{slug}",
                        suite="real_app",
                        name=f"InHouse/ir_opt_engine(N={n_val},r={rho},s={surv},e={epochs})",
                        slug=slug,
                        provenance="in-house application-scale benchmark (bench/real_app/ir_opt_engine.tq)",
                        source_path=src,
                        cwd=REAL_APP_DIR,
                        output_kind="phase_us",
                        timed_args=("1", "1", str(n_val), str(rho), str(surv), str(epochs)),
                        counter_args=("1", "0", str(n_val), str(rho), str(surv), str(epochs)),
                        expected_timed_samples=1,
                    )
                )

    if "real_app_external" in suites:
        ext_specs, ext_status = _discover_external_workloads(args.external_args)
        workloads.extend(ext_specs)

    return workloads, ext_status


def _parse_metric_us(stdout: str, stderr: str, label: str, output_kind: str, expected_samples: int) -> float:
    verified = False
    vals: List[float] = []
    for raw in stdout.splitlines():
        line = raw.strip()
        if not line:
            continue
        if output_kind == "sample_us":
            ms = SAMPLE_US_RE.match(line)
            if ms:
                vals.append(float(ms.group(1)))
                continue
        else:
            mp = PHASE_US_RE.match(line)
            if mp:
                vals.append(float(mp.group(4)))  # total_us
                continue
        if RESULT_VERIFIED_RE.match(line):
            verified = True
    if not verified:
        raise RuntimeError(f"{label} did not emit verified=true:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}")
    if len(vals) != expected_samples:
        raise RuntimeError(
            f"{label} emitted {len(vals)} timing rows, expected {expected_samples}:\nSTDOUT:\n{stdout}"
        )
    return float(statistics.median(vals))


def _parse_counters_json(stdout: str, stderr: str, label: str) -> Dict[str, int]:
    verified = False
    for raw in stdout.splitlines():
        if RESULT_VERIFIED_RE.match(raw.strip()):
            verified = True
            break
    if not verified:
        raise RuntimeError(f"{label} did not emit verified=true:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}")
    payload: Optional[Dict[str, object]] = None
    for stream in (stderr, stdout):
        for raw in stream.splitlines():
            line = raw.strip()
            if line.startswith(COUNTERS_PREFIX):
                payload = json.loads(line[len(COUNTERS_PREFIX):].strip())
                break
        if payload is not None:
            break
    if payload is None:
        raise RuntimeError(f"{label} missing `{COUNTERS_PREFIX}`:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}")
    return {k: int(v) for k, v in payload.items() if isinstance(v, (int, float)) and not isinstance(v, bool)}


def _parse_mir_stats_sscc(stderr: str) -> Optional[Dict[str, int]]:
    for raw in stderr.splitlines():
        line = raw.strip()
        if line.startswith(MIR_STATS_PREFIX):
            obj = json.loads(line[len(MIR_STATS_PREFIX):].strip())
            s = obj.get("sscc_compile_stats")
            if isinstance(s, dict):
                return {k: int(v) for k, v in s.items() if isinstance(v, (int, float))}
    return None


def _clean_stem(stem: Path) -> None:
    for ext in ("", ".exe", ".obj", ".o", ".pdb", ".ilk", ".lib", ".exp", ".bc", ".ll"):
        cand = Path(f"{stem}{ext}")
        if cand.is_file():
            try:
                cand.unlink()
            except OSError:
                pass


def build_tier_binary(
    *,
    talqor_bin: Path,
    wl: WorkloadSpec,
    tier: str,
    backend: str,
    thinlto: bool,
    with_counters: bool,
    cold_build: bool,
    env: Mapping[str, str],
) -> Tuple[Path, Dict[str, object]]:
    exe_suffix = ".exe" if platform.system() == "Windows" else ""
    kind = "counters" if with_counters else "timed"
    out_dir = BUILD_DIR / f"{backend}_{tier}_{kind}"
    out_dir.mkdir(parents=True, exist_ok=True)
    stem = out_dir / f"{wl.suite}_{wl.slug}_{tier}_{kind}"
    exe = Path(f"{stem}{exe_suffix}")
    if cold_build:
        _clean_stem(stem)

    _, tier_flags = TIER_META[tier]
    cmd = [str(talqor_bin), "build", str(wl.source_path), "-O2", f"--backend={backend}"]
    if backend == "llvm":
        cmd.append("--llvm-opt=O2")
        if thinlto:
            cmd.append("--thinlto")
    cmd.extend(tier_flags)
    if with_counters:
        cmd.append("--runtime-counters-json")
    cmd.extend(["-o", str(stem)])

    if not with_counters:
        spci.assert_uninstrumented_cmd(cmd, label=f"build timed {wl.workload_id}/{tier}")

    res = win_proc.run_process(
        cmd,
        cwd=wl.cwd,
        env=env or None,
        timeout_sec=240.0,
        label=f"Build {wl.workload_id} ({tier}/{kind})",
        measure_job_rss=True,
    )
    info = {
        "workload_id": wl.workload_id,
        "tier": tier,
        "artifact_kind": kind,
        "binary_path": str(exe),
        "binary_bytes": exe.stat().st_size,
        "cold_build_sec": round(res.elapsed_sec, 4),
        "build_peak_job_mem_bytes": res.peak_job_mem_bytes,
    }
    return exe, info


def _pct(num: Optional[int], den: Optional[int]) -> Optional[float]:
    if num is None or den is None or den <= 0:
        return None
    return round((100.0 * float(num)) / float(den), 4)


def compute_workload_breakdown(tier_counters: Mapping[str, Mapping[str, int]]) -> Dict[str, object]:
    """Compute both static compile-time and dynamic execution-weighted 5-tier breakdowns."""
    # Extract static & dynamic per tier.
    static_per_tier: Dict[str, Dict[str, object]] = {}
    dyn_per_tier: Dict[str, int] = {}
    for tier in TIER_NAMES:
        c = tier_counters[tier]
        emitted = int(c.get("sscc_barriers_emitted", 0))
        e_diff = int(c.get("sscc_barriers_eliminated_diffscc", 0))
        e_leaf = int(c.get("sscc_barriers_eliminated_leaf", 0))
        e_fresh = int(c.get("sscc_barriers_eliminated_fresh", 0))
        e_uniq = int(c.get("sscc_barriers_eliminated_unique", 0))
        e_tot = e_diff + e_leaf + e_fresh + e_uniq
        s_tot = emitted + e_tot
        static_per_tier[tier] = {
            "emitted": emitted,
            "eliminated_diffscc": e_diff,
            "eliminated_leaf": e_leaf,
            "eliminated_fresh": e_fresh,
            "eliminated_unique": e_uniq,
            "eliminated_total": e_tot,
            "sites_total": s_tot,
            "elision_pct": _pct(e_tot, s_tot),
        }
        dyn_per_tier[tier] = int(c.get("sscc_dyn_barriers_executed", 0))

    # Static total invariance check across all 5 tiers.
    totals_set = {int(static_per_tier[t]["sites_total"]) for t in TIER_NAMES}
    static_total_invariant_ok = len(totals_set) == 1

    # Marginal static deltas relative to `none`.
    s_none = int(static_per_tier["none"]["emitted"])
    s_scc = int(static_per_tier["type-scc"]["emitted"])
    s_leaf = int(static_per_tier["type-scc-leaf"]["emitted"])
    s_fresh = int(static_per_tier["type-scc-leaf-fresh"]["emitted"])
    s_full = int(static_per_tier["full"]["emitted"])
    static_marginal = {
        "total_sites_none": s_none,
        "diffscc": s_none - s_scc,
        "leaf_over_diffscc": s_scc - s_leaf,
        "pure_type_total": s_none - s_leaf,
        "fresh_over_type": s_leaf - s_fresh,
        "unique_over_fresh": s_fresh - s_full,
        "ownership_total": s_leaf - s_full,
        "total_eliminated": s_none - s_full,
        "residual_full": s_full,
        "diffscc_pct": _pct(s_none - s_scc, s_none),
        "leaf_over_diffscc_pct": _pct(s_scc - s_leaf, s_none),
        "pure_type_pct": _pct(s_none - s_leaf, s_none),
        "fresh_over_type_pct": _pct(s_leaf - s_fresh, s_none),
        "unique_over_fresh_pct": _pct(s_fresh - s_full, s_none),
        "ownership_pct": _pct(s_leaf - s_full, s_none),
        "total_elision_pct": _pct(s_none - s_full, s_none),
        "residual_pct": _pct(s_full, s_none),
        "monotonic_ok": s_none >= s_scc >= s_leaf >= s_fresh >= s_full >= 0,
    }

    # `full`-tier priority-ordered rule breakdown (`LeafVal > DiffScc > FreshDisjoint > UniqueOwnedDisjoint`).
    sf = static_per_tier["full"]
    sf_tot = int(sf["sites_total"])
    sf_pure = int(sf["eliminated_leaf"]) + int(sf["eliminated_diffscc"])
    sf_own = int(sf["eliminated_fresh"]) + int(sf["eliminated_unique"])
    static_full_priority = {
        "sites_total": sf_tot,
        "leaf": int(sf["eliminated_leaf"]),
        "diffscc": int(sf["eliminated_diffscc"]),
        "pure_type_total": sf_pure,
        "fresh": int(sf["eliminated_fresh"]),
        "unique": int(sf["eliminated_unique"]),
        "ownership_total": sf_own,
        "emitted": int(sf["emitted"]),
        "leaf_pct": _pct(int(sf["eliminated_leaf"]), sf_tot),
        "diffscc_pct": _pct(int(sf["eliminated_diffscc"]), sf_tot),
        "pure_type_pct": _pct(sf_pure, sf_tot),
        "fresh_pct": _pct(int(sf["eliminated_fresh"]), sf_tot),
        "unique_pct": _pct(int(sf["eliminated_unique"]), sf_tot),
        "ownership_pct": _pct(sf_own, sf_tot),
        "emitted_pct": _pct(int(sf["emitted"]), sf_tot),
    }

    # Dynamic execution-weighted breakdown from separate `--runtime-counters-json` processes.
    d_none = dyn_per_tier["none"]
    d_scc = dyn_per_tier["type-scc"]
    d_leaf = dyn_per_tier["type-scc-leaf"]
    d_fresh = dyn_per_tier["type-scc-leaf-fresh"]
    d_full = dyn_per_tier["full"]

    dyn_mono = d_none >= d_scc >= d_leaf >= d_fresh >= d_full >= 0
    native_dyn: Optional[Dict[str, int]] = None
    if all(k in tier_counters["full"] for k in NATIVE_DYN_ELIM_KEYS):
        native_dyn = {k: int(tier_counters["full"][k]) for k in NATIVE_DYN_ELIM_KEYS}

    dynamic_breakdown = {
        "source": "5_tier_differential_separate_counter_processes",
        "executed_by_tier": dict(dyn_per_tier),
        "sscc_dyn_barriers_executed_none": d_none,
        "sscc_dyn_barriers_executed_full": d_full,
        "sscc_dyn_barriers_eliminated_diffscc": d_none - d_scc,
        "sscc_dyn_barriers_eliminated_leaf": d_scc - d_leaf,
        "sscc_dyn_barriers_eliminated_pure_type": d_none - d_leaf,
        "sscc_dyn_barriers_eliminated_fresh": d_leaf - d_fresh,
        "sscc_dyn_barriers_eliminated_unique": d_fresh - d_full,
        "sscc_dyn_barriers_eliminated_ownership": d_leaf - d_full,
        "sscc_dyn_barriers_eliminated_total": d_none - d_full,
        "diffscc_pct": _pct(d_none - d_scc, d_none),
        "leaf_over_diffscc_pct": _pct(d_scc - d_leaf, d_none),
        "pure_type_pct": _pct(d_none - d_leaf, d_none),
        "fresh_over_type_pct": _pct(d_leaf - d_fresh, d_none),
        "unique_over_fresh_pct": _pct(d_fresh - d_full, d_none),
        "ownership_pct": _pct(d_leaf - d_full, d_none),
        "total_elision_pct": _pct(d_none - d_full, d_none),
        "residual_pct": _pct(d_full, d_none),
        "monotonic_ok": dyn_mono,
        "native_dyn_eliminated_full": native_dyn,
    }

    purple_all_zero = all(int(tier_counters[t].get("purple_enqueued", -1)) == 0 for t in TIER_NAMES)
    residuals = {
        t: int(tier_counters[t].get("allocation_count", 0)) - int(tier_counters[t].get("arc_deallocations", 0))
        for t in TIER_NAMES
    }

    return {
        "static_per_tier": static_per_tier,
        "static_total_invariant_ok": static_total_invariant_ok,
        "static_marginal": static_marginal,
        "static_full_priority": static_full_priority,
        "dynamic": dynamic_breakdown,
        "purple_enqueued_all_zero": purple_all_zero,
        "static_residuals_by_tier": residuals,
        "gc_summary_by_tier": {
            t: {
                "purple_enqueued": int(tier_counters[t].get("purple_enqueued", 0)),
                "gc_collects": int(tier_counters[t].get("gc_collects", 0)),
                "sscc_minor_collects": int(tier_counters[t].get("sscc_minor_collects", 0)),
                "sscc_major_collects": int(tier_counters[t].get("sscc_major_collects", 0)),
                "gc_cycles_reclaimed": int(tier_counters[t].get("gc_cycles_reclaimed", 0)),
                "sscc_witnesses_inserted": int(tier_counters[t].get("sscc_witnesses_inserted", 0)),
                "total_nodes_visited": int(tier_counters[t].get("total_nodes_visited", 0)),
                "total_edges_visited": int(tier_counters[t].get("total_edges_visited", 0)),
            }
            for t in TIER_NAMES
        },
    }


def _fmt_pct(val: Optional[float]) -> str:
    return "n/a" if val is None else f"{val:.1f}%"


def _render_markdown(payload: Mapping[str, object]) -> str:
    meta = payload["meta"]
    rows: Sequence[Mapping[str, object]] = payload["workloads"]
    timing_rows: Sequence[Mapping[str, object]] = payload["paired_timings"]

    lines: List[str] = [
        "# Phase 5B — 5-Tier `--sscc-elision` Static & Dynamic Ablation Report",
        "",
        f"- **Generated (UTC)**: `{meta['generated_utc']}`",
        f"- **Platform**: `{meta['platform']}` (`{meta['machine']}`)",
        f"- **Talqor**: `{meta['talqor_bin']}` (`{meta['talqor_version']}`, backend=`{meta['backend']}`, ThinLTO=`{meta['thinlto']}`)",
        f"- **External Real App (`bench/real_app_external/`)**: `{meta['external_app_status']}`",
        f"- **Separation Invariant**: Static & dynamic barrier counts come exclusively from separate `--runtime-counters-json` processes (`samples=1, warmup=0`). Uninstrumented timings run as independent OS processes (`n_pairs={meta['n_pairs']}`, order=`{meta['schedule_order']}`, core=`{meta['core_profile']}`). Counter-process wall times are NEVER mixed with timing tables.",
        f"- **Provenance Note**: `bench/real_app/ir_opt_engine.tq` is explicitly labeled as an **in-house application-scale benchmark**, distinct from external benchmarks in `bench/real_app_external/`.",
        f"- **Invariants**: `purple_enqueued == 0` = `{meta['purple_zero_pass']}/{meta['workload_count']}`; static total invariant = `{meta['static_total_inv_pass']}/{meta['workload_count']}`; dynamic monotonicity = `{meta['dyn_monotonic_pass']}/{meta['workload_count']}`.",
        "",
        "## 5-Tier Elision Ladder",
        "",
        "| Tier | Active Witness Rules | Layer |",
        "|---|---|---|",
        "| `none` | *(none)* | Baseline (0 rules) |",
        "| `type-scc` | `DiffScc` | Pure type (partial) |",
        "| `type-scc-leaf` | `DiffScc + LeafVal` | **Pure type layer** |",
        "| `type-scc-leaf-fresh` | `DiffScc + LeafVal + FreshDisjoint` | Pure type + Fresh |",
        "| `full` | `DiffScc + LeafVal + FreshDisjoint + UniqueOwnedDisjoint` | **Pure type + Ownership** |",
        "",
        "## Table 1 — Static Compile-Time Store-Site Breakdown (Marginal Tier-by-Tier vs `none`)",
        "",
        "| Workload | Provenance | Sites (`none`) | `DiffScc` | `+LeafVal` | **Pure Type** | `+Fresh` | `+Unique` | **Ownership** | Residual (`full`) | Total Elision |",
        "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for r in rows:
        b = r["breakdown"]
        sm = b["static_marginal"]
        lines.append(
            f"| `{r['workload_id']}` | {r['provenance']} | {sm['total_sites_none']:,} "
            f"| {sm['diffscc']:,} ({_fmt_pct(sm['diffscc_pct'])}) "
            f"| {sm['leaf_over_diffscc']:,} ({_fmt_pct(sm['leaf_over_diffscc_pct'])}) "
            f"| **{sm['pure_type_total']:,} ({_fmt_pct(sm['pure_type_pct'])})** "
            f"| {sm['fresh_over_type']:,} ({_fmt_pct(sm['fresh_over_type_pct'])}) "
            f"| {sm['unique_over_fresh']:,} ({_fmt_pct(sm['unique_over_fresh_pct'])}) "
            f"| **{sm['ownership_total']:,} ({_fmt_pct(sm['ownership_pct'])})** "
            f"| {sm['residual_full']:,} ({_fmt_pct(sm['residual_pct'])}) "
            f"| {_fmt_pct(sm['total_elision_pct'])} |"
        )

    lines.extend([
        "",
        "## Table 2 — Static `full`-Tier Rule-Priority Breakdown (`LeafVal > DiffScc > FreshDisjoint > UniqueOwnedDisjoint`)",
        "",
        "| Workload | Sites | `LeafVal` | `DiffScc` | **Pure Type** | `FreshDisjoint` | `UniqueOwned` | **Ownership** | Emitted |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
    ])
    for r in rows:
        fp = r["breakdown"]["static_full_priority"]
        lines.append(
            f"| `{r['workload_id']}` | {fp['sites_total']:,} "
            f"| {fp['leaf']:,} ({_fmt_pct(fp['leaf_pct'])}) "
            f"| {fp['diffscc']:,} ({_fmt_pct(fp['diffscc_pct'])}) "
            f"| **{fp['pure_type_total']:,} ({_fmt_pct(fp['pure_type_pct'])})** "
            f"| {fp['fresh']:,} ({_fmt_pct(fp['fresh_pct'])}) "
            f"| {fp['unique']:,} ({_fmt_pct(fp['unique_pct'])}) "
            f"| **{fp['ownership_total']:,} ({_fmt_pct(fp['ownership_pct'])})** "
            f"| {fp['emitted']:,} ({_fmt_pct(fp['emitted_pct'])}) |"
        )

    lines.extend([
        "",
        "## Table 3 — Dynamic Execution-Weighted Barrier Elimination (Separate `--runtime-counters-json` Runs)",
        "",
        "| Workload | Exec (`none`) | `DiffScc` | `+LeafVal` | **Pure Type** | `+Fresh` | `+Unique` | **Ownership** | Residual (`full`) | Total Elision | Mono OK |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|",
    ])
    for r in rows:
        dy = r["breakdown"]["dynamic"]
        lines.append(
            f"| `{r['workload_id']}` | {dy['sscc_dyn_barriers_executed_none']:,} "
            f"| {dy['sscc_dyn_barriers_eliminated_diffscc']:,} ({_fmt_pct(dy['diffscc_pct'])}) "
            f"| {dy['sscc_dyn_barriers_eliminated_leaf']:,} ({_fmt_pct(dy['leaf_over_diffscc_pct'])}) "
            f"| **{dy['sscc_dyn_barriers_eliminated_pure_type']:,} ({_fmt_pct(dy['pure_type_pct'])})** "
            f"| {dy['sscc_dyn_barriers_eliminated_fresh']:,} ({_fmt_pct(dy['fresh_over_type_pct'])}) "
            f"| {dy['sscc_dyn_barriers_eliminated_unique']:,} ({_fmt_pct(dy['unique_over_fresh_pct'])}) "
            f"| **{dy['sscc_dyn_barriers_eliminated_ownership']:,} ({_fmt_pct(dy['ownership_pct'])})** "
            f"| {dy['sscc_dyn_barriers_executed_full']:,} ({_fmt_pct(dy['residual_pct'])}) "
            f"| {_fmt_pct(dy['total_elision_pct'])} | `{dy['monotonic_ok']}` |"
        )

    agg = payload.get("aggregate_summary") or {}
    if agg:
        lines.extend([
            "",
            "## Aggregate Summary (Micro-Averaged Across Evaluated Workloads)",
            "",
            f"- **Static (summed sites across `{agg['n_workloads']}` workloads)**: total={agg['static']['total_sites_none']:,}, pure type (`DiffScc+LeafVal`)={agg['static']['pure_type_total']:,} ({_fmt_pct(agg['static']['pure_type_pct'])}), ownership (`Fresh+Unique`)={agg['static']['ownership_total']:,} ({_fmt_pct(agg['static']['ownership_pct'])}), total elision={_fmt_pct(agg['static']['total_elision_pct'])}.",
            f"- **Dynamic (summed barriers across `{agg['n_workloads']}` workloads)**: executed(`none`)={agg['dynamic']['executed_none']:,}, pure type={agg['dynamic']['pure_type']:,} ({_fmt_pct(agg['dynamic']['pure_type_pct'])}), ownership={agg['dynamic']['ownership']:,} ({_fmt_pct(agg['dynamic']['ownership_pct'])}), residual(`full`)={agg['dynamic']['executed_full']:,} ({_fmt_pct(agg['dynamic']['residual_pct'])}), total elision={_fmt_pct(agg['dynamic']['total_elision_pct'])}.",
        ])

    if timing_rows:
        lines.extend([
            "",
            f"## Table 4 — Uninstrumented Paired Alternating Timings (`n={meta['n_pairs']}`, Speedup = `base / cand`, 95% BCa CI)",
            "",
            "| Workload | Core / Sib Idle | `type-scc-leaf` vs `none` (Pure Type) | `full` vs `type-scc-leaf` (Ownership) | `full` vs `none` (Total) | Aff OK |",
            "|---|---|---|---|---|---|",
        ])
        for tr in timing_rows:
            aff = tr["cpu_affinity"]
            core_s = f"CPU {aff['cpu_index']} (idle={aff.get('sibling_idle_ok_combined')})" if aff.get("cpu_index") is not None else "unpinned"
            cs = tr["contrasts"]
            s_pure = spci.format_ratio_ci(cs["none__vs__type-scc-leaf"], kind="speedup", ci="bca", digits=3)
            s_own = spci.format_ratio_ci(cs["type-scc-leaf__vs__full"], kind="speedup", ci="bca", digits=3)
            s_tot = spci.format_ratio_ci(cs["none__vs__full"], kind="speedup", ci="bca", digits=3)
            lines.append(
                f"| `{tr['workload_id']}` | {core_s} | {s_pure} | {s_own} | {s_tot} | `{tr['all_affinity_verified']}` |"
            )

    lines.append("")
    return "\n".join(lines)


def _compute_aggregate(rows: Sequence[Mapping[str, object]]) -> Dict[str, object]:
    s_none = sum(int(r["breakdown"]["static_marginal"]["total_sites_none"]) for r in rows)
    s_scc = sum(int(r["breakdown"]["static_marginal"]["diffscc"]) for r in rows)
    s_leaf = sum(int(r["breakdown"]["static_marginal"]["leaf_over_diffscc"]) for r in rows)
    s_fresh = sum(int(r["breakdown"]["static_marginal"]["fresh_over_type"]) for r in rows)
    s_uniq = sum(int(r["breakdown"]["static_marginal"]["unique_over_fresh"]) for r in rows)
    s_res = sum(int(r["breakdown"]["static_marginal"]["residual_full"]) for r in rows)

    d_none = sum(int(r["breakdown"]["dynamic"]["sscc_dyn_barriers_executed_none"]) for r in rows)
    d_scc = sum(int(r["breakdown"]["dynamic"]["sscc_dyn_barriers_eliminated_diffscc"]) for r in rows)
    d_leaf = sum(int(r["breakdown"]["dynamic"]["sscc_dyn_barriers_eliminated_leaf"]) for r in rows)
    d_fresh = sum(int(r["breakdown"]["dynamic"]["sscc_dyn_barriers_eliminated_fresh"]) for r in rows)
    d_uniq = sum(int(r["breakdown"]["dynamic"]["sscc_dyn_barriers_eliminated_unique"]) for r in rows)
    d_full = sum(int(r["breakdown"]["dynamic"]["sscc_dyn_barriers_executed_full"]) for r in rows)

    return {
        "n_workloads": len(rows),
        "static": {
            "total_sites_none": s_none,
            "diffscc": s_scc,
            "leaf_over_diffscc": s_leaf,
            "pure_type_total": s_scc + s_leaf,
            "fresh_over_type": s_fresh,
            "unique_over_fresh": s_uniq,
            "ownership_total": s_fresh + s_uniq,
            "residual_full": s_res,
            "pure_type_pct": _pct(s_scc + s_leaf, s_none),
            "ownership_pct": _pct(s_fresh + s_uniq, s_none),
            "total_elision_pct": _pct(s_none - s_res, s_none),
        },
        "dynamic": {
            "executed_none": d_none,
            "diffscc": d_scc,
            "leaf_over_diffscc": d_leaf,
            "pure_type": d_scc + d_leaf,
            "fresh_over_type": d_fresh,
            "unique_over_fresh": d_uniq,
            "ownership": d_fresh + d_uniq,
            "executed_full": d_full,
            "diffscc_pct": _pct(d_scc, d_none),
            "leaf_over_diffscc_pct": _pct(d_leaf, d_none),
            "pure_type_pct": _pct(d_scc + d_leaf, d_none),
            "fresh_over_type_pct": _pct(d_fresh, d_none),
            "unique_over_fresh_pct": _pct(d_uniq, d_none),
            "ownership_pct": _pct(d_fresh + d_uniq, d_none),
            "residual_pct": _pct(d_full, d_none),
            "total_elision_pct": _pct(d_none - d_full, d_none),
        },
    }


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Phase 5B 5-tier `--sscc-elision` static & dynamic ablation runner."
    )
    parser.add_argument(
        "--suites",
        default="awfy,scale,real_app,real_app_external",
        help="Comma-separated suites: awfy,scale,real_app,real_app_external.",
    )
    parser.add_argument("--awfy-benchmarks", default="", help="Optional AWFY slug override.")
    parser.add_argument("--awfy-all", action="store_true", help="Include all 14 AWFY benchmarks.")
    parser.add_argument("--scale-benchmarks", default="", help="Optional bench/scale/ subset.")
    parser.add_argument("--scale-tier", choices=("quick", "full", "both"), default="quick")
    parser.add_argument(
        "--real-app-points",
        default="10000:50:50:3",
        help="Comma-separated N:rho:survival:epochs points for in-house ir_opt_engine.tq.",
    )
    parser.add_argument(
        "--external-args",
        default="",
        help="Optional extra CLI args for auto-discovered bench/real_app_external/*.tq files.",
    )
    parser.add_argument("--backend", choices=("llvm", "cranelift"), default="llvm")
    parser.add_argument("--no-lto", action="store_true")
    parser.add_argument("--warm-build", action="store_true")
    parser.add_argument("--talqor-bin", default=str(DEFAULT_TALQOR_BIN))
    parser.add_argument("--vcvars", default=str(DEFAULT_VCVARS))
    parser.add_argument("--counters-only", action="store_true", help="Skip uninstrumented paired timings.")
    parser.add_argument(
        "--timing-workloads",
        default="default",
        help="'default', 'all', or comma-separated workload_ids (e.g. awfy:havlak,scale:acyclic_btree).",
    )
    parser.add_argument("--n-pairs", type=int, default=spci.DEFAULT_MIN_PAIRS)
    parser.add_argument("--allow-underpowered", action="store_true")
    parser.add_argument(
        "--schedule-order",
        choices=("counterbalanced", "fixed"),
        default="counterbalanced",
    )
    parser.add_argument("--core-profile", choices=("p_core", "e_core", "none"), default="e_core")
    parser.add_argument("--cpu", type=int, default=None, help="Optional explicit logical CPU index.")
    parser.add_argument("--build-workers", type=int, default=4, help="Parallel workers for un-timed build phase (default: 4).")
    parser.add_argument("--max-sibling-util", type=float, default=5.0)
    parser.add_argument("--bootstrap-resamples", type=int, default=spci.DEFAULT_BOOTSTRAP_RESAMPLES)
    parser.add_argument("--seed", type=int, default=spci.DEFAULT_BOOTSTRAP_SEED)
    parser.add_argument("--timeout", type=float, default=600.0)
    parser.add_argument("--dry-run", action="store_true", help="Print plan without compiling or executing.")
    parser.add_argument(
        "--json-out",
        default=str(RESULTS_DIR / "phase5b_elision_ablation.json"),
    )
    parser.add_argument(
        "--md-out",
        default=str(RESULTS_DIR / "phase5b_elision_ablation.md"),
    )
    return parser.parse_args()


def _select_timing_workloads(workloads: Sequence[WorkloadSpec], spec_str: str) -> List[WorkloadSpec]:
    key = spec_str.strip().lower()
    if key == "all":
        return list(workloads)
    if key == "default":
        wanted = set(DEFAULT_TIMING_WORKLOADS)
        # Always include any external real-app workloads when present!
        return [w for w in workloads if w.workload_id in wanted or w.suite == "real_app_external"]
    wanted = {s.strip() for s in spec_str.split(",") if s.strip()}
    return [w for w in workloads if w.workload_id in wanted]


def main() -> int:
    args = parse_args()
    if args.n_pairs < spci.DEFAULT_MIN_PAIRS and not args.allow_underpowered and not args.counters_only and not args.dry_run:
        raise SystemExit(
            f"--n-pairs={args.n_pairs} < {spci.DEFAULT_MIN_PAIRS}; pass --allow-underpowered only for smoke tests."
        )

    workloads, ext_status = build_workload_list(args)
    timing_targets = [] if args.counters_only else _select_timing_workloads(workloads, args.timing_workloads)
    timing_ids = {w.workload_id for w in timing_targets}

    if args.dry_run:
        print(f"[5B-1 dry-run] Tiers ({len(TIER_NAMES)}): {', '.join(TIER_NAMES)}")
        print(f"[5B-1 dry-run] Workloads ({len(workloads)}), external_status={ext_status}:")
        for w in workloads:
            t_mark = "TIMED+COUNTERS" if w.workload_id in timing_ids else "COUNTERS_ONLY"
            print(f"  - {w.workload_id:36s} [{t_mark}] ({w.provenance})")
        print(f"[5B-1 dry-run] Timing n_pairs={args.n_pairs}, order={args.schedule_order}, core={args.core_profile}")
        return 0

    talqor_bin = Path(args.talqor_bin).resolve()
    if not talqor_bin.is_file():
        raise SystemExit(f"talqor binary not found: {talqor_bin}")

    env = _load_env_if_available(Path(args.vcvars))
    thinlto = (args.backend == "llvm") and (not args.no_lto) and _has_thinlto(talqor_bin)
    talqor_ver = _query_version(talqor_bin)

    compile_rows: List[Dict[str, object]] = []
    workload_rows: List[Dict[str, object]] = []
    paired_timings: List[Dict[str, object]] = []

    # Phase A: Un-timed parallel compilation of ALL counter & timed binaries (disjoint stems).
    build_jobs: List[Tuple[WorkloadSpec, str, bool]] = []
    for wl in workloads:
        for tier in TIER_NAMES:
            build_jobs.append((wl, tier, True))
            if wl.workload_id in timing_ids:
                build_jobs.append((wl, tier, False))

    cnt_bins: Dict[Tuple[str, str], Path] = {}
    timed_bins: Dict[Tuple[str, str], Path] = {}
    workers = max(1, int(args.build_workers))
    print(f"[5B-1] Building {len(build_jobs)} binaries across {workers} workers (un-timed phase)...", flush=True)

    def _run_build(job: Tuple[WorkloadSpec, str, bool]):
        wl_j, tier_j, is_cnt = job
        exe_j, info_j = build_tier_binary(
            talqor_bin=talqor_bin,
            wl=wl_j,
            tier=tier_j,
            backend=args.backend,
            thinlto=thinlto,
            with_counters=is_cnt,
            cold_build=not args.warm_build,
            env=env,
        )
        return (wl_j.workload_id, tier_j, is_cnt, exe_j, info_j)

    with ThreadPoolExecutor(max_workers=workers) as pool:
        futs = [pool.submit(_run_build, job) for job in build_jobs]
        done_count = 0
        for fut in as_completed(futs):
            wid_j, tier_j, is_cnt, exe_j, info_j = fut.result()
            compile_rows.append(info_j)
            if is_cnt:
                cnt_bins[(wid_j, tier_j)] = exe_j
            else:
                timed_bins[(wid_j, tier_j)] = exe_j
            done_count += 1
            if done_count % 20 == 0 or done_count == len(build_jobs):
                print(f"  [build] {done_count}/{len(build_jobs)} complete", flush=True)

    compile_rows.sort(key=lambda r: (str(r["workload_id"]), str(r["tier"]), str(r["artifact_kind"])))

    # Phase B: Strictly sequential execution of separate counter runs & pinned paired timings.
    for wl in workloads:
        print(f"[5B-1] === {wl.workload_id} ({wl.provenance}) ===", flush=True)
        tier_counters: Dict[str, Dict[str, int]] = {}
        timed_cmds: Dict[str, Sequence[str]] = {}

        for tier in TIER_NAMES:
            cnt_exe = cnt_bins[(wl.workload_id, tier)]
            cnt_res = win_proc.run_process(
                [str(cnt_exe), *wl.counter_args],
                cwd=wl.cwd,
                env=env or None,
                timeout_sec=args.timeout,
                label=f"Counters {wl.workload_id} ({tier})",
                measure_job_rss=False,
            )
            parsed = _parse_counters_json(cnt_res.stdout, cnt_res.stderr, f"{wl.workload_id}/{tier}")
            tier_counters[tier] = parsed

            if wl.workload_id in timing_ids:
                timed_cmds[tier] = [str(timed_bins[(wl.workload_id, tier)]), *wl.timed_args]

        breakdown = compute_workload_breakdown(tier_counters)
        workload_rows.append(
            {
                "workload_id": wl.workload_id,
                "suite": wl.suite,
                "name": wl.name,
                "slug": wl.slug,
                "provenance": wl.provenance,
                "counter_args": list(wl.counter_args),
                "timed_args": list(wl.timed_args),
                "raw_counters_by_tier": tier_counters,
                "breakdown": breakdown,
            }
        )
        sm = breakdown["static_marginal"]
        dy = breakdown["dynamic"]
        print(
            f"  [static ] pure_type={_fmt_pct(sm['pure_type_pct'])} own={_fmt_pct(sm['ownership_pct'])} "
            f"tot={_fmt_pct(sm['total_elision_pct'])} inv={breakdown['static_total_invariant_ok']}",
            flush=True,
        )
        print(
            f"  [dynamic] exec_none={dy['sscc_dyn_barriers_executed_none']:,} "
            f"pure_type={_fmt_pct(dy['pure_type_pct'])} own={_fmt_pct(dy['ownership_pct'])} "
            f"tot={_fmt_pct(dy['total_elision_pct'])} mono={dy['monotonic_ok']} "
            f"purple0={breakdown['purple_enqueued_all_zero']}",
            flush=True,
        )

        if wl.workload_id in timing_ids:
            run_data = spci.run_paired_alternating(
                timed_cmds,
                cwd=wl.cwd,
                parse_value=lambda so, se, lb, k=wl.output_kind, e=wl.expected_timed_samples: _parse_metric_us(
                    so, se, lb, k, e
                ),
                n_pairs=args.n_pairs,
                order=args.schedule_order,
                unit="us",
                env=env or None,
                timeout_sec=args.timeout,
                core_profile=args.core_profile,
                explicit_cpu=args.cpu,
                max_sibling_util_pct=args.max_sibling_util,
                min_pairs=spci.DEFAULT_MIN_PAIRS,
                allow_underpowered=args.allow_underpowered,
                label_prefix=f"5b1:{wl.workload_id}",
            )
            by_tier = run_data["values_by_config"]
            contrasts: Dict[str, Dict[str, object]] = {}
            for base_t, cand_t, desc in KEY_CONTRASTS:
                key = f"{base_t}__vs__{cand_t}"
                s = spci.summarize_paired_comparison(
                    by_tier[base_t],
                    by_tier[cand_t],
                    baseline_name=base_t,
                    candidate_name=cand_t,
                    unit="us",
                    resamples=args.bootstrap_resamples,
                    seed=args.seed,
                    min_pairs=spci.DEFAULT_MIN_PAIRS,
                    allow_underpowered=args.allow_underpowered,
                    instrumented_baseline=False,
                    instrumented_candidate=False,
                )
                s["description"] = desc
                contrasts[key] = s

            paired_timings.append(
                {
                    "workload_id": wl.workload_id,
                    "suite": wl.suite,
                    "provenance": wl.provenance,
                    "n_pairs": run_data["n_pairs"],
                    "order": run_data["order"],
                    "unit": "us",
                    "cpu_affinity": run_data["cpu_affinity"],
                    "all_affinity_verified": run_data["all_affinity_verified"],
                    "values_by_tier": by_tier,
                    "peak_rss_bytes_by_tier": run_data["peak_rss_bytes_by_config"],
                    "contrasts": contrasts,
                    "slots": run_data["slots"],
                }
            )
            print(
                f"  [timed  ] full vs none speedup="
                f"{spci.format_ratio_ci(contrasts['none__vs__full'], kind='speedup', ci='bca')} "
                f"(aff_ok={run_data['all_affinity_verified']})",
                flush=True,
            )

    purple_zero_pass = sum(1 for w in workload_rows if w["breakdown"]["purple_enqueued_all_zero"])
    static_inv_pass = sum(1 for w in workload_rows if w["breakdown"]["static_total_invariant_ok"])
    dyn_mono_pass = sum(1 for w in workload_rows if w["breakdown"]["dynamic"]["monotonic_ok"])

    payload = {
        "schema_version": 1,
        "meta": {
            "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "platform": platform.platform(),
            "machine": platform.machine(),
            "talqor_bin": str(talqor_bin),
            "talqor_version": talqor_ver,
            "backend": args.backend,
            "thinlto": thinlto,
            "tiers": list(TIER_NAMES),
            "suites": args.suites,
            "external_app_status": ext_status,
            "workload_count": len(workload_rows),
            "timed_workload_count": len(paired_timings),
            "n_pairs": args.n_pairs,
            "schedule_order": args.schedule_order,
            "core_profile": args.core_profile,
            "build_parallel_workers": workers,
            "bootstrap_resamples": args.bootstrap_resamples,
            "bootstrap_seed": args.seed,
            "purple_zero_pass": purple_zero_pass,
            "static_total_inv_pass": static_inv_pass,
            "dyn_monotonic_pass": dyn_mono_pass,
        },
        "tier_definitions": [
            {"tier": n, "description": d, "flags": list(f)} for n, d, f in ELISION_TIERS
        ],
        "compile_rows": compile_rows,
        "workloads": workload_rows,
        "aggregate_summary": _compute_aggregate(workload_rows) if workload_rows else {},
        "paired_timings": paired_timings,
    }

    json_out = Path(args.json_out)
    md_out = Path(args.md_out)
    json_out.parent.mkdir(parents=True, exist_ok=True)
    md_out.parent.mkdir(parents=True, exist_ok=True)
    json_out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    md_out.write_text(_render_markdown(payload), encoding="utf-8", newline="\n")
    print(f"\n[5B-1] Wrote {json_out} and {md_out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
