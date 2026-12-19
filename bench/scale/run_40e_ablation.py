#!/usr/bin/env python3
"""Milestone 4.0e A-I 9-Configuration Fair Ablation Runner (`bench/scale/`).

Strictly separates:
  1. `compile_rows`: cold compile wall-time, compiler Job Object peak memory, binary size.
  2. `timing_rows_steady`: uninstrumented hot-path timing (`samples=3, warmup=1`, matching
     Phase 3D / 4.0d protocol) pinned to a single P-core.
  3. `timing_rows_cold`: uninstrumented cold 1-iteration timing (`samples=1, warmup=0`)
     closing the Milestone 4.0d Finding #3 `ADAPTIVE_PURPLE_THRESHOLD` warmup-saturation
     confound on `reclaimed == 0` workloads.
  4. `counter_rows`: separate pinned `--runtime-counters-json` (`samples=1, warmup=0`)
     collecting all 13 Milestone 4.0d causal metrics (`total_nodes_visited`,
     `total_edges_visited`, `repeated_node_visits`, `max_scan_nodes`, `witness_checks`,
     `witness_insertions`, `witness_retained`, `gc_temp_allocations`, `gc_temp_bytes`,
     `trial_time_ns`, `rescue_time_ns`, `tarjan_time_ns`, `cascade_free_time_ns`),
     derived `w_scan`/`t_scan_ns`/`c_unit_ns`, `purple_enqueued == 0` checks, and
     N-invariant leak verification.

9-Config Matrix:
  A: Original Base SSCC (`legacy-gc-buffer` + `--sscc-adj=legacy` + `--sscc-elision=full`)
  B: Buffer only (`GcNodeBuffer` + `--sscc-adj=legacy` + `--sscc-elision=full`)
  C: CSR/cascade only (`legacy-gc-buffer` + `--sscc-adj=csr` + `--sscc-elision=full`)
  D: Refactored Base SSCC (`GcNodeBuffer` + `--sscc-adj=csr` + `--sscc-elision=full`)
  E: D + `--sscc-compress-fvs` (Major-GC 3-color DFS-FVS)
  F: D + `--no-sscc-elision`
  G: D + `--sscc-elision=type-scc`
  H: Symmetrically refactored `br-adaptive` (`GcNodeBuffer` + `--sscc-adj=csr`)
  I: Symmetrically refactored `br-fixed` (`GcNodeBuffer` + `--sscc-adj=csr`)
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import platform
import shlex
import sys
import types
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

SCALE_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCALE_DIR.parent.parent
AWFY_DIR = SCALE_DIR.parent / "awfy"
for p in (str(SCALE_DIR), str(AWFY_DIR)):
    if p not in sys.path:
        sys.path.insert(0, p)

if "tokens" not in sys.modules:
    try:
        import tiktoken  # noqa: F401
    except ModuleNotFoundError:
        _tok_stub = types.ModuleType("tokens")
        _tok_stub.compute_token_report = None  # type: ignore[attr-defined]
        _tok_stub.geomean = None  # type: ignore[attr-defined]
        _tok_stub.render_markdown_table = None  # type: ignore[attr-defined]
        sys.modules["tokens"] = _tok_stub

from check_counters import parse_counters_output  # noqa: E402
from run_awfy import (  # noqa: E402
    DEFAULT_LLVM_BIN_DIR,
    DEFAULT_TALQOR_BIN,
    DEFAULT_VCVARS,
    _format_mb,
    has_thinlto_runtime,
    load_msvc_llvm_env,
    query_version,
    resolve_profile_selections,
)
from run_scale import (  # noqa: E402
    _extract_counter_summary,
    build_scale_binary,
    parse_scale_output,
    summarize_phase,
)
import win_proc  # noqa: E402


def _load_scale_suite_module():
    spec = importlib.util.spec_from_file_location(
        "talqor_scale_suite_40e", SCALE_DIR / "suite.py"
    )
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Unable to load bench/scale/suite.py from {SCALE_DIR}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


_scale_suite = _load_scale_suite_module()
ScaleBenchmarkSpec = _scale_suite.ScaleBenchmarkSpec
select_scale_suite = _scale_suite.select_scale_suite


RESULTS_DIR = SCALE_DIR / "results"
DEFAULT_LEGACY_TALQOR_BIN = (
    REPO_ROOT
    / "target"
    / "release_legacy_buf"
    / ("talqor.exe" if platform.system() == "Windows" else "talqor")
)


@dataclass(frozen=True)
class AblationConfigSpec:
    code: str
    slug: str
    label: str
    use_legacy_buffer: bool
    collector: str
    flags: Tuple[str, ...]
    run_full_max: bool = True


ABLATION_MATRIX: Tuple[AblationConfigSpec, ...] = (
    AblationConfigSpec(
        code="A",
        slug="A_orig_sscc",
        label="Orig Base SSCC (FastKeyMap + legacy adj)",
        use_legacy_buffer=True,
        collector="sscc",
        flags=("--cycle-collector=sscc", "--sscc-adj=legacy", "--sscc-elision=full"),
    ),
    AblationConfigSpec(
        code="B",
        slug="B_buf_only",
        label="SSCC Buffer Only (GcNodeBuffer + legacy adj)",
        use_legacy_buffer=False,
        collector="sscc",
        flags=("--cycle-collector=sscc", "--sscc-adj=legacy", "--sscc-elision=full"),
    ),
    AblationConfigSpec(
        code="C",
        slug="C_csr_only",
        label="SSCC CSR Only (FastKeyMap + CSR + cascade)",
        use_legacy_buffer=True,
        collector="sscc",
        flags=("--cycle-collector=sscc", "--sscc-adj=csr", "--sscc-elision=full"),
    ),
    AblationConfigSpec(
        code="D",
        slug="D_refactored_sscc",
        label="Refactored Base SSCC (GcNodeBuffer + CSR)",
        use_legacy_buffer=False,
        collector="sscc",
        flags=("--cycle-collector=sscc", "--sscc-adj=csr", "--sscc-elision=full"),
    ),
    AblationConfigSpec(
        code="E",
        slug="E_sscc_dfs_fvs",
        label="D + Major-GC DFS-FVS (--sscc-compress-fvs)",
        use_legacy_buffer=False,
        collector="sscc",
        flags=(
            "--cycle-collector=sscc",
            "--sscc-adj=csr",
            "--sscc-elision=full",
            "--sscc-compress-fvs",
        ),
    ),
    AblationConfigSpec(
        code="F",
        slug="F_sscc_no_elision",
        label="D + No Elision (--no-sscc-elision)",
        use_legacy_buffer=False,
        collector="sscc",
        flags=("--cycle-collector=sscc", "--sscc-adj=csr", "--no-sscc-elision"),
    ),
    AblationConfigSpec(
        code="G",
        slug="G_sscc_type_scc",
        label="D + Type-SCC Only (--sscc-elision=type-scc)",
        use_legacy_buffer=False,
        collector="sscc",
        flags=("--cycle-collector=sscc", "--sscc-adj=csr", "--sscc-elision=type-scc"),
    ),
    AblationConfigSpec(
        code="H",
        slug="H_sym_br_adaptive",
        label="Symmetric br-adaptive (GcNodeBuffer + CSR)",
        use_legacy_buffer=False,
        collector="br-adaptive",
        flags=("--cycle-collector=br-adaptive", "--sscc-adj=csr"),
    ),
    AblationConfigSpec(
        code="I",
        slug="I_sym_br_fixed",
        label="Symmetric br-fixed (GcNodeBuffer + CSR)",
        use_legacy_buffer=False,
        collector="br-fixed",
        flags=("--cycle-collector=br-fixed", "--sscc-adj=csr"),
        run_full_max=False,
    ),
)

CONFIG_BY_CODE: Dict[str, AblationConfigSpec] = {c.code: c for c in ABLATION_MATRIX}


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Run Milestone 4.0e A-I 9-config fair ablation across bench/scale/."
    )
    parser.add_argument(
        "--benchmarks",
        default="",
        help="Optional comma-separated benchmark subset (default: all 6).",
    )
    parser.add_argument(
        "--configs",
        default="A,B,C,D,E,F,G,H,I",
        help="Comma-separated config letters from A..I (default: A,B,C,D,E,F,G,H,I).",
    )
    parser.add_argument(
        "--tiers",
        choices=("both", "quick", "full"),
        default="both",
        help="Run quick_max (all A-I), full_max (A-H + I on small-safe), or both (default: both).",
    )
    parser.add_argument("--samples", type=int, default=3, help="Steady-state timed samples (default: 3).")
    parser.add_argument("--warmup", type=int, default=1, help="Steady-state warmup iterations (default: 1).")
    parser.add_argument("--backend", choices=("llvm", "cranelift"), default="llvm")
    parser.add_argument("--no-lto", action="store_true")
    parser.add_argument("--warm-build", action="store_true")
    parser.add_argument("--talqor-bin", default=str(DEFAULT_TALQOR_BIN))
    parser.add_argument("--legacy-talqor-bin", default=str(DEFAULT_LEGACY_TALQOR_BIN))
    parser.add_argument("--vcvars", default=str(DEFAULT_VCVARS))
    parser.add_argument("--p-core", default="auto")
    parser.add_argument("--cpu-affinity", default="auto" if sys.platform == "win32" else "none")
    parser.add_argument("--max-sibling-util", type=float, default=5.0)
    parser.add_argument("--timeout", type=float, default=600.0)
    parser.add_argument(
        "--json-out",
        default=str(RESULTS_DIR / "phase4_0e_ablation_a_to_i.json"),
    )
    parser.add_argument(
        "--md-out",
        default=str(RESULTS_DIR / "phase4_0e_ablation_a_to_i.md"),
    )
    return parser.parse_args()


def _tier_ns(spec: ScaleBenchmarkSpec, cfg: AblationConfigSpec, tiers: str) -> List[Tuple[str, int]]:
    q_max = spec.quick_ns[-1]
    d_max = spec.default_ns[-1]
    out: List[Tuple[str, int]] = []
    if tiers in ("quick", "both"):
        out.append(("quick_max", q_max))
    if tiers in ("full", "both") and cfg.run_full_max:
        if d_max != q_max or tiers == "full":
            out.append(("full_max", d_max))
    return out


def _fmt_ms(val_us: Optional[float]) -> str:
    if val_us is None:
        return "—"
    return f"{val_us / 1000.0:.2f}"


def _fmt_ns_ms(val_ns: Optional[int]) -> str:
    if val_ns is None:
        return "—"
    return f"{val_ns / 1e6:.2f}"


def _render_markdown(payload: Mapping[str, object]) -> str:
    meta = payload["meta"]
    aff = payload["cpu_affinity"]
    timing_steady: Sequence[Mapping[str, object]] = payload["timing_rows_steady"]
    timing_cold: Sequence[Mapping[str, object]] = payload["timing_rows_cold"]
    counter_rows: Sequence[Mapping[str, object]] = payload["counter_rows"]
    compile_rows: Sequence[Mapping[str, object]] = payload["compile_rows"]

    lines: List[str] = [
        "# Milestone 4.0e — A–I 9-Configuration Fair Ablation Matrix (`bench/scale/`)",
        "",
        f"- **Generated (UTC)**: `{meta['generated_utc']}`",
        f"- **Platform**: `{meta['platform']}` (`{meta['machine']}`)",
        f"- **Default Binary (`B,D,E,F,G,H,I`)**: `{meta['talqor_bin']}` (`{meta['talqor_version']}`, ThinLTO=`{meta['thinlto_default']}`)",
        f"- **Legacy-Buffer Binary (`A,C`)**: `{meta['legacy_talqor_bin']}` (`{meta['legacy_talqor_version']}`, ThinLTO=`{meta['thinlto_legacy']}`)",
        f"- **Pinned Core**: `CPU {aff['cpu_index']}` (`{aff['profile']}`, mask=`{aff['mask_hex']}`, sibling=`{aff['sibling_cpus']}` util pre/post=`{aff['sibling_util_pct']}%`/`{aff.get('sibling_util_pct_post')}%`, `idle_ok={aff.get('sibling_idle_ok_combined')}`)",
        f"- **Separation Invariant**: Uninstrumented steady (`samples={meta['samples']}, warmup={meta['warmup']}`), uninstrumented cold (`samples=1, warmup=0`), and instrumented `--runtime-counters-json` (`samples=1, warmup=0`) run as strictly separate binaries/processes.",
        f"- **Invariants**: `purple_enqueued == 0` on SSCC = `{meta['sscc_purple_zero_pass']}/{meta['sscc_purple_zero_total']}`; `n_invariant_ok` = `{meta['n_invariant_pass']}/{meta['n_invariant_total']}`.",
        "",
        "## Configuration Matrix (A–I)",
        "",
        "| Code | Name | Buffer | Adj / Cascade | Elision | Compression |",
        "|---|---|---|---|---|---|",
    ]
    for c in payload["configs"]:
        lines.append(
            f"| **{c['code']}** | `{c['slug']}` | "
            f"{'Legacy `FastKeyMap`' if c['use_legacy_buffer'] else 'Intrusive `GcNodeBuffer`'} | "
            f"{'legacy' if '--sscc-adj=legacy' in c['flags'] else 'CSR + dirty-seed'} | "
            f"{'none' if '--no-sscc-elision' in c['flags'] else ('type-scc' if '--sscc-elision=type-scc' in c['flags'] else ('full' if c['collector']=='sscc' else 'n/a'))} | "
            f"{'`--sscc-compress-fvs`' if '--sscc-compress-fvs' in c['flags'] else 'off'} |"
        )

    for tier_name, tier_title in (
        ("full_max", "Table 1a — Full-Scale Headline (`default_max`, Uninstrumented Cold `1/0` vs Steady `3/1`)"),
        ("quick_max", "Table 1b — Uniform Dense Matrix (`quick_max`, ALL 9 Configs A–I, Uninstrumented Cold `1/0` vs Steady `3/1`)"),
    ):
        s_rows = [r for r in timing_steady if r["tier"] == tier_name]
        c_rows = {(r["slug"], r["code"], r["n"]): r for r in timing_cold if r["tier"] == tier_name}
        if not s_rows:
            continue
        lines.extend([
            "",
            f"## {tier_title}",
            "",
            "| Benchmark | `N` | Cfg | Cold Total (ms) | Steady Total (ms) | Construct / Work / Drop (ms) | Peak RSS (MB) | Aff OK |",
            "|---|---:|---|---:|---:|---|---:|---|",
        ])
        for r in s_rows:
            cr = c_rows.get((r["slug"], r["code"], r["n"]))
            cold_ms = _fmt_ms(cr["phases"]["total"]["median_us"]) if cr else "—"
            ph = r["phases"]
            rss = f"{r['peak_rss_bytes'] / (1024 * 1024):.1f}" if r.get("peak_rss_bytes") else "—"
            lines.append(
                f"| `{r['benchmark']}` | {r['n']:,} | **{r['code']}** (`{r['config']}`) "
                f"| {cold_ms} | {_fmt_ms(ph['total']['median_us'])} "
                f"| {_fmt_ms(ph['construct']['median_us'])} / {_fmt_ms(ph['work']['median_us'])} / {_fmt_ms(ph['drop']['median_us'])} "
                f"| {rss} | `{r['affinity_verified']}` |"
            )

    for tier_name, tier_title in (
        ("full_max", "Table 2a — Full-Scale Causal Counters (`default_max`, Separate `--runtime-counters-json`, `samples=1, warmup=0`)"),
        ("quick_max", "Table 2b — Uniform Dense Causal Counters (`quick_max`, ALL 9 Configs A–I, `samples=1, warmup=0`)"),
    ):
        k_rows = [r for r in counter_rows if r["tier"] == tier_name]
        if not k_rows:
            continue
        lines.extend([
            "",
            f"## {tier_title}",
            "",
            "| Benchmark | `N` | Cfg | GC (`Min`/`Maj`) | Reclaimed | Purple | `S_old` Peak | `W_scan` | `T_scan` (ms) | `C_unit` (ns) | Trial / Rescue / Tarjan / Free (ms) | Max Pause (ms) | Temp Allocs (MB) | W-Checks / Ins / Ret |",
            "|---|---:|---|---|---:|---:|---:|---:|---:|---:|---|---:|---:|---|",
        ])
        for r in k_rows:
            c = r["counters"]
            c_unit = f"{c['c_unit_ns']:.2f}" if c.get("c_unit_ns") is not None else "—"
            temp_mb = c["gc_temp_bytes"] / (1024.0 * 1024.0)
            lines.append(
                f"| `{r['benchmark']}` | {r['n']:,} | **{r['code']}** "
                f"| {c['gc_collects']} ({c['sscc_minor_collects']}/{c['sscc_major_collects']}) "
                f"| {c['gc_cycles_reclaimed']:,} | {c['purple_enqueued']:,} | {c['sscc_s_old_peak']:,} "
                f"| {c['w_scan']:,} | {_fmt_ns_ms(c['t_scan_ns'])} | {c_unit} "
                f"| {_fmt_ns_ms(c['trial_time_ns'])} / {_fmt_ns_ms(c['rescue_time_ns'])} / {_fmt_ns_ms(c['tarjan_time_ns'])} / {_fmt_ns_ms(c['cascade_free_time_ns'])} "
                f"| {_fmt_ns_ms(c['gc_max_pause_ns'])} "
                f"| {c['gc_temp_allocations']:,} ({temp_mb:.2f}) "
                f"| {c['witness_checks']:,} / {c['witness_insertions']:,} / {c['witness_retained']:,} |"
            )

    lines.extend([
        "",
        "## Table 3 — Compile Summary (Timed Artifacts)",
        "",
        "| Benchmark | Cfg | Cold Build (s) | Job Peak Mem | Binary (KB) |",
        "|---|---|---:|---:|---:|",
    ])
    for cr in compile_rows:
        if cr["artifact_kind"] != "timed":
            continue
        lines.append(
            f"| `{cr['benchmark']}` | **{cr['code']}** (`{cr['config']}`) "
            f"| {cr['cold_build_sec']:.2f} | {_format_mb(cr.get('build_peak_job_mem_bytes'))} "
            f"| {cr['binary_bytes'] / 1024.0:.1f} |"
        )
    lines.append("")
    return "\n".join(lines)


def main() -> None:
    args = parse_args()
    specs = select_scale_suite(args.benchmarks, implemented_only=True)
    selected_codes = [c.strip().upper() for c in args.configs.split(",") if c.strip()]
    unknown = [c for c in selected_codes if c not in CONFIG_BY_CODE]
    if unknown:
        raise SystemExit(f"Unknown config letter(s): {', '.join(unknown)}")
    cfgs = [CONFIG_BY_CODE[c] for c in selected_codes]

    talqor_bin = Path(args.talqor_bin).resolve()
    legacy_bin = Path(args.legacy_talqor_bin).resolve()
    if not talqor_bin.is_file():
        raise SystemExit(f"Default talqor binary not found: {talqor_bin}")
    if any(c.use_legacy_buffer for c in cfgs) and not legacy_bin.is_file():
        raise SystemExit(f"Legacy-gc-buffer talqor binary not found: {legacy_bin}")

    msvc_llvm_env = load_msvc_llvm_env(
        vcvars_path=Path(args.vcvars),
        llvm_bin_dir=DEFAULT_LLVM_BIN_DIR,
    )
    thinlto_default = (args.backend == "llvm") and (not args.no_lto) and has_thinlto_runtime(talqor_bin)[0]
    thinlto_legacy = (
        (args.backend == "llvm")
        and (not args.no_lto)
        and legacy_bin.is_file()
        and has_thinlto_runtime(legacy_bin)[0]
    )
    tq_dir = SCALE_DIR / "talqor"
    compile_rows: List[Dict[str, object]] = []
    timed_bins: Dict[Tuple[str, str], Tuple[Path, int]] = {}
    cnt_bins: Dict[Tuple[str, str], Tuple[Path, int]] = {}

    for spec in specs:
        for cfg in cfgs:
            t_bin = legacy_bin if cfg.use_legacy_buffer else talqor_bin
            t_lto = thinlto_legacy if cfg.use_legacy_buffer else thinlto_default
            for with_cnt in (False, True):
                exe, crow, eff_lto = build_scale_binary(
                    talqor_bin=t_bin,
                    spec=spec,
                    backend=args.backend,
                    thinlto_active=t_lto,
                    config_name=cfg.slug,
                    config_flags=cfg.flags,
                    extra_flags=(),
                    with_counters=with_cnt,
                    cold_build=not args.warm_build,
                    env=msvc_llvm_env,
                )
                crow["code"] = cfg.code
                crow["thinlto_effective"] = eff_lto
                compile_rows.append(crow)
                if with_cnt:
                    cnt_bins[(spec.slug, cfg.code)] = (exe, int(crow["binary_bytes"]))
                else:
                    timed_bins[(spec.slug, cfg.code)] = (exe, int(crow["binary_bytes"]))
        print(f"[4.0e] Built all {len(cfgs)*2} binaries for {spec.name}", flush=True)

    selections = resolve_profile_selections(
        core_profile="p_core",
        cpu_affinity_spec=args.cpu_affinity,
        p_core_spec=args.p_core,
        e_core_spec="18",
        max_sibling_util_pct=args.max_sibling_util,
    )
    sel = selections[0]
    print(
        f"[4.0e] Pinned CPU={sel.cpu_index} ({sel.profile}, mask={sel.mask_hex}, "
        f"sibling={sel.sibling_cpus} util={sel.sibling_util_pct}% idle_ok={sel.sibling_idle_ok})",
        flush=True,
    )

    timing_rows_steady: List[Dict[str, object]] = []
    timing_rows_cold: List[Dict[str, object]] = []
    counter_rows: List[Dict[str, object]] = []

    for spec_idx, spec in enumerate(specs):
        shift = spec_idx % max(1, len(cfgs))
        cfg_order = cfgs[shift:] + cfgs[:shift]
        extra = spec.default_extra

        for cfg in cfg_order:
            tier_points = _tier_ns(spec, cfg, args.tiers)
            exe_timed, bin_bytes = timed_bins[(spec.slug, cfg.code)]
            exe_cnt, _ = cnt_bins[(spec.slug, cfg.code)]

            for tier_name, n_val in tier_points:
                # 1. Uninstrumented cold (samples=1, warmup=0)
                cold_res = win_proc.run_process(
                    [str(exe_timed), "1", "0", str(n_val), str(extra)],
                    cwd=tq_dir,
                    env=msvc_llvm_env,
                    timeout_sec=args.timeout,
                    label=f"Cold {spec.name} ({cfg.code} N={n_val})",
                    cpu_affinity_mask=sel.mask,
                    measure_job_rss=False,
                )
                cold_phases = {
                    k: summarize_phase(v)
                    for k, v in parse_scale_output(
                        cold_res.stdout, 1, f"Cold {spec.name} ({cfg.code} N={n_val})"
                    ).items()
                }
                timing_rows_cold.append(
                    {
                        "tier": tier_name,
                        "benchmark": spec.name,
                        "slug": spec.slug,
                        "code": cfg.code,
                        "config": cfg.slug,
                        "n": n_val,
                        "extra": extra,
                        "samples": 1,
                        "warmup": 0,
                        "binary_bytes": bin_bytes,
                        "peak_rss_bytes": cold_res.peak_rss_bytes,
                        "affinity_verified": cold_res.affinity_verified,
                        "verified_affinity_mask_hex": cold_res.verified_affinity_mask_hex,
                        "phases": cold_phases,
                    }
                )

                # 2. Uninstrumented steady-state (samples=3, warmup=1)
                st_res = win_proc.run_process(
                    [str(exe_timed), str(args.samples), str(args.warmup), str(n_val), str(extra)],
                    cwd=tq_dir,
                    env=msvc_llvm_env,
                    timeout_sec=args.timeout,
                    label=f"Steady {spec.name} ({cfg.code} N={n_val})",
                    cpu_affinity_mask=sel.mask,
                    measure_job_rss=False,
                )
                st_phases = {
                    k: summarize_phase(v)
                    for k, v in parse_scale_output(
                        st_res.stdout, args.samples, f"Steady {spec.name} ({cfg.code} N={n_val})"
                    ).items()
                }
                timing_rows_steady.append(
                    {
                        "tier": tier_name,
                        "benchmark": spec.name,
                        "slug": spec.slug,
                        "code": cfg.code,
                        "config": cfg.slug,
                        "n": n_val,
                        "extra": extra,
                        "samples": args.samples,
                        "warmup": args.warmup,
                        "binary_bytes": bin_bytes,
                        "peak_rss_bytes": st_res.peak_rss_bytes,
                        "affinity_verified": st_res.affinity_verified,
                        "verified_affinity_mask_hex": st_res.verified_affinity_mask_hex,
                        "phases": st_phases,
                    }
                )
                print(
                    f"  [{tier_name:9s}] {spec.name:21s} {cfg.code} ({cfg.slug:18s}) "
                    f"N={n_val:7d} cold={cold_phases['total']['median_us']/1000.0:8.2f}ms "
                    f"steady={st_phases['total']['median_us']/1000.0:8.2f}ms "
                    f"aff_ok={st_res.affinity_verified}",
                    flush=True,
                )

                # 3. Separate instrumented counters (samples=1, warmup=0)
                cnt_res = win_proc.run_process(
                    [str(exe_cnt), "1", "0", str(n_val), str(extra)],
                    cwd=tq_dir,
                    env=msvc_llvm_env,
                    timeout_sec=args.timeout,
                    label=f"Counters {spec.name} ({cfg.code} N={n_val})",
                    cpu_affinity_mask=sel.mask,
                )
                raw_cnt = parse_counters_output(
                    cnt_res.stdout, cnt_res.stderr, f"Counters {spec.name} ({cfg.code} N={n_val})"
                )
                cnt_sum = _extract_counter_summary(raw_cnt)
                counter_rows.append(
                    {
                        "tier": tier_name,
                        "benchmark": spec.name,
                        "slug": spec.slug,
                        "code": cfg.code,
                        "config": cfg.slug,
                        "collector": cfg.collector,
                        "n": n_val,
                        "extra": extra,
                        "affinity_verified": cnt_res.affinity_verified,
                        "verified_affinity_mask_hex": cnt_res.verified_affinity_mask_hex,
                        "counters": cnt_sum,
                    }
                )

    # Check N-invariant static residuals across tiers per (slug, code) and
    # verify single-tier configs (e.g., Config I quick_max-only) match the
    # benchmark's N-invariant static residual from multi-tier configs.
    residuals_by_pair: Dict[Tuple[str, str], List[int]] = {}
    residuals_by_slug: Dict[str, List[int]] = {}
    for cr in counter_rows:
        r_val = int(cr["counters"]["static_residual"])
        residuals_by_pair.setdefault((cr["slug"], cr["code"]), []).append(r_val)
        residuals_by_slug.setdefault(cr["slug"], []).append(r_val)
    n_inv_pass = 0
    for cr in counter_rows:
        res_list = residuals_by_pair[(cr["slug"], cr["code"])]
        slug_set = set(residuals_by_slug[cr["slug"]])
        ok = (
            len(set(res_list)) == 1
            and len(slug_set) == 1
            and all(0 <= r <= 64 for r in res_list)
        )
        cr["n_invariant_ok"] = ok
        if ok:
            n_inv_pass += 1

    sscc_rows = [r for r in counter_rows if r["collector"] == "sscc"]
    sscc_purple_zero_pass = sum(1 for r in sscc_rows if r["counters"]["purple_enqueued"] == 0)

    # Canonical sort
    spec_rank = {s.slug: i for i, s in enumerate(specs)}
    code_rank = {c.code: i for i, c in enumerate(ABLATION_MATRIX)}
    tier_rank = {"full_max": 0, "quick_max": 1}
    for lst in (timing_rows_steady, timing_rows_cold, counter_rows):
        lst.sort(key=lambda r: (tier_rank[r["tier"]], spec_rank[r["slug"]], code_rank[r["code"]], r["n"]))

    post_sib_util: Optional[float] = None
    post_sib_idle_ok: Optional[bool] = sel.sibling_idle_ok
    if sys.platform == "win32" and sel.sibling_cpus:
        util_after = win_proc.sample_cpu_utilization(window_ms=150)
        vals = [util_after[s] for s in sel.sibling_cpus if s in util_after]
        if vals:
            post_sib_util = round(max(vals), 2)
            post_sib_idle_ok = bool(
                sel.sibling_idle_ok and post_sib_util <= sel.max_sibling_util_threshold_pct
            )
    aff_dict = sel.to_dict()
    aff_dict["sibling_util_pct_post"] = post_sib_util
    aff_dict["sibling_idle_ok_combined"] = post_sib_idle_ok

    payload = {
        "schema_version": 2,
        "meta": {
            "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "platform": platform.platform(),
            "machine": platform.machine(),
            "backend": args.backend,
            "samples": args.samples,
            "warmup": args.warmup,
            "tiers": args.tiers,
            "talqor_bin": str(talqor_bin),
            "talqor_version": query_version([str(talqor_bin), "--version"]),
            "legacy_talqor_bin": str(legacy_bin),
            "legacy_talqor_version": (
                query_version([str(legacy_bin), "--version"]) if legacy_bin.is_file() else "n/a"
            ),
            "thinlto_default": thinlto_default,
            "thinlto_legacy": thinlto_legacy,
            "sscc_purple_zero_pass": sscc_purple_zero_pass,
            "sscc_purple_zero_total": len(sscc_rows),
            "n_invariant_pass": n_inv_pass,
            "n_invariant_total": len(counter_rows),
        },
        "cpu_affinity": aff_dict,
        "configs": [
            {
                "code": c.code,
                "slug": c.slug,
                "label": c.label,
                "use_legacy_buffer": c.use_legacy_buffer,
                "collector": c.collector,
                "flags": list(c.flags),
            }
            for c in cfgs
        ],
        "compile_rows": compile_rows,
        "timing_rows_cold": timing_rows_cold,
        "timing_rows_steady": timing_rows_steady,
        "counter_rows": counter_rows,
    }

    json_out = Path(args.json_out)
    md_out = Path(args.md_out)
    json_out.parent.mkdir(parents=True, exist_ok=True)
    md_out.parent.mkdir(parents=True, exist_ok=True)
    json_out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    md_out.write_text(_render_markdown(payload), encoding="utf-8", newline="\n")
    print(f"\n[4.0e] Wrote {json_out} and {md_out}")


if __name__ == "__main__":
    main()
