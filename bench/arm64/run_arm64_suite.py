#!/usr/bin/env python3
"""Standardized optional ARM64 cross-architecture benchmark runner (Phase 6C.2).

Designed to live at `bench/arm64/run_arm64_suite.py` once Phase 6A commits.
Optional plug-and-play extension: NEVER blocks Windows Raptor Lake or native
Linux Xeon 8470Q results, and cleanly skips with exit code 0 when executed on
non-ARM64 hosts (unless `--self-test`, `--dry-run`, or `--allow-emulated`).

Strict scientific integrity rules:
  - Output sets `standalone_arm64_cross_arch=true` and
    `must_not_merge_with_x86_tables=true`.
  - Pure stdlib statistics: geometric mean, median, CV%, paired log-ratio
    Student-t 95% CI, and 10,000-resample BCa bootstrap 95% CI.
  - Zero silent fallbacks (`0.00` masking forbidden).
  - Uninstrumented paired timing OS processes (`n=30` default, rotated order,
    pinned CPU core via `taskset -c <core>` on Linux) strictly separated from
    `--runtime-counters-json` diagnostic processes.
  - Reuses `bench/linux_nim_orc/measure_rss_exec.c` natively on ARM64 Linux
    to eliminate the ~20 MB Python `os.wait4` parent-RSS inheritance floor.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from datetime import datetime, timezone
import json
import math
import os
from pathlib import Path
import platform
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

THIS_DIR = Path(__file__).resolve().parent
REPO_ROOT = THIS_DIR.parent.parent
RESULTS_DIR = THIS_DIR / "results"
DEFAULT_BUILD_ROOT = Path.home() / ".cache" / "talqor_arm64_build"
RSS_WRAPPER_MAX_FLOOR_KB = 2560

ARM64_MACHINES = frozenset({"aarch64", "arm64", "armv8l", "armv8b"})

PHASE_RE = re.compile(
    r"^PHASE_US\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s*$"
)
STATS_RE = re.compile(r"^STATS\s+([0-9 ]+)\s*$")
CHECKSUM_RE = re.compile(r"^CHECKSUM\s+([0-9]+)\s*$")
RESULT_VERIFIED_RE = re.compile(r"^RESULT\b.*\bverified=true\b")

EXTERNAL_APP_MANIFEST: Tuple[Dict[str, object], ...] = (
    # Existing Phase 5B external apps
    {"name": "quad_edge_delaunay", "params": [600, 250, 50, 6], "group": "phase5b"},
    {"name": "jolden_health", "params": [5, 300, 19950301], "group": "phase5b"},
    # Phase 6C Group A external apps
    {"name": "jolden_mst", "params": [256, 64, 6, 19950302], "group": "phase6c_a"},
    {"name": "jolden_perimeter", "params": [10, 4, 10, 19950303], "group": "phase6c_a"},
    {"name": "splay_parent_cache", "params": [4096, 16384, 120000, 19850701], "group": "phase6c_a"},
    # Phase 6C Group B external apps
    {"name": "jolden_tsp", "params": [2047, 6, 2, 19950701], "group": "phase6c_b"},
    {"name": "cdcl_watched_sat", "params": [18, 65, 6, 20010618], "group": "phase6c_b"},
    {"name": "dynamic_pagerank", "params": [1200, 250, 6, 60, 12, 19991101], "group": "phase6c_b"},
)

SCALE_APP_MANIFEST: Tuple[Dict[str, object], ...] = (
    {"name": "acyclic_btree", "rel_tq": "bench/scale/talqor/acyclic_btree.tq", "params": [65535, 4]},
    {"name": "acyclic_llist", "rel_tq": "bench/scale/talqor/acyclic_llist.tq", "params": [100000, 4]},
    {"name": "acyclic_rbtree", "rel_tq": "bench/scale/talqor/acyclic_rbtree.tq", "params": [50000, 2]},
    {"name": "cyclic_mixed_graph", "rel_tq": "bench/scale/talqor/cyclic_mixed_graph.tq", "params": [50000, 5]},
    {"name": "cyclic_figure8_split", "rel_tq": "bench/scale/talqor/cyclic_figure8_split.tq", "params": [10000, 3]},
    {"name": "ir_opt_engine", "rel_tq": "bench/real_app/ir_opt_engine.tq", "params": [50000, 50, 50, 3]},
)

DEFAULT_LANES: Tuple[Tuple[str, str, Tuple[str, ...]], ...] = (
    ("cpp_clang_o2_lto", "cpp", ("-O2", "-flto", "-std=c++17", "-Wall", "-Wextra", "-Werror")),
    ("talqor_llvm_br_adaptive", "talqor", ("--backend=llvm", "--cycle-collector=br-adaptive", "-O2")),
    ("talqor_llvm_sscc", "talqor", ("--backend=llvm", "--cycle-collector=sscc", "-O2")),
    ("talqor_llvm_sscc_fvs", "talqor", ("--backend=llvm", "--cycle-collector=sscc", "--sscc-compress-fvs", "-O2")),
)


# ---------------------------------------------------------------------------
# Pure-stdlib statistics (matching run_linux_nim_orc.py)
# ---------------------------------------------------------------------------

def geomean(xs: Sequence[float]) -> float:
    vals = [float(x) for x in xs]
    if not vals or any(x <= 0.0 or not math.isfinite(x) for x in vals):
        raise ValueError(f"geomean requires positive finite values, got {xs!r}")
    return math.exp(sum(math.log(x) for x in vals) / len(vals))


def _betacf(a: float, b: float, x: float) -> float:
    fpmin = 1.0e-30
    qab = a + b
    qap = a + 1.0
    qam = a - 1.0
    c = 1.0
    d = 1.0 - qab * x / qap
    if abs(d) < fpmin:
        d = fpmin
    d = 1.0 / d
    h = d
    for m in range(1, 201):
        m2 = 2 * m
        aa = m * (b - m) * x / ((qam + m2) * (a + m2))
        d = 1.0 + aa * d
        d = fpmin if abs(d) < fpmin else d
        c = 1.0 + aa / c
        c = fpmin if abs(c) < fpmin else c
        d = 1.0 / d
        h *= d * c
        aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2))
        d = 1.0 + aa * d
        d = fpmin if abs(d) < fpmin else d
        c = 1.0 + aa / c
        c = fpmin if abs(c) < fpmin else c
        d = 1.0 / d
        delta = d * c
        h *= delta
        if abs(delta - 1.0) < 3.0e-12:
            break
    return h


def _betainc(a: float, b: float, x: float) -> float:
    if x <= 0.0:
        return 0.0
    if x >= 1.0:
        return 1.0
    bt = math.exp(
        math.lgamma(a + b) - math.lgamma(a) - math.lgamma(b)
        + a * math.log(x) + b * math.log(1.0 - x)
    )
    if x < (a + 1.0) / (a + b + 2.0):
        return bt * _betacf(a, b, x) / a
    return 1.0 - bt * _betacf(b, a, 1.0 - x) / b


def t_crit_95(df: int) -> float:
    if df <= 0:
        raise ValueError(f"df must be positive, got {df}")
    lo, hi = 0.0, 20.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        x = df / (df + mid * mid)
        if _betainc(0.5 * df, 0.5, x) > 0.05:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def _norm_cdf(z: float) -> float:
    return 0.5 * (1.0 + math.erf(z / math.sqrt(2.0)))


def _norm_ppf(p: float) -> float:
    p = min(max(p, 1e-12), 1.0 - 1e-12)
    lo, hi = -8.0, 8.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if _norm_cdf(mid) < p:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def summarize_ms(xs: Sequence[float]) -> Dict[str, object]:
    vals = [float(x) for x in xs]
    if not vals or any(x <= 0.0 or not math.isfinite(x) for x in vals):
        raise ValueError(f"summarize_ms requires positive finite timings, got {xs!r}")
    n = len(vals)
    mn = statistics.fmean(vals)
    sd = statistics.stdev(vals) if n >= 2 else 0.0
    return {
        "n": n,
        "geomean_ms": round(geomean(vals), 4),
        "median_ms": round(statistics.median(vals), 4),
        "mean_ms": round(mn, 4),
        "stdev_ms": round(sd, 4),
        "cv_pct": round((100.0 * sd / mn) if mn > 0.0 else 0.0, 2),
        "min_ms": round(min(vals), 4),
        "max_ms": round(max(vals), 4),
    }


def paired_ratio_stats(
    numer_ms: Sequence[float],
    denom_ms: Sequence[float],
    *,
    resamples: int = 10000,
    seed: int = 20261220,
) -> Dict[str, object]:
    if len(numer_ms) != len(denom_ms) or not numer_ms:
        raise ValueError("paired_ratio_stats requires equal non-empty vectors")
    n = len(numer_ms)
    ratios = [float(a) / float(b) for a, b in zip(numer_ms, denom_ms)]
    if any(r <= 0.0 or not math.isfinite(r) for r in ratios):
        raise ValueError("paired_ratio_stats encountered non-positive or non-finite ratio")
    logs = [math.log(r) for r in ratios]
    mean_log = statistics.fmean(logs)
    gm_ratio = math.exp(mean_log)
    med_ratio = statistics.median(ratios)
    if n < 2:
        return {
            "n_pairs": n,
            "geomean_ratio": round(gm_ratio, 4),
            "median_ratio": round(med_ratio, 4),
            "t_ci95_low": round(gm_ratio, 4),
            "t_ci95_high": round(gm_ratio, 4),
            "bca_ci95_low": round(gm_ratio, 4),
            "bca_ci95_high": round(gm_ratio, 4),
            "paired_ratios": [round(r, 4) for r in ratios],
        }
    sd_log = math.sqrt(sum((x - mean_log) ** 2 for x in logs) / (n - 1))
    se_log = sd_log / math.sqrt(n)
    tc = t_crit_95(n - 1)
    t_lo = math.exp(mean_log - tc * se_log)
    t_hi = math.exp(mean_log + tc * se_log)

    rng = random.Random(seed)
    boots = [math.exp(sum(logs[rng.randrange(n)] for _ in range(n)) / n) for _ in range(resamples)]
    boots.sort()

    # Bias-corrected and accelerated (BCa) interval on log-ratio mean.
    less = sum(1 for b in boots if b < gm_ratio)
    z0 = _norm_ppf(max(min(less / resamples, 1.0 - 1.0 / (resamples + 1)), 1.0 / (resamples + 1)))
    jack = [(sum(logs) - logs[i]) / (n - 1) for i in range(n)]
    jmean = statistics.fmean(jack)
    num = sum((jmean - j) ** 3 for j in jack)
    den = 6.0 * (sum((jmean - j) ** 2 for j in jack) ** 1.5)
    accel = (num / den) if den > 1e-18 else 0.0

    def _bca_q(alpha: float) -> float:
        za = _norm_ppf(alpha)
        denom = 1.0 - accel * (z0 + za)
        if abs(denom) < 1e-12:
            adj = alpha
        else:
            adj = _norm_cdf(z0 + (z0 + za) / denom)
        idx = int(round(min(max(adj, 0.0), 1.0) * (resamples - 1)))
        return boots[idx]

    return {
        "n_pairs": n,
        "geomean_ratio": round(gm_ratio, 4),
        "median_ratio": round(med_ratio, 4),
        "t_ci95_low": round(t_lo, 4),
        "t_ci95_high": round(t_hi, 4),
        "bca_ci95_low": round(_bca_q(0.025), 4),
        "bca_ci95_high": round(_bca_q(0.975), 4),
        "paired_ratios": [round(r, 4) for r in ratios],
    }


# ---------------------------------------------------------------------------
# Environment probing & RSS wrapper build
# ---------------------------------------------------------------------------

def detect_host_info() -> Dict[str, object]:
    machine = platform.machine().lower()
    cpu_model = platform.processor() or "unknown"
    if platform.system() == "Linux" and Path("/proc/cpuinfo").exists():
        try:
            for line in Path("/proc/cpuinfo").read_text(encoding="utf-8", errors="replace").splitlines():
                if line.startswith(("model name", "Model", "Hardware")):
                    _, _, rhs = line.partition(":")
                    if rhs.strip():
                        cpu_model = rhs.strip()
                        break
        except OSError:
            pass
    return {
        "system": platform.system(),
        "release": platform.release(),
        "machine": machine,
        "is_arm64": machine in ARM64_MACHINES,
        "cpu_model": cpu_model,
        "logical_cpus": os.cpu_count() or 0,
        "python_version": platform.python_version(),
    }


def query_tool_version(cmd: Sequence[str]) -> Optional[str]:
    if not cmd or shutil.which(cmd[0]) is None and not Path(cmd[0]).exists():
        return None
    try:
        pr = subprocess.run(list(cmd), capture_output=True, text=True, timeout=15.0)
        if pr.returncode != 0:
            return None
        for line in (pr.stdout + "\n" + pr.stderr).splitlines():
            s = line.strip()
            if s:
                return s
    except Exception:
        return None
    return None


def build_rss_wrapper(
    rss_src: Path,
    build_dir: Path,
    *,
    cc: str = "cc",
    core: Optional[int] = None,
) -> Tuple[Path, Dict[str, object]]:
    if not rss_src.exists():
        raise FileNotFoundError(f"Missing RSS wrapper source: {rss_src}")
    build_dir.mkdir(parents=True, exist_ok=True)
    exe = build_dir / "measure_rss_exec"
    cmd = [cc, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-Wpedantic", str(rss_src), "-o", str(exe)]
    pr = subprocess.run(cmd, capture_output=True, text=True, timeout=60.0)
    if pr.returncode != 0:
        raise RuntimeError(f"Failed compiling measure_rss_exec.c:\n{pr.stderr}")
    st_cmd = [str(exe), "--self-test"]
    if core is not None:
        st_cmd.extend(["--core", str(core)])
    st = subprocess.run(st_cmd, capture_output=True, text=True, timeout=30.0)
    if st.returncode != 0:
        raise RuntimeError(f"measure_rss_exec --self-test failed:\n{st.stdout}\n{st.stderr}")
    meta = json.loads(st.stdout.strip().splitlines()[-1])
    floor_kb = int(meta.get("ru_maxrss_kb", -1))
    if floor_kb <= 0 or floor_kb > RSS_WRAPPER_MAX_FLOOR_KB:
        raise RuntimeError(f"ARM64 RSS wrapper floor out of bounds: {floor_kb} KB (limit {RSS_WRAPPER_MAX_FLOOR_KB})")
    return exe, meta


def parse_last_json_object(text: str) -> Optional[Dict[str, object]]:
    for line in reversed(text.splitlines()):
        s = line.strip()
        for pfx in ("RUNTIME_COUNTERS_JSON ", "MIR_STATS_JSON "):
            if s.startswith(pfx):
                s = s[len(pfx):].strip()
                break
        if s.startswith("{") and s.endswith("}"):
            try:
                obj = json.loads(s)
                if isinstance(obj, dict):
                    return obj
            except json.JSONDecodeError:
                continue
    return None


def validate_arm64_report(report: Mapping[str, object]) -> List[str]:
    errors: List[str] = []
    if report.get("standalone_arm64_cross_arch") is not True:
        errors.append("standalone_arm64_cross_arch must be True")
    if report.get("must_not_merge_with_x86_tables") is not True:
        errors.append("must_not_merge_with_x86_tables must be True")
    for key in ("schema_version", "generated_utc", "host", "toolchains", "plan", "results"):
        if key not in report:
            errors.append(f"missing required top-level key: {key}")
    for row in report.get("results", []):  # type: ignore[union-attr]
        for ln, ldata in row.get("lanes", {}).items():
            s = ldata.get("summary", {})
            for fld in ("geomean_ms", "median_ms"):
                val = s.get(fld)
                if val is None or float(val) <= 0.0:
                    errors.append(f"non-positive or missing {row.get('app')}/{ln}.{fld}={val!r}")
    return errors


def build_execution_plan(suite: str, repeats: int, warmup: int, core: Optional[int]) -> Dict[str, object]:
    suites = ["external", "scale", "calibration", "nim_orc"] if suite == "all" else [suite]
    plan: Dict[str, object] = {
        "suites": suites,
        "repeats": repeats,
        "warmup": warmup,
        "core": core,
        "lanes": [{"name": n, "kind": k, "flags": list(fl)} for n, k, fl in DEFAULT_LANES],
    }
    if "external" in suites:
        plan["external_apps"] = list(EXTERNAL_APP_MANIFEST)
    if "scale" in suites:
        plan["scale_apps"] = list(SCALE_APP_MANIFEST)
    if "calibration" in suites:
        plan["calibration_dir"] = "bench/cost_model/calibration_micros"
    if "nim_orc" in suites:
        plan["nim_orc_runner"] = "bench/linux_nim_orc/run_linux_nim_orc.py"
    return plan


def run_timed_binary(
    exe: Path,
    args: Sequence[str],
    *,
    rss_wrapper: Optional[Path],
    core: Optional[int],
    timeout_sec: float,
) -> Dict[str, object]:
    meta_path: Optional[Path] = None
    try:
        if rss_wrapper is not None:
            fd, tmp_name = tempfile.mkstemp(prefix="arm64_rss_", suffix=".json")
            os.close(fd)
            meta_path = Path(tmp_name)
            cmd = [str(rss_wrapper), "--meta-file", str(meta_path)]
            if core is not None:
                cmd.extend(["--core", str(core)])
            cmd.append("--")
            cmd.append(str(exe))
            cmd.extend(args)
        elif core is not None and platform.system() == "Linux" and shutil.which("taskset"):
            cmd = ["taskset", "-c", str(core), str(exe), *args]
        else:
            cmd = [str(exe), *args]

        t0 = time.perf_counter()
        pr = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_sec)
        wall_ms = (time.perf_counter() - t0) * 1000.0
        if pr.returncode != 0:
            raise RuntimeError(f"Run failed (rc={pr.returncode}) {' '.join(cmd)}:\n{pr.stderr}\n{pr.stdout}")

        peak_rss_kb: Optional[int] = None
        if meta_path is not None and meta_path.exists():
            meta = json.loads(meta_path.read_text(encoding="utf-8"))
            peak_rss_kb = int(meta["ru_maxrss_kb"])

        phases: List[Tuple[float, float, float, float]] = []
        stats_line: Optional[List[int]] = None
        checksum: Optional[int] = None
        verified = False
        for raw in pr.stdout.splitlines():
            line = raw.strip()
            m = PHASE_RE.match(line)
            if m:
                phases.append((float(m.group(1)), float(m.group(2)), float(m.group(3)), float(m.group(4))))
                continue
            ms = STATS_RE.match(line)
            if ms:
                stats_line = [int(tok) for tok in ms.group(1).split()]
                continue
            mc = CHECKSUM_RE.match(line)
            if mc:
                checksum = int(mc.group(1))
                continue
            if RESULT_VERIFIED_RE.match(line):
                verified = True
        if not verified or checksum is None or not phases:
            raise RuntimeError(f"Malformed benchmark output from {' '.join(cmd)}:\n{pr.stdout}")
        total_ms = phases[-1][3] / 1000.0
        if total_ms <= 0.0:
            raise RuntimeError(f"Unexpected non-positive total_ms={total_ms} from {' '.join(cmd)}")
        return {
            "total_ms": total_ms,
            "build_ms": phases[-1][0] / 1000.0,
            "work_ms": phases[-1][1] / 1000.0,
            "drop_ms": phases[-1][2] / 1000.0,
            "proc_wall_ms": wall_ms,
            "checksum": checksum,
            "stats": stats_line,
            "peak_rss_kb": peak_rss_kb,
        }
    finally:
        if meta_path is not None and meta_path.exists():
            try:
                meta_path.unlink()
            except OSError:
                pass


def render_markdown(report: Mapping[str, object]) -> str:
    host = report["host"]  # type: ignore[index]
    lines = [
        "# Optional ARM64 Cross-Architecture Benchmark Report",
        "",
        f"- Generated: `{report['generated_utc']}`",
        f"- Status: **`{report['status']}`**",
        f"- Host: `{host['system']} {host['release']} {host['machine']}` / `{host['cpu_model']}` (`{host['logical_cpus']}` CPUs)",  # type: ignore[index]
        f"- Isolation: **`standalone_arm64_cross_arch=true`, `must_not_merge_with_x86_tables=true`**",
        "",
        "## Timing Summary (Uninstrumented Paired Processes)",
        "",
        "| Suite | App | Lane | n | Geomean (ms) | Median (ms) | CV (%) | RSS med (KB) | vs `br-adaptive` (BCA 95% CI) | vs `cpp_clang_o2_lto` (BCA 95% CI) |",
        "| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- | --- |",
    ]
    for row in report.get("results", []):  # type: ignore[union-attr]
        for ln, ldata in row.get("lanes", {}).items():
            s = ldata["summary"]
            rss = ldata.get("rss_median_kb")
            rss_s = str(rss) if rss is not None else "n/a"

            def _fmt(k: str) -> str:
                p = ldata.get(k)
                if not p:
                    return "--"
                return f"{p['geomean_ratio']:.3f}x [{p['bca_ci95_low']:.3f}, {p['bca_ci95_high']:.3f}]"

            lines.append(
                f"| `{row['suite']}` | `{row['app']}` | `{ln}` | {s['n']} | "
                f"{s['geomean_ms']:.2f} | {s['median_ms']:.2f} | {s['cv_pct']:.1f} | "
                f"{rss_s} | {_fmt('vs_br_adaptive')} | {_fmt('vs_cpp')} |"
            )
    lines.append("")
    return "\n".join(lines)


def run_self_test() -> int:
    # 1. Exact statistics checks
    gm = geomean([2.0, 8.0])
    assert abs(gm - 4.0) < 1e-9, gm
    tc10 = t_crit_95(10)
    assert abs(tc10 - 2.228138852) < 1e-5, tc10
    pr = paired_ratio_stats([10.0, 12.0, 11.0, 9.0, 10.5], [10.0, 10.0, 10.0, 10.0, 10.0], resamples=2000)
    assert pr["n_pairs"] == 5 and pr["t_ci95_low"] < pr["geomean_ratio"] < pr["t_ci95_high"]
    assert pr["bca_ci95_low"] <= pr["bca_ci95_high"]

    # 2. Zero/non-positive rejection (no silent 0.00 fallback)
    for bad in ([], [0.0, 1.0], [-1.0, 2.0]):
        try:
            summarize_ms(bad)
            raise AssertionError(f"Expected ValueError for {bad}")
        except ValueError:
            pass

    # 3. Report validation catches missing keys and 0.00 cells
    plan = build_execution_plan("all", repeats=30, warmup=1, core=0)
    good_report: Dict[str, object] = {
        "schema_version": 1,
        "standalone_arm64_cross_arch": True,
        "must_not_merge_with_x86_tables": True,
        "status": "DRY_RUN",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "host": detect_host_info(),
        "toolchains": {},
        "plan": plan,
        "results": [
            {
                "suite": "external",
                "app": "jolden_mst",
                "lanes": {
                    "talqor_llvm_sscc": {
                        "summary": summarize_ms([10.0, 11.0, 10.5]),
                        "rss_median_kb": 4096,
                    }
                },
            }
        ],
    }
    assert validate_arm64_report(good_report) == []
    bad_report = json.loads(json.dumps(good_report))
    bad_report["results"][0]["lanes"]["talqor_llvm_sscc"]["summary"]["geomean_ms"] = 0.0
    errs = validate_arm64_report(bad_report)
    assert errs and "non-positive" in errs[0], errs
    md = render_markdown(good_report)
    assert "standalone_arm64_cross_arch=true" in md and "jolden_mst" in md

    print(
        f"[arm64_suite] SELF_TEST_OK "
        f"(ext_apps={len(EXTERNAL_APP_MANIFEST)}, scale_apps={len(SCALE_APP_MANIFEST)}, "
        f"geomean_ok=True, t_crit_df10={tc10:.6f}, zero_cell_gate=PASS)"
    )
    return 0


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Optional ARM64 cross-architecture benchmark runner.")
    p.add_argument("--suite", default="all", choices=("all", "external", "scale", "calibration", "nim_orc"))
    p.add_argument("--repeats", type=int, default=30)
    p.add_argument("--warmup", type=int, default=1)
    p.add_argument("--core", type=int, default=None)
    p.add_argument("--talqor-bin", default=str(REPO_ROOT / "target" / "release" / "talqor"))
    p.add_argument("--clang-bin", default="clang++-18")
    p.add_argument("--cc-bin", default="cc")
    p.add_argument("--nim-bin", default="nim")
    p.add_argument("--rss-wrapper-src", default=str(REPO_ROOT / "bench" / "linux_nim_orc" / "measure_rss_exec.c"))
    p.add_argument("--build-dir", default=str(DEFAULT_BUILD_ROOT))
    p.add_argument("--timeout", type=float, default=300.0)
    p.add_argument("--out-json", default=str(RESULTS_DIR / "arm64_latest.json"))
    p.add_argument("--out-md", default=str(RESULTS_DIR / "arm64_latest.md"))
    p.add_argument("--dry-run", action="store_true")
    p.add_argument("--probe-only", action="store_true")
    p.add_argument("--allow-emulated", action="store_true")
    p.add_argument("--self-test", action="store_true")
    return p.parse_args()


def main() -> int:
    args = parse_args()
    if args.self_test:
        return run_self_test()

    host = detect_host_info()
    toolchains = {
        "talqor": query_tool_version([args.talqor_bin, "--version"]),
        "clangxx": query_tool_version([args.clang_bin, "--version"]),
        "cc": query_tool_version([args.cc_bin, "--version"]),
        "nim": query_tool_version([args.nim_bin, "--version"]),
    }
    plan = build_execution_plan(args.suite, args.repeats, args.warmup, args.core)

    if args.probe_only or args.dry_run:
        report: Dict[str, object] = {
            "schema_version": 1,
            "standalone_arm64_cross_arch": True,
            "must_not_merge_with_x86_tables": True,
            "status": "DRY_RUN" if args.dry_run else "PROBE_ONLY",
            "generated_utc": datetime.now(timezone.utc).isoformat(),
            "host": host,
            "toolchains": toolchains,
            "plan": plan,
            "results": [],
        }
        assert validate_arm64_report(report) == []
        print(json.dumps(report, indent=2))
        return 0

    if not host["is_arm64"] and not args.allow_emulated:
        print(
            f"STATUS: SKIPPED_NOT_ARM64 (machine={host['machine']}, "
            f"system={host['system']}; pass --dry-run, --self-test, or --allow-emulated)"
        )
        return 0

    if toolchains["talqor"] is None or toolchains["clangxx"] is None:
        raise RuntimeError(f"Missing required ARM64 toolchains: {toolchains}")

    build_dir = Path(args.build_dir)
    build_dir.mkdir(parents=True, exist_ok=True)
    rss_wrapper: Optional[Path] = None
    rss_self_test: Dict[str, object] = {}
    if host["system"] == "Linux":
        rss_wrapper, rss_self_test = build_rss_wrapper(
            Path(args.rss_wrapper_src), build_dir, cc=args.cc_bin, core=args.core
        )

    results: List[Dict[str, object]] = []
    suites = list(plan["suites"])  # type: ignore[arg-type]
    if "external" in suites:
        ext_dir = REPO_ROOT / "bench" / "real_app_external"
        for spec in EXTERNAL_APP_MANIFEST:
            name = str(spec["name"])
            params = [str(x) for x in spec["params"]]  # type: ignore[union-attr]
            tq_src = ext_dir / f"{name}.tq"
            cpp_src = ext_dir / f"{name}.cpp"
            if not tq_src.exists() or not cpp_src.exists():
                raise FileNotFoundError(f"Missing external benchmark pair: {tq_src} / {cpp_src}")

            exes: Dict[str, Path] = {}
            counter_exes: Dict[str, Path] = {}
            for lname, kind, flags in DEFAULT_LANES:
                exe = build_dir / f"{name}_{lname}"
                if kind == "cpp":
                    cmd = [args.clang_bin, *flags, str(cpp_src), "-o", str(exe)]
                else:
                    cmd = [args.talqor_bin, "build", str(tq_src), *flags, "-o", str(exe)]
                pr = subprocess.run(cmd, capture_output=True, text=True, timeout=args.timeout)
                if pr.returncode != 0:
                    raise RuntimeError(f"Build failed for {name}/{lname}:\n{pr.stderr}\n{pr.stdout}")
                exes[lname] = exe
                if kind == "talqor":
                    cexe = build_dir / f"{name}_{lname}_counters"
                    ccmd = [args.talqor_bin, "build", str(tq_src), *flags, "--runtime-counters-json", "-o", str(cexe)]
                    cpr = subprocess.run(ccmd, capture_output=True, text=True, timeout=args.timeout)
                    if cpr.returncode != 0:
                        raise RuntimeError(f"Counter build failed for {name}/{lname}:\n{cpr.stderr}")
                    counter_exes[lname] = cexe

            lane_names = [ln for ln, _, _ in DEFAULT_LANES]
            runs: Dict[str, List[Dict[str, object]]] = {ln: [] for ln in lane_names}
            ref_sig: Optional[Tuple[int, Optional[List[int]]]] = None
            for rep in range(args.repeats):
                rot = rep % len(lane_names)
                order = lane_names[rot:] + lane_names[:rot]
                if rep % 2 == 1:
                    order = list(reversed(order))
                for ln in order:
                    res = run_timed_binary(
                        exes[ln],
                        ["1", str(args.warmup), *params],
                        rss_wrapper=rss_wrapper,
                        core=args.core,
                        timeout_sec=args.timeout,
                    )
                    sig = (int(res["checksum"]), res["stats"])  # type: ignore[arg-type]
                    if ref_sig is None:
                        ref_sig = sig
                    elif sig != ref_sig:
                        raise RuntimeError(f"Parity mismatch {name}/{ln} rep={rep}: {sig} != {ref_sig}")
                    runs[ln].append(res)

            # Separate diagnostic counters process (never used to split wall time).
            counters_map: Dict[str, Dict[str, object]] = {}
            for ln, cexe in counter_exes.items():
                cp = subprocess.run(
                    [str(cexe), "1", "0", *params],
                    capture_output=True,
                    text=True,
                    timeout=args.timeout,
                )
                if cp.returncode != 0:
                    raise RuntimeError(f"Counter run failed for {name}/{ln}:\n{cp.stderr}")
                cobj = parse_last_json_object(cp.stderr)
                if cobj is None:
                    raise RuntimeError(f"Missing RUNTIME_COUNTERS_JSON for {name}/{ln}")
                if "sscc" in ln and int(cobj.get("purple_enqueued", -1)) != 0:
                    raise RuntimeError(f"SSCC purple_enqueued != 0 on {name}/{ln}")
                counters_map[ln] = cobj

            totals = {ln: [float(r["total_ms"]) for r in runs[ln]] for ln in lane_names}
            lanes_out: Dict[str, Dict[str, object]] = {}
            for ln in lane_names:
                rss_vals = [int(r["peak_rss_kb"]) for r in runs[ln] if r["peak_rss_kb"] is not None]
                entry: Dict[str, object] = {
                    "summary": summarize_ms(totals[ln]),
                    "rss_median_kb": int(statistics.median(rss_vals)) if rss_vals else None,
                    "samples_total_ms": [round(v, 4) for v in totals[ln]],
                }
                if ln != "talqor_llvm_br_adaptive":
                    entry["vs_br_adaptive"] = paired_ratio_stats(totals[ln], totals["talqor_llvm_br_adaptive"])
                if ln != "cpp_clang_o2_lto":
                    entry["vs_cpp"] = paired_ratio_stats(totals[ln], totals["cpp_clang_o2_lto"])
                if ln in counters_map:
                    entry["counters"] = counters_map[ln]
                lanes_out[ln] = entry

            results.append({
                "suite": "external",
                "app": name,
                "params": spec["params"],
                "checksum": ref_sig[0] if ref_sig else None,
                "stats": ref_sig[1] if ref_sig else None,
                "lanes": lanes_out,
            })

    if "scale" in suites:
        talqor_lanes = [(n, k, fl) for n, k, fl in DEFAULT_LANES if k == "talqor"]
        for spec in SCALE_APP_MANIFEST:
            name = str(spec["name"])
            tq_src = REPO_ROOT / str(spec["rel_tq"])
            if not tq_src.exists():
                raise FileNotFoundError(f"Missing scale benchmark source: {tq_src}")
            params = [str(x) for x in spec["params"]]  # type: ignore[union-attr]
            exes = {}
            counter_exes = {}
            for lname, _kind, flags in talqor_lanes:
                exe = build_dir / f"scale_{name}_{lname}"
                pr = subprocess.run([args.talqor_bin, "build", str(tq_src), *flags, "-o", str(exe)], capture_output=True, text=True, timeout=args.timeout)
                if pr.returncode != 0:
                    raise RuntimeError(f"Build failed for scale/{name}/{lname}:\n{pr.stderr}")
                exes[lname] = exe
                cexe = build_dir / f"scale_{name}_{lname}_counters"
                cpr = subprocess.run([args.talqor_bin, "build", str(tq_src), *flags, "--runtime-counters-json", "-o", str(cexe)], capture_output=True, text=True, timeout=args.timeout)
                if cpr.returncode != 0:
                    raise RuntimeError(f"Counter build failed for scale/{name}/{lname}:\n{cpr.stderr}")
                counter_exes[lname] = cexe
            ln_names = [ln for ln, _, _ in talqor_lanes]
            runs = {ln: [] for ln in ln_names}
            ref_chk = None
            for rep in range(args.repeats):
                rot = rep % len(ln_names)
                order = ln_names[rot:] + ln_names[:rot]
                for ln in order:
                    res = run_timed_binary(exes[ln], ["1", str(args.warmup), *params], rss_wrapper=rss_wrapper, core=args.core, timeout_sec=args.timeout)
                    if ref_chk is None:
                        ref_chk = int(res["checksum"])
                    elif int(res["checksum"]) != ref_chk:
                        raise RuntimeError(f"Scale parity mismatch {name}/{ln} rep={rep}")
                    runs[ln].append(res)
            totals = {ln: [float(r["total_ms"]) for r in runs[ln]] for ln in ln_names}
            lanes_out = {}
            for ln in ln_names:
                rss_vals = [int(r["peak_rss_kb"]) for r in runs[ln] if r["peak_rss_kb"] is not None]
                cp = subprocess.run([str(counter_exes[ln]), "1", "0", *params], capture_output=True, text=True, timeout=args.timeout)
                if cp.returncode != 0:
                    raise RuntimeError(f"Counter run failed for scale/{name}/{ln}:\n{cp.stderr}")
                cobj = parse_last_json_object(cp.stderr)
                if cobj is None:
                    raise RuntimeError(f"Missing counters JSON for scale/{name}/{ln}")
                if "sscc" in ln and int(cobj.get("purple_enqueued", -1)) != 0:
                    raise RuntimeError(f"SSCC purple_enqueued != 0 on scale/{name}/{ln}")
                ent: Dict[str, object] = {
                    "summary": summarize_ms(totals[ln]),
                    "rss_median_kb": int(statistics.median(rss_vals)) if rss_vals else None,
                    "samples_total_ms": [round(v, 4) for v in totals[ln]],
                    "counters": cobj,
                }
                if ln != "talqor_llvm_br_adaptive":
                    ent["vs_br_adaptive"] = paired_ratio_stats(totals[ln], totals["talqor_llvm_br_adaptive"])
                lanes_out[ln] = ent
            results.append({"suite": "scale", "app": name, "params": spec["params"], "checksum": ref_chk, "lanes": lanes_out})

    suite_notes: Dict[str, object] = {}
    if "calibration" in suites:
        cal_dir = REPO_ROOT / "bench" / "cost_model" / "calibration_micros"
        if not cal_dir.exists():
            if args.suite == "calibration":
                raise FileNotFoundError(f"Calibration directory not present: {cal_dir}")
            suite_notes["calibration"] = "SKIPPED_NOT_SPLICED"
        else:
            cal_files = sorted(cal_dir.glob("cal_*.tq"))
            suite_notes["calibration"] = f"FOUND_{len(cal_files)}_KERNELS_USE_FIT_CONSTANTS_PY"

    if "nim_orc" in suites:
        nim_runner = REPO_ROOT / "bench" / "linux_nim_orc" / "run_linux_nim_orc.py"
        if toolchains["nim"] is None or host["system"] != "Linux" or not nim_runner.exists():
            if args.suite == "nim_orc":
                raise RuntimeError("nim_orc suite requires Linux + nim + bench/linux_nim_orc/run_linux_nim_orc.py")
            suite_notes["nim_orc"] = "SKIPPED_NIM_OR_LINUX_UNAVAILABLE"
        else:
            nim_cmd = [
                sys.executable, str(nim_runner),
                "--core", str(args.core if args.core is not None else 0),
                "--repeats", str(args.repeats),
                "--talqor-bin", args.talqor_bin,
                "--output-prefix", "arm64_nim_orc_latest",
            ]
            npr = subprocess.run(nim_cmd, capture_output=True, text=True, timeout=args.timeout * 10)
            if npr.returncode != 0:
                raise RuntimeError(f"ARM64 nim_orc delegation failed:\n{npr.stderr}\n{npr.stdout}")
            suite_notes["nim_orc"] = "COMPLETED_DELEGATED_TO_RUN_LINUX_NIM_ORC"

    report = {
        "schema_version": 1,
        "standalone_arm64_cross_arch": True,
        "must_not_merge_with_x86_tables": True,
        "status": "OK",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "host": host,
        "toolchains": toolchains,
        "rss_wrapper_self_test": rss_self_test,
        "plan": plan,
        "suite_notes": suite_notes,
        "results": results,
    }
    val_errs = validate_arm64_report(report)
    if val_errs:
        raise RuntimeError(f"ARM64 report validation failed: {val_errs}")

    out_json = Path(args.out_json)
    out_md = Path(args.out_md)
    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_md.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    out_md.write_text(render_markdown(report), encoding="utf-8", newline="\n")
    print(f"[arm64_suite] DONE json={out_json} md={out_md}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
