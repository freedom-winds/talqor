#!/usr/bin/env python3
"""Phase 5B Deliverable 4: n>=10 Independent-Process Paired Main-Table Runner.

Produces publication-grade paired alternating multi-process benchmarks with
exact paired Student-t 95% CIs on log-ratios AND 10,000-resample fixed-seed
BCa/percentile bootstrap 95% CIs (reusing `bench/stats_paired_ci.py`), strictly
excluding any `--runtime-counters-json` instrumentation from timed runs.

Covered Windows x64 suites (run independently per core profile `p_core`/`e_core`;
Linux Nim ORC is strictly separate in `bench/linux_nim_orc/`):
  1. `awfy14`: Official AWFY 14/14 comparing upstream C++ (`gcc_o2`, `clang_o2`,
     `clang_o2_lto`), unfolded Strong C++ (`clang_strong_o2`, `clang_strong_o2_lto`
     with `harness_strong.h` anti-folding barriers; 5 macro fall back to `cpp/`),
     same-paradigm native ARC (`cpp_arc` `shared_ptr+weak_ptr`, `rust_arc`
     `Rc<RefCell>+Weak`), and Talqor (`talqor_llvm_sscc`,
     `talqor_llvm_br_adaptive`, `talqor_cranelift_sscc`).
  2. `scale`: All 6 `bench/scale/` workloads comparing same-compiler symmetric
     `D_sscc` vs `H_br_adaptive` (and `I_br_fixed` when enabled).
  3. `real_app`: **In-house application-scale benchmark**
     `bench/real_app/ir_opt_engine.{tq,cpp}` (distinct from external
     `bench/real_app_external/`) comparing `cpp_clang_o2` (`shared_ptr+weak_ptr`),
     `talqor_llvm_br_adaptive`, and `talqor_llvm_sscc` with bit-for-bit
     `CHECKSUM` and 11-column `STATS` parity verification on every process.

Outputs (preserving all positive and negative results honestly):
  - `bench/results_5b/paired_main_tables_latest.json`
  - `bench/results_5b/paired_main_tables_latest.md`
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import importlib.util
import json
import os
import platform
import re
import statistics
import sys
import types
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

BENCH_DIR = Path(__file__).resolve().parent
REPO_ROOT = BENCH_DIR.parent
AWFY_DIR = BENCH_DIR / "awfy"
SCALE_DIR = BENCH_DIR / "scale"
REAL_APP_DIR = BENCH_DIR / "real_app"
DEFAULT_OUT_DIR = BENCH_DIR / "results_5b"
DEFAULT_BUILD_ROOT = BENCH_DIR / "build_5b_paired"

for _p in (str(BENCH_DIR), str(AWFY_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import stats_paired_ci as spci  # noqa: E402


def _import_awfy_modules():
    """Import AWFY helpers without requiring optional `tiktoken`/`matplotlib`."""
    injected = False
    if "tokens" not in sys.modules:
        try:
            import tiktoken  # noqa: F401
        except ModuleNotFoundError:
            stub = types.ModuleType("tokens")
            stub.compute_token_report = None  # type: ignore[attr-defined]
            stub.geomean = None  # type: ignore[attr-defined]
            stub.render_markdown_table = None  # type: ignore[attr-defined]
            sys.modules["tokens"] = stub
            injected = True
    try:
        import run_awfy  # type: ignore[import-not-found]
        import suite as awfy_suite  # type: ignore[import-not-found]
        import win_proc  # type: ignore[import-not-found]
    finally:
        if injected and "tokens" in sys.modules:
            del sys.modules["tokens"]
    return run_awfy, awfy_suite, win_proc


def _load_scale_suite():
    spec = importlib.util.spec_from_file_location("talqor_scale_suite_5b", SCALE_DIR / "suite.py")
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Failed to load {SCALE_DIR / 'suite.py'}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


DEFAULT_RUSTC_BIN = Path.home() / ".cargo" / "bin" / ("rustc.exe" if platform.system() == "Windows" else "rustc")

AWFY_SAMPLE_RE = re.compile(r"^SAMPLE_US=\s*([0-9eE+\-.]+)\s*$")
AWFY_RESULT_RE = re.compile(r"^RESULT\s+(.*)$")
PHASE_RE = re.compile(
    r"^PHASE_US\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s*$"
)
STATS_RE = re.compile(r"^STATS\s+([0-9 ]+)\s*$")
CHECKSUM_RE = re.compile(r"^CHECKSUM\s+([0-9]+)\s*$")
VERIFIED_RE = re.compile(r"^RESULT\b.*\bverified=true\b")

DEFAULT_AWFY_LANES: Tuple[str, ...] = (
    "gcc_o2",
    "clang_o2",
    "clang_o2_lto",
    "clang_strong_o2",
    "clang_strong_o2_lto",
    "cpp_arc",
    "rust_arc",
    "talqor_llvm_sscc",
    "talqor_llvm_br_adaptive",
    "talqor_cranelift_sscc",
)

AWFY_COMPARISONS: Tuple[Tuple[str, str, str], ...] = (
    ("talqor_llvm_sscc", "clang_o2", "Tq LLVM SSCC / Clang -O2 (upstream)"),
    ("talqor_llvm_sscc", "clang_o2_lto", "Tq LLVM SSCC / Clang -flto (upstream)"),
    ("talqor_llvm_sscc", "clang_strong_o2", "Tq LLVM SSCC / Strong C++ -O2"),
    ("talqor_llvm_sscc", "clang_strong_o2_lto", "Tq LLVM SSCC / Strong C++ -flto"),
    ("talqor_llvm_sscc", "cpp_arc", "Tq LLVM SSCC / C++ ARC (shared_ptr+weak)"),
    ("talqor_llvm_sscc", "rust_arc", "Tq LLVM SSCC / Rust ARC (Rc<RefCell>+Weak)"),
    ("talqor_llvm_sscc", "talqor_llvm_br_adaptive", "Tq LLVM SSCC / Tq LLVM BR-adaptive"),
    ("talqor_cranelift_sscc", "clang_o2", "Tq Cranelift SSCC / Clang -O2"),
)

DEFAULT_REAL_APP_POINTS: Tuple[Tuple[int, int, int, int], ...] = (
    (10000, 0, 50, 4),
    (10000, 50, 50, 4),
    (50000, 10, 50, 4),
    (50000, 50, 50, 4),
)

QUICK_REAL_APP_POINTS: Tuple[Tuple[int, int, int, int], ...] = (
    (10000, 0, 50, 4),
    (10000, 50, 50, 4),
)


@dataclass(frozen=True)
class BuiltBinary:
    exe: Path
    cwd: Path
    lane: str
    build_sec: float
    binary_bytes: int
    cmd: Tuple[str, ...]
    thinlto_used: bool = False

    def to_meta(self) -> Dict[str, object]:
        return {
            "exe": str(self.exe),
            "build_sec": round(self.build_sec, 4),
            "binary_bytes": self.binary_bytes,
            "build_cmd": list(self.cmd),
            "thinlto_used": self.thinlto_used,
        }


# ---------------------------------------------------------------------------
# Strict uninstrumented parsers (with parity checks)
# ---------------------------------------------------------------------------

def parse_awfy_process_median_us(stdout: str, expected_samples: int, label: str) -> float:
    samples: List[float] = []
    verified = False
    for raw in stdout.splitlines():
        line = raw.strip()
        m_s = AWFY_SAMPLE_RE.match(line)
        if m_s:
            samples.append(float(m_s.group(1)))
            continue
        m_r = AWFY_RESULT_RE.match(line)
        if m_r:
            fields = dict(kv.split("=", 1) for kv in m_r.group(1).split() if "=" in kv)
            if fields.get("verified") == "true":
                verified = True
    if not verified:
        raise RuntimeError(f"{label} did not report verified=true:\n{stdout}")
    if len(samples) != expected_samples:
        raise RuntimeError(f"{label} emitted {len(samples)} SAMPLE_US lines, expected {expected_samples}")
    return float(statistics.median(samples))


def parse_phase_total_median_us(stdout: str, expected_samples: int, label: str) -> float:
    totals: List[float] = []
    verified = False
    for raw in stdout.splitlines():
        line = raw.strip()
        m_p = PHASE_RE.match(line)
        if m_p:
            totals.append(float(m_p.group(4)))
            continue
        if VERIFIED_RE.match(line):
            verified = True
    if not verified:
        raise RuntimeError(f"{label} did not report verified=true:\n{stdout}")
    if len(totals) != expected_samples:
        raise RuntimeError(f"{label} emitted {len(totals)} PHASE_US lines, expected {expected_samples}")
    return float(statistics.median(totals))


def parse_real_app_sample(
    stdout: str, expected_samples: int, label: str
) -> Tuple[float, int, Tuple[int, ...]]:
    totals: List[float] = []
    checksum: Optional[int] = None
    stats_tuple: Optional[Tuple[int, ...]] = None
    stats_count = 0
    verified = False
    for raw in stdout.splitlines():
        line = raw.strip()
        m_p = PHASE_RE.match(line)
        if m_p:
            totals.append(float(m_p.group(4)))
            continue
        m_st = STATS_RE.match(line)
        if m_st:
            cur = tuple(int(tok) for tok in m_st.group(1).split())
            if stats_tuple is None:
                stats_tuple = cur
            elif cur != stats_tuple:
                raise RuntimeError(f"{label}: non-deterministic STATS {cur} != {stats_tuple}")
            stats_count += 1
            continue
        m_c = CHECKSUM_RE.match(line)
        if m_c:
            checksum = int(m_c.group(1))
            continue
        if VERIFIED_RE.match(line):
            verified = True
    if (
        not verified
        or checksum is None
        or stats_tuple is None
        or len(totals) != expected_samples
        or stats_count != expected_samples
    ):
        raise RuntimeError(f"{label}: malformed real_app output:\n{stdout}")
    return float(statistics.median(totals)), checksum, stats_tuple


# ---------------------------------------------------------------------------
# Builders (isolated under `bench/build_5b_paired/`)
# ---------------------------------------------------------------------------

def _clean_stem(stem: Path) -> None:
    for ext in ("", ".exe", ".obj", ".o", ".pdb", ".ilk", ".lib", ".exp", ".bc", ".ll"):
        cand = Path(f"{stem}{ext}")
        if cand.is_file():
            try:
                cand.unlink()
            except OSError:
                pass


def _run_build(
    cmd: Sequence[str],
    *,
    cwd: Path,
    env: Mapping[str, str],
    label: str,
    win_proc,
    timeout_sec: float,
    retries: int = 1,
) -> float:
    import time as _time

    spci.assert_uninstrumented_cmd(cmd, label=f"build {label}")
    last_exc: Optional[Exception] = None
    for attempt in range(retries + 1):
        try:
            res = win_proc.run_process(
                cmd,
                cwd=cwd,
                env=dict(env),
                timeout_sec=timeout_sec,
                label=label,
                measure_job_rss=False,
            )
            return float(res.elapsed_sec)
        except RuntimeError as exc:
            last_exc = exc
            msg = str(exc)
            # Retry once on transient Windows rustc access-denied (os error 5).
            if attempt < retries and ("os error 5" in msg or "拒绝访问" in msg):
                _time.sleep(1.5)
                continue
            raise
    assert last_exc is not None
    raise last_exc


def _build_awfy_lane(
    *,
    lane: str,
    slug: str,
    build_dir: Path,
    cold_build: bool,
    clang_bin: Path,
    gcc_bin: Path,
    rustc_bin: Path,
    talqor_bin: Path,
    thinlto: bool,
    msvc_env: Mapping[str, str],
    gcc_env: Mapping[str, str],
    win_proc,
    timeout_sec: float,
) -> BuiltBinary:
    exe_ext = ".exe" if platform.system() == "Windows" else ""
    out_dir = build_dir / "awfy14" / lane
    out_dir.mkdir(parents=True, exist_ok=True)
    stem = out_dir / slug
    exe = Path(f"{stem}{exe_ext}")
    if cold_build:
        _clean_stem(stem)

    env: Mapping[str, str] = msvc_env
    lto_used = False
    if lane == "gcc_o2":
        cwd = AWFY_DIR / "cpp"
        src = cwd / f"{slug}.cpp"
        cmd = [str(gcc_bin), "-O2", "-std=c++17", f"-I{cwd}", str(src), "-o", str(exe)]
        env = gcc_env
    elif lane in ("clang_o2", "clang_o2_lto"):
        cwd = AWFY_DIR / "cpp"
        src = cwd / f"{slug}.cpp"
        flags = ["-O2", "-std=c++17"]
        if lane == "clang_o2_lto":
            flags.extend(["-flto", "-fuse-ld=lld"])
            lto_used = True
        cmd = [str(clang_bin), *flags, f"-I{cwd}", str(src), "-o", str(exe)]
    elif lane in ("clang_strong_o2", "clang_strong_o2_lto"):
        strong_src = AWFY_DIR / "cpp_strong" / f"{slug}.cpp"
        if strong_src.is_file():
            cwd = AWFY_DIR / "cpp_strong"
            src = strong_src
        else:
            cwd = AWFY_DIR / "cpp"
            src = cwd / f"{slug}.cpp"
        flags = ["-O2", "-std=c++17"]
        if lane == "clang_strong_o2_lto":
            flags.extend(["-flto", "-fuse-ld=lld"])
            lto_used = True
        cmd = [str(clang_bin), *flags, f"-I{cwd}", str(src), "-o", str(exe)]
    elif lane == "cpp_arc":
        cwd = AWFY_DIR / "cpp_arc"
        src = cwd / f"{slug}.cpp"
        cmd = [str(clang_bin), "-O2", "-flto", "-fuse-ld=lld", "-std=c++17", f"-I{cwd}", str(src), "-o", str(exe)]
        lto_used = True
    elif lane == "rust_arc":
        cwd = AWFY_DIR / "rust_arc"
        src = cwd / f"{slug}.rs"
        cmd = [str(rustc_bin), "--edition=2021", "-C", "opt-level=3", str(src), "-o", str(exe)]
    elif lane in ("talqor_llvm_sscc", "talqor_llvm_br_adaptive"):
        cwd = AWFY_DIR / "talqor"
        src = cwd / f"{slug}.tq"
        cc = "sscc" if lane == "talqor_llvm_sscc" else "br-adaptive"
        cmd = [str(talqor_bin), "build", str(src), "-O2", "--backend=llvm", "--llvm-opt=O2"]
        if thinlto:
            cmd.append("--thinlto")
            lto_used = True
        cmd.extend([f"--cycle-collector={cc}", "-o", str(stem)])
    elif lane == "talqor_cranelift_sscc":
        cwd = AWFY_DIR / "talqor"
        src = cwd / f"{slug}.tq"
        cmd = [
            str(talqor_bin), "build", str(src), "-O2", "--backend=cranelift",
            "--cycle-collector=sscc", "-o", str(stem),
        ]
    else:
        raise ValueError(f"Unsupported AWFY lane: {lane}")

    if not exe.is_file() or cold_build:
        build_sec = _run_build(cmd, cwd=cwd, env=env, label=f"Build {lane}/{slug}", win_proc=win_proc, timeout_sec=timeout_sec)
    else:
        build_sec = 0.0
    return BuiltBinary(
        exe=exe,
        cwd=cwd,
        lane=lane,
        build_sec=build_sec,
        binary_bytes=exe.stat().st_size if exe.is_file() else 0,
        cmd=tuple(cmd),
        thinlto_used=lto_used,
    )


def _build_scale_lane(
    *,
    cfg: str,
    slug: str,
    build_dir: Path,
    cold_build: bool,
    talqor_bin: Path,
    thinlto: bool,
    msvc_env: Mapping[str, str],
    win_proc,
    timeout_sec: float,
) -> BuiltBinary:
    cc_map = {"D_sscc": "sscc", "H_br_adaptive": "br-adaptive", "I_br_fixed": "br-fixed"}
    if cfg not in cc_map:
        raise ValueError(f"Unsupported scale config: {cfg}")
    exe_ext = ".exe" if platform.system() == "Windows" else ""
    out_dir = build_dir / "scale" / cfg
    out_dir.mkdir(parents=True, exist_ok=True)
    stem = out_dir / slug
    exe = Path(f"{stem}{exe_ext}")
    if cold_build:
        _clean_stem(stem)
    cwd = SCALE_DIR / "talqor"
    src = cwd / f"{slug}.tq"
    cmd = [str(talqor_bin), "build", str(src), "-O2", "--backend=llvm", "--llvm-opt=O2"]
    if thinlto:
        cmd.append("--thinlto")
    cmd.extend([f"--cycle-collector={cc_map[cfg]}", "-o", str(stem)])
    if not exe.is_file() or cold_build:
        build_sec = _run_build(cmd, cwd=cwd, env=msvc_env, label=f"Build scale {cfg}/{slug}", win_proc=win_proc, timeout_sec=timeout_sec)
    else:
        build_sec = 0.0
    return BuiltBinary(
        exe=exe,
        cwd=cwd,
        lane=cfg,
        build_sec=build_sec,
        binary_bytes=exe.stat().st_size if exe.is_file() else 0,
        cmd=tuple(cmd),
        thinlto_used=thinlto,
    )


def _build_real_app_lane(
    *,
    lane: str,
    build_dir: Path,
    cold_build: bool,
    clang_bin: Path,
    talqor_bin: Path,
    thinlto: bool,
    msvc_env: Mapping[str, str],
    win_proc,
    timeout_sec: float,
) -> BuiltBinary:
    exe_ext = ".exe" if platform.system() == "Windows" else ""
    out_dir = build_dir / "real_app"
    out_dir.mkdir(parents=True, exist_ok=True)
    stem = out_dir / f"ir_opt_{lane}"
    exe = Path(f"{stem}{exe_ext}")
    if cold_build:
        _clean_stem(stem)
    lto_used = False
    if lane == "cpp_clang_o2":
        src = REAL_APP_DIR / "ir_opt_engine.cpp"
        cmd = [str(clang_bin), "-O2", "-std=c++17", "-Wall", "-Wextra", "-Werror", str(src), "-o", str(exe)]
    elif lane in ("talqor_llvm_br_adaptive", "talqor_llvm_sscc"):
        src = REAL_APP_DIR / "ir_opt_engine.tq"
        cc = "sscc" if lane == "talqor_llvm_sscc" else "br-adaptive"
        cmd = [str(talqor_bin), "build", str(src), "-O2", "--backend=llvm", "--llvm-opt=O2"]
        if thinlto:
            cmd.append("--thinlto")
            lto_used = True
        cmd.extend([f"--cycle-collector={cc}", "-o", str(stem)])
    else:
        raise ValueError(f"Unsupported real_app lane: {lane}")
    if not exe.is_file() or cold_build:
        build_sec = _run_build(cmd, cwd=REAL_APP_DIR, env=msvc_env, label=f"Build real_app {lane}", win_proc=win_proc, timeout_sec=timeout_sec)
    else:
        build_sec = 0.0
    return BuiltBinary(
        exe=exe,
        cwd=REAL_APP_DIR,
        lane=lane,
        build_sec=build_sec,
        binary_bytes=exe.stat().st_size if exe.is_file() else 0,
        cmd=tuple(cmd),
        thinlto_used=lto_used,
    )


# ---------------------------------------------------------------------------
# Helpers for comparisons, points, and Markdown rendering
# ---------------------------------------------------------------------------

def _parse_real_app_points(raw: str) -> List[Tuple[int, int, int, int]]:
    pts: List[Tuple[int, int, int, int]] = []
    for tok in raw.split(","):
        s = tok.strip()
        if not s:
            continue
        parts = s.split(":")
        if len(parts) != 4:
            raise ValueError(f"Invalid --real-app-points entry {s!r}; expected N:rho:survival:epochs")
        pts.append((int(parts[0]), int(parts[1]), int(parts[2]), int(parts[3])))
    return pts


def _summarize_comparisons(
    values_by_lane: Mapping[str, Sequence[float]],
    pairs_spec: Sequence[Tuple[str, str, str]],
    *,
    n_pairs_min: int,
    allow_underpowered: bool,
    resamples: int,
    seed: int,
) -> Dict[str, Dict[str, object]]:
    out: Dict[str, Dict[str, object]] = {}
    for idx, (cand, base, desc) in enumerate(pairs_spec):
        if cand not in values_by_lane or base not in values_by_lane:
            continue
        key = f"{cand}__vs__{base}"
        summary = spci.summarize_paired_comparison(
            values_by_lane[base],
            values_by_lane[cand],
            baseline_name=base,
            candidate_name=cand,
            unit="us",
            resamples=resamples,
            seed=seed + idx * 17,
            min_pairs=n_pairs_min,
            allow_underpowered=allow_underpowered,
        )
        summary["label"] = desc
        out[key] = summary
    return out


def _render_ci_cell(comp: Optional[Mapping[str, object]]) -> str:
    if not comp:
        return "—"
    r = comp["paired_ratio_cand_over_base"]
    lo, hi = r["ci95_bootstrap_bca"]
    return f"{float(r['geomean']):.3f}x [{float(lo):.3f}, {float(hi):.3f}]"


def _render_suite_ci_cell(suite_agg: Optional[Mapping[str, object]]) -> str:
    if not suite_agg:
        return "—"
    r = suite_agg["ratio_cand_over_base"]
    lo, hi = r["ci95_within_bench_bootstrap_pct"]
    return f"**{float(r['geomean']):.3f}x [{float(lo):.3f}, {float(hi):.3f}]**"


def render_markdown(report: Mapping[str, object]) -> str:
    meta = report["meta"]
    lines: List[str] = [
        "# Phase 5B Deliverable 4 — Paired Multi-Process Main Tables (`n >= 10`, 95% CI)",
        "",
        f"- **Generated (UTC)**: `{meta['generated_utc']}`",
        f"- **Protocol**: `n_pairs={meta['n_pairs']}` independent OS processes per `(benchmark, lane)`, schedule=`{meta['schedule_order']}`, strictly uninstrumented (`instrumented=false`), bootstrap=`{meta['bootstrap_resamples']}` resamples (seed `{meta['bootstrap_seed']}`, BCa + percentile + paired log-t 95% CI).",
        f"- **Excluded retracted claims**: {', '.join(f'`{c}`' for c in meta['retracted_claims_excluded'])}",
        f"- **`ir_opt_engine` provenance**: {meta['ir_opt_engine_provenance']}",
        "- **Cross-platform separation**: Windows x64 only; Linux Nim ORC is reported strictly separately in `bench/linux_nim_orc/`.",
        "",
    ]

    for pname, pdata in report.get("profiles", {}).items():
        lines.append(f"## Core Profile: `{pname}`")
        lines.append("")

        if "awfy14" in pdata:
            aw = pdata["awfy14"]
            aff = aw["cpu_affinity_summary"]
            lines.append(
                f"### 1. AWFY 14/14 (`cpu={aff.get('cpu_index')}`, `sib_idle_ok={aff.get('all_sibling_idle_ok')}`, `n={meta['n_pairs']}` paired processes)"
            )
            lines.append("")
            comp_keys = [
                ("talqor_llvm_sscc__vs__clang_o2", "SSCC / Clang `-O2`"),
                ("talqor_llvm_sscc__vs__clang_strong_o2_lto", "SSCC / Strong `-flto`"),
                ("talqor_llvm_sscc__vs__cpp_arc", "SSCC / `cpp_arc`"),
                ("talqor_llvm_sscc__vs__rust_arc", "SSCC / `rust_arc`"),
                ("talqor_llvm_sscc__vs__talqor_llvm_br_adaptive", "SSCC / `br-adaptive`"),
            ]
            hdr = ["| Benchmark", "Tier"] + [lbl for _, lbl in comp_keys]
            aln = ["|---", "---"] + ["---:" for _ in comp_keys]
            lines.append(" | ".join(hdr) + " |")
            lines.append(" | ".join(aln) + " |")
            for row in aw["benchmarks"]:
                cells = [f"| {row['benchmark']}", row["tier"]]
                for ck, _ in comp_keys:
                    cells.append(_render_ci_cell(row["comparisons"].get(ck)))
                lines.append(" | ".join(cells) + " |")
            for subset_key, subset_lbl in (("all14", "**Geomean (14)**"), ("micro9", "**Geomean (micro 9)**"), ("macro5", "**Geomean (macro 5)**")):
                sub = aw["suite_geomeans"].get(subset_key, {})
                if not sub:
                    continue
                cells = [f"| {subset_lbl}", "—"]
                for ck, _ in comp_keys:
                    cells.append(_render_suite_ci_cell(sub.get(ck)))
                lines.append(" | ".join(cells) + " |")
            lines.append("")

        if "scale" in pdata:
            sc = pdata["scale"]
            lines.append(f"### 2. Scale Suite (`bench/scale/`, `n={meta['n_pairs']}` paired processes, D vs H/I)")
            lines.append("")
            lines.append("| Benchmark | N | `D_sscc` Median (ms) | `H_br_adaptive` Median (ms) | `D / H` [95% BCa CI] | `D / I` [95% BCa CI] | `sib_idle_ok` |")
            lines.append("|---|---:|---:|---:|---:|---:|---|")
            for row in sc["benchmarks"]:
                d_med = row["lane_summaries"]["D_sscc"]["median"] / 1000.0
                h_med = row["lane_summaries"]["H_br_adaptive"]["median"] / 1000.0 if "H_br_adaptive" in row["lane_summaries"] else float("nan")
                dh = _render_ci_cell(row["comparisons"].get("D_sscc__vs__H_br_adaptive"))
                di = _render_ci_cell(row["comparisons"].get("D_sscc__vs__I_br_fixed"))
                sib = row["cpu_affinity"].get("sibling_idle_ok_combined")
                lines.append(f"| {row['benchmark']} | {row['n']:,} | {d_med:,.2f} | {h_med:,.2f} | {dh} | {di} | `{sib}` |")
            lines.append("")

        if "real_app" in pdata:
            ra = pdata["real_app"]
            lines.append(f"### 3. In-House Application-Scale Benchmark (`ir_opt_engine`, `parity_ok={ra['parity_ok']}`, `n={meta['n_pairs']}` paired processes)")
            lines.append("")
            lines.append("| Point `(N, rho, surv, ep)` | C++17 `shared_ptr` (ms) | `br-adaptive` (ms) | `sscc` (ms) | `sscc / br-adaptive` [95% BCa CI] | `sscc / C++17` [95% BCa CI] |")
            lines.append("|---|---:|---:|---:|---:|---:|")
            for row in ra["points"]:
                pt = f"({row['n']:,}, {row['rho_write_pct']}, {row['survival_pct']}, {row['epochs']})"
                c_ms = row["lane_summaries"]["cpp_clang_o2"]["median"] / 1000.0 if "cpp_clang_o2" in row["lane_summaries"] else float("nan")
                b_ms = row["lane_summaries"]["talqor_llvm_br_adaptive"]["median"] / 1000.0 if "talqor_llvm_br_adaptive" in row["lane_summaries"] else float("nan")
                s_ms = row["lane_summaries"]["talqor_llvm_sscc"]["median"] / 1000.0 if "talqor_llvm_sscc" in row["lane_summaries"] else float("nan")
                sb = _render_ci_cell(row["comparisons"].get("talqor_llvm_sscc__vs__talqor_llvm_br_adaptive"))
                sc_ci = _render_ci_cell(row["comparisons"].get("talqor_llvm_sscc__vs__cpp_clang_o2"))
                lines.append(f"| `{pt}` | {c_ms:,.2f} | {b_ms:,.2f} | {s_ms:,.2f} | {sb} | {sc_ci} |")
            lines.append("")

    return "\n".join(lines).rstrip("\n") + "\n"


# ---------------------------------------------------------------------------
# Self-test (zero CPU load, pure analytical verification)
# ---------------------------------------------------------------------------

def run_self_test() -> int:
    # 1. Verify schedule & uninstrumented parsers.
    sample_awfy = "SAMPLE_US=10.5\nSAMPLE_US=10.0\nSAMPLE_US=11.0\nRESULT benchmark=Queens verified=true\n"
    assert parse_awfy_process_median_us(sample_awfy, 3, "t") == 10.5
    sample_ra = (
        "PHASE_US 100.0 200.0 50.0 350.0\n"
        "STATS 10 20 30\n"
        "PHASE_US 110.0 210.0 40.0 360.0\n"
        "STATS 10 20 30\n"
        "CHECKSUM 123456\n"
        "RESULT verified=true\n"
    )
    med, chk, st = parse_real_app_sample(sample_ra, 2, "ra")
    assert med == 355.0 and chk == 123456 and st == (10, 20, 30)
    # 2. Verify point parser.
    assert _parse_real_app_points("10000:0:50:4,50000:50:50:4") == [(10000, 0, 50, 4), (50000, 50, 50, 4)]
    # 3. Verify paired summary & Markdown rendering on synthetic n=10 data (both faster and slower).
    vals = {
        "clang_o2": [100.0 + i for i in range(10)],
        "clang_strong_o2_lto": [80.0 + i for i in range(10)],
        "cpp_arc": [220.0 + i for i in range(10)],
        "rust_arc": [150.0 + i for i in range(10)],
        "talqor_llvm_sscc": [175.0 + i for i in range(10)],
        "talqor_llvm_br_adaptive": [190.0 + i for i in range(10)],
    }
    comps = _summarize_comparisons(
        vals, AWFY_COMPARISONS, n_pairs_min=10, allow_underpowered=False, resamples=1000, seed=7
    )
    assert comps["talqor_llvm_sscc__vs__clang_o2"]["paired_ratio_cand_over_base"]["geomean"] > 1.5
    assert comps["talqor_llvm_sscc__vs__cpp_arc"]["paired_ratio_cand_over_base"]["geomean"] < 1.0
    fake_report = {
        "meta": {
            "generated_utc": "2026-12-20T00:00:00Z",
            "n_pairs": 10,
            "schedule_order": "counterbalanced",
            "bootstrap_resamples": 1000,
            "bootstrap_seed": 7,
            "retracted_claims_excluded": ["Strong -flto 0.39x", "Phase 3D 0.83x", "DFVS-to-runtime-cost leap"],
            "ir_opt_engine_provenance": "in-house application-scale benchmark",
        },
        "profiles": {
            "e_core": {
                "awfy14": {
                    "cpu_affinity_summary": {"cpu_index": 18, "all_sibling_idle_ok": True},
                    "benchmarks": [{"benchmark": "Queens", "tier": "micro", "comparisons": comps}],
                    "suite_geomeans": {
                        "all14": {
                            k: spci.aggregate_suite_geomean_paired(
                                {"Queens": (vals[c["baseline_name"]], vals[c["candidate_name"]])},
                                resamples=500,
                                seed=11,
                            )
                            for k, c in comps.items()
                        }
                    },
                }
            }
        },
    }
    md = render_markdown(fake_report)
    assert "SSCC / `cpp_arc`" in md and "in-house application-scale benchmark" in md
    print("run_5b_paired_main_tables self-test: PASS")
    return 0


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Phase 5B n>=10 paired alternating main-table runner.")
    p.add_argument("--suites", default="awfy14,scale,real_app", help="Comma-separated suites: awfy14,scale,real_app.")
    p.add_argument("--n-pairs", type=int, default=10, help="Independent OS processes per (benchmark, lane) (default: 10).")
    p.add_argument("--allow-underpowered", action="store_true", help="Allow n_pairs < 10 for smoke tests only.")
    p.add_argument("--schedule-order", choices=("counterbalanced", "fixed"), default="counterbalanced")
    p.add_argument("--in-process-samples", type=int, default=1, help="In-process episodes collapsed to process median (default: 1; n_pairs>=10 independent OS processes).")
    p.add_argument("--warmup", type=int, default=1, help="In-process warmup iterations per process (default: 1).")
    p.add_argument("--core-profile", choices=("p_core", "e_core", "both"), default="e_core")
    p.add_argument("--build-workers", type=int, default=4, help="Parallel workers for un-timed build phase only (default: 4).")
    p.add_argument("--p-core", default="auto")
    p.add_argument("--e-core", default="18")
    p.add_argument("--max-sibling-util", type=float, default=5.0)
    p.add_argument("--awfy-lanes", default=",".join(DEFAULT_AWFY_LANES))
    p.add_argument("--awfy-benchmarks", default="", help="Optional comma-separated AWFY subset.")
    p.add_argument("--scale-tier", choices=("quick", "full"), default="quick")
    p.add_argument("--scale-include-i-on-full", action="store_true", help="Include I_br_fixed even on scale-tier=full.")
    p.add_argument("--scale-benchmarks", default="")
    p.add_argument("--real-app-points", default="", help="Override N:rho:survival:epochs CSV list.")
    p.add_argument("--bootstrap-resamples", type=int, default=spci.DEFAULT_BOOTSTRAP_RESAMPLES)
    p.add_argument("--bootstrap-seed", type=int, default=spci.DEFAULT_BOOTSTRAP_SEED)
    p.add_argument("--warm-build", action="store_true")
    p.add_argument("--no-lto", action="store_true")
    p.add_argument("--timeout", type=float, default=600.0)
    p.add_argument("--build-dir", default=str(DEFAULT_BUILD_ROOT))
    p.add_argument("--out-dir", default=str(DEFAULT_OUT_DIR))
    p.add_argument("--dry-run", action="store_true")
    p.add_argument("--self-test", action="store_true")
    return p.parse_args()


def main() -> int:
    args = parse_args()
    if args.self_test:
        return run_self_test()

    if args.n_pairs < spci.DEFAULT_MIN_PAIRS and not args.allow_underpowered:
        raise ValueError(
            f"--n-pairs={args.n_pairs} < {spci.DEFAULT_MIN_PAIRS}; pass --allow-underpowered only for smoke tests"
        )

    run_awfy, awfy_suite, win_proc = _import_awfy_modules()
    scale_suite = _load_scale_suite()

    suites = [s.strip() for s in args.suites.split(",") if s.strip()]
    awfy_lanes = [l.strip() for l in args.awfy_lanes.split(",") if l.strip()]
    awfy_specs = awfy_suite.select_suite("all14", args.awfy_benchmarks)
    scale_specs = scale_suite.select_scale_suite(args.scale_benchmarks)
    scale_cfgs = ["D_sscc", "H_br_adaptive"]
    if args.scale_tier == "quick" or args.scale_include_i_on_full:
        scale_cfgs.append("I_br_fixed")
    ra_points = (
        _parse_real_app_points(args.real_app_points)
        if args.real_app_points.strip()
        else list(QUICK_REAL_APP_POINTS if args.scale_tier == "quick" else DEFAULT_REAL_APP_POINTS)
    )
    ra_lanes = ["cpp_clang_o2", "talqor_llvm_br_adaptive", "talqor_llvm_sscc"]
    profiles = ["p_core", "e_core"] if args.core_profile == "both" else [args.core_profile]

    if args.dry_run:
        print(f"[dry-run] n_pairs={args.n_pairs} in_proc={args.in_process_samples} warmup={args.warmup} build_workers={args.build_workers} order={args.schedule_order} profiles={profiles} suites={suites}")
        print(f"[dry-run] awfy14 ({len(awfy_specs)} benches x {len(awfy_lanes)} lanes): {awfy_lanes}")
        print(f"[dry-run] scale tier={args.scale_tier} ({len(scale_specs)} benches x {len(scale_cfgs)} cfgs): {scale_cfgs}")
        print(f"[dry-run] real_app (in-house, {len(ra_points)} pts x {len(ra_lanes)} lanes): pts={ra_points}")
        print(f"[dry-run] out_dir={args.out_dir} build_dir={args.build_dir}")
        return 0

    build_dir = Path(args.build_dir).resolve()
    out_dir = Path(args.out_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    cold_build = not args.warm_build

    msvc_env = run_awfy.load_msvc_llvm_env(run_awfy.DEFAULT_VCVARS, run_awfy.DEFAULT_LLVM_BIN_DIR)
    gcc_bin = run_awfy.resolve_binary("", run_awfy.DEFAULT_GCC_BIN, "g++")
    gcc_env = run_awfy.prepend_dir_to_env(os.environ, gcc_bin.parent)
    awfy_run_env = run_awfy.prepend_dir_to_env(msvc_env, gcc_bin.parent)
    clang_bin = run_awfy.resolve_binary("", run_awfy.DEFAULT_CLANG_BIN, "clang++")
    # Never `.resolve()` rustc.exe: on Windows it resolves/proxies to rustup.exe!
    rustc_bin = DEFAULT_RUSTC_BIN
    if not rustc_bin.is_file():
        raise RuntimeError(f"rustc not found at {rustc_bin}")
    talqor_bin = run_awfy.resolve_binary("", run_awfy.DEFAULT_TALQOR_BIN, "talqor")
    has_lto, _ = run_awfy.has_thinlto_runtime(talqor_bin)
    thinlto = (not args.no_lto) and has_lto

    compile_meta: Dict[str, Dict[str, object]] = {"awfy14": {}, "scale": {}, "real_app": {}}
    awfy_bins: Dict[Tuple[str, str], BuiltBinary] = {}
    scale_bins: Dict[Tuple[str, str], BuiltBinary] = {}
    ra_bins: Dict[str, BuiltBinary] = {}

    # Un-timed build phase (parallelized across `build_workers` disjoint dirs).
    workers = max(1, int(args.build_workers))
    if "awfy14" in suites:
        print(f"[5B-4] Building AWFY ({len(awfy_specs)} benches x {len(awfy_lanes)} lanes, workers={workers}, thinlto={thinlto}, cold={cold_build})...")
        tasks = [(spec.slug, lane) for spec in awfy_specs for lane in awfy_lanes]
        with ThreadPoolExecutor(max_workers=workers) as pool:
            futs = {
                pool.submit(
                    _build_awfy_lane,
                    lane=lane, slug=slug, build_dir=build_dir, cold_build=cold_build,
                    clang_bin=clang_bin, gcc_bin=gcc_bin, rustc_bin=rustc_bin, talqor_bin=talqor_bin,
                    thinlto=thinlto, msvc_env=msvc_env, gcc_env=gcc_env, win_proc=win_proc, timeout_sec=240.0,
                ): (slug, lane)
                for slug, lane in tasks
            }
            for fut in as_completed(futs):
                slug, lane = futs[fut]
                b = fut.result()
                awfy_bins[(slug, lane)] = b
                compile_meta["awfy14"].setdefault(lane, {})[slug] = b.to_meta()  # type: ignore[union-attr]

    if "scale" in suites:
        print(f"[5B-4] Building scale ({len(scale_specs)} benches x {len(scale_cfgs)} cfgs, workers={workers}, thinlto={thinlto}, cold={cold_build})...")
        tasks = [(spec.slug, cfg) for spec in scale_specs for cfg in scale_cfgs]
        with ThreadPoolExecutor(max_workers=workers) as pool:
            futs = {
                pool.submit(
                    _build_scale_lane,
                    cfg=cfg, slug=slug, build_dir=build_dir, cold_build=cold_build,
                    talqor_bin=talqor_bin, thinlto=thinlto, msvc_env=msvc_env, win_proc=win_proc, timeout_sec=240.0,
                ): (slug, cfg)
                for slug, cfg in tasks
            }
            for fut in as_completed(futs):
                slug, cfg = futs[fut]
                b = fut.result()
                scale_bins[(slug, cfg)] = b
                compile_meta["scale"].setdefault(cfg, {})[slug] = b.to_meta()  # type: ignore[union-attr]

    if "real_app" in suites:
        print(f"[5B-4] Building in-house real_app ({len(ra_lanes)} lanes, workers={workers}, thinlto={thinlto}, cold={cold_build})...")
        with ThreadPoolExecutor(max_workers=workers) as pool:
            futs = {
                pool.submit(
                    _build_real_app_lane,
                    lane=lane, build_dir=build_dir, cold_build=cold_build,
                    clang_bin=clang_bin, talqor_bin=talqor_bin, thinlto=thinlto,
                    msvc_env=msvc_env, win_proc=win_proc, timeout_sec=240.0,
                ): lane
                for lane in ra_lanes
            }
            for fut in as_completed(futs):
                lane = futs[fut]
                b = fut.result()
                ra_bins[lane] = b
                compile_meta["real_app"][lane] = b.to_meta()

    selections = run_awfy.resolve_profile_selections(
        args.core_profile, "auto", args.p_core, args.e_core, args.max_sibling_util
    )
    profiles_out: Dict[str, Dict[str, object]] = {}
    all_ra_parity_ok = True

    for sel in selections:
        pname = sel.profile
        exp_cpu = sel.cpu_index
        pdata: Dict[str, object] = {}

        if "awfy14" in suites:
            print(f"\n[5B-4] Running AWFY paired ({pname}, cpu={exp_cpu}, n={args.n_pairs})...")
            bench_rows: List[Dict[str, object]] = []
            subset_pairs: Dict[str, Dict[str, Dict[str, Tuple[List[float], List[float]]]]] = {
                "all14": {}, "micro9": {}, "macro5": {},
            }
            sib_ok_all = True
            for idx, spec in enumerate(awfy_specs, start=1):
                cfgs = {
                    lane: [
                        str(awfy_bins[(spec.slug, lane)].exe),
                        str(args.in_process_samples),
                        str(args.warmup),
                        str(spec.default_batch),
                        str(spec.inner_param),
                    ]
                    for lane in awfy_lanes
                }
                res = spci.run_paired_alternating(
                    cfgs,
                    cwd=AWFY_DIR / "cpp",
                    parse_value=lambda out, _err, lbl: parse_awfy_process_median_us(out, args.in_process_samples, lbl),
                    n_pairs=args.n_pairs,
                    order=args.schedule_order,
                    unit="us",
                    env=awfy_run_env,
                    timeout_sec=args.timeout,
                    core_profile=pname,
                    explicit_cpu=exp_cpu,
                    max_sibling_util_pct=args.max_sibling_util,
                    allow_underpowered=args.allow_underpowered,
                    label_prefix=f"awfy/{pname}/{spec.slug}",
                )
                sib_ok_all = sib_ok_all and (res["cpu_affinity"].get("sibling_idle_ok_combined") is not False)
                vals = res["values_by_config"]
                comps = _summarize_comparisons(
                    vals, AWFY_COMPARISONS, n_pairs_min=spci.DEFAULT_MIN_PAIRS,
                    allow_underpowered=args.allow_underpowered,
                    resamples=args.bootstrap_resamples, seed=args.bootstrap_seed + idx * 101,
                )
                for ckey, cdict in comps.items():
                    pair = (vals[cdict["baseline_name"]], vals[cdict["candidate_name"]])
                    subset_pairs["all14"].setdefault(ckey, {})[spec.name] = pair
                    if spec.tier == "micro":
                        subset_pairs["micro9"].setdefault(ckey, {})[spec.name] = pair
                    else:
                        subset_pairs["macro5"].setdefault(ckey, {})[spec.name] = pair
                print(f"  [{idx}/{len(awfy_specs)}] {spec.name}: SSCC/Clang={_render_ci_cell(comps.get('talqor_llvm_sscc__vs__clang_o2'))}")
                bench_rows.append({
                    "benchmark": spec.name,
                    "slug": spec.slug,
                    "tier": spec.tier,
                    "cpp_strong_source": "cpp_strong" if (AWFY_DIR / "cpp_strong" / f"{spec.slug}.cpp").is_file() else "cpp_fallback",
                    "cpu_affinity": res["cpu_affinity"],
                    "all_affinity_verified": res["all_affinity_verified"],
                    "lane_summaries": {lk: spci.describe_samples(lv) for lk, lv in vals.items()},
                    "peak_rss_bytes_by_lane": res["peak_rss_bytes_by_config"],
                    "comparisons": comps,
                    "slots": res["slots"],
                })
            suite_gms: Dict[str, Dict[str, object]] = {}
            for sname, smap in subset_pairs.items():
                if not smap:
                    continue
                suite_gms[sname] = {
                    ckey: spci.aggregate_suite_geomean_paired(
                        pmap, resamples=args.bootstrap_resamples, seed=args.bootstrap_seed + 9000 + i
                    )
                    for i, (ckey, pmap) in enumerate(smap.items())
                }
            pdata["awfy14"] = {
                "instrumented": False,
                "cpu_affinity_summary": {"profile": pname, "cpu_index": exp_cpu, "all_sibling_idle_ok": sib_ok_all},
                "benchmarks": bench_rows,
                "suite_geomeans": suite_gms,
            }

        if "scale" in suites:
            print(f"\n[5B-4] Running scale paired ({pname}, cpu={exp_cpu}, tier={args.scale_tier}, n={args.n_pairs})...")
            sc_rows: List[Dict[str, object]] = []
            sc_pair_map: Dict[str, Dict[str, Tuple[List[float], List[float]]]] = {}
            sc_comps_spec = (
                ("D_sscc", "H_br_adaptive", "D_sscc / H_br_adaptive"),
                ("D_sscc", "I_br_fixed", "D_sscc / I_br_fixed"),
            )
            for idx, spec in enumerate(scale_specs, start=1):
                n_val = spec.quick_ns[-1] if args.scale_tier == "quick" else spec.default_ns[-1]
                cfgs = {
                    cfg: [
                        str(scale_bins[(spec.slug, cfg)].exe),
                        str(args.in_process_samples),
                        str(args.warmup),
                        str(n_val),
                        str(spec.default_extra),
                    ]
                    for cfg in scale_cfgs
                }
                res = spci.run_paired_alternating(
                    cfgs,
                    cwd=SCALE_DIR / "talqor",
                    parse_value=lambda out, _err, lbl: parse_phase_total_median_us(out, args.in_process_samples, lbl),
                    n_pairs=args.n_pairs,
                    order=args.schedule_order,
                    unit="us",
                    env=msvc_env,
                    timeout_sec=args.timeout,
                    core_profile=pname,
                    explicit_cpu=exp_cpu,
                    max_sibling_util_pct=args.max_sibling_util,
                    allow_underpowered=args.allow_underpowered,
                    label_prefix=f"scale/{pname}/{spec.slug}",
                )
                vals = res["values_by_config"]
                comps = _summarize_comparisons(
                    vals, sc_comps_spec, n_pairs_min=spci.DEFAULT_MIN_PAIRS,
                    allow_underpowered=args.allow_underpowered,
                    resamples=args.bootstrap_resamples, seed=args.bootstrap_seed + 3000 + idx * 101,
                )
                for ckey, cdict in comps.items():
                    sc_pair_map.setdefault(ckey, {})[f"{spec.name}@{n_val}"] = (
                        vals[cdict["baseline_name"]], vals[cdict["candidate_name"]]
                    )
                print(f"  [{idx}/{len(scale_specs)}] {spec.name} N={n_val:,}: D/H={_render_ci_cell(comps.get('D_sscc__vs__H_br_adaptive'))}")
                sc_rows.append({
                    "benchmark": spec.name,
                    "slug": spec.slug,
                    "category": spec.category,
                    "n": n_val,
                    "extra": spec.default_extra,
                    "cpu_affinity": res["cpu_affinity"],
                    "all_affinity_verified": res["all_affinity_verified"],
                    "lane_summaries": {lk: spci.describe_samples(lv) for lk, lv in vals.items()},
                    "peak_rss_bytes_by_lane": res["peak_rss_bytes_by_config"],
                    "comparisons": comps,
                    "slots": res["slots"],
                })
            pdata["scale"] = {
                "instrumented": False,
                "tier": args.scale_tier,
                "benchmarks": sc_rows,
                "suite_geomeans": {
                    ckey: spci.aggregate_suite_geomean_paired(
                        pmap, resamples=args.bootstrap_resamples, seed=args.bootstrap_seed + 9500 + i
                    )
                    for i, (ckey, pmap) in enumerate(sc_pair_map.items())
                },
            }

        if "real_app" in suites:
            print(f"\n[5B-4] Running in-house real_app paired ({pname}, cpu={exp_cpu}, n={args.n_pairs})...")
            ra_rows: List[Dict[str, object]] = []
            ra_comps_spec = (
                ("talqor_llvm_sscc", "talqor_llvm_br_adaptive", "sscc / br-adaptive"),
                ("talqor_llvm_sscc", "cpp_clang_o2", "sscc / C++17 shared_ptr+weak_ptr"),
            )
            for idx, (n_val, rho, surv, ep) in enumerate(ra_points, start=1):
                obs_meta: Dict[str, List[Tuple[int, Tuple[int, ...]]]] = {ln: [] for ln in ra_lanes}

                def _make_ra_parser(lane_id: str):
                    def _parse(out: str, _err: str, lbl: str) -> float:
                        t_us, chk, st = parse_real_app_sample(out, args.in_process_samples, lbl)
                        obs_meta[lane_id].append((chk, st))
                        return t_us
                    return _parse

                cfgs = {
                    ln: [
                        str(ra_bins[ln].exe), str(args.in_process_samples), str(args.warmup),
                        str(n_val), str(rho), str(surv), str(ep),
                    ]
                    for ln in ra_lanes
                }
                # Run via stats_paired_ci schedule with per-lane parity capture.
                schedule = spci.build_paired_schedule(
                    ra_lanes, args.n_pairs, order=args.schedule_order,
                    min_pairs=spci.DEFAULT_MIN_PAIRS, allow_underpowered=args.allow_underpowered,
                )
                core_info = spci.select_pinned_core(
                    core_profile=pname, explicit_cpu=exp_cpu, max_sibling_util_pct=args.max_sibling_util
                )
                mask = core_info.get("mask") if isinstance(core_info.get("mask"), int) else None
                vals: Dict[str, List[float]] = {ln: [] for ln in ra_lanes}
                rss_map: Dict[str, List[Optional[int]]] = {ln: [] for ln in ra_lanes}
                slots: List[Dict[str, object]] = []
                for slot in schedule:
                    cmd = cfgs[slot.config_id]
                    spci.assert_uninstrumented_cmd(cmd, label=f"real_app/{slot.config_id}")
                    run_res = win_proc.run_process(
                        cmd, cwd=REAL_APP_DIR, env=msvc_env, timeout_sec=args.timeout,
                        label=f"real_app/{pname}[p={slot.pair_index},{slot.config_id}]",
                        cpu_affinity_mask=mask, measure_job_rss=False,
                    )
                    t_us = _make_ra_parser(slot.config_id)(run_res.stdout, run_res.stderr, slot.config_id)
                    vals[slot.config_id].append(t_us)
                    rss_map[slot.config_id].append(run_res.peak_rss_bytes)
                    slots.append({
                        "global_index": slot.global_index,
                        "pair_index": slot.pair_index,
                        "position_in_pair": slot.position_in_pair,
                        "config_id": slot.config_id,
                        "value": round(t_us, 6),
                        "unit": "us",
                        "peak_rss_bytes": run_res.peak_rss_bytes,
                        "affinity_verified": run_res.affinity_verified,
                    })
                final_core = spci.sample_post_sibling_idle(core_info)
                all_sigs = {sig for lst in obs_meta.values() for sig in lst}
                pt_parity = len(all_sigs) == 1
                all_ra_parity_ok = all_ra_parity_ok and pt_parity
                chk_val, st_val = next(iter(all_sigs)) if all_sigs else (None, ())
                comps = _summarize_comparisons(
                    vals, ra_comps_spec, n_pairs_min=spci.DEFAULT_MIN_PAIRS,
                    allow_underpowered=args.allow_underpowered,
                    resamples=args.bootstrap_resamples, seed=args.bootstrap_seed + 6000 + idx * 101,
                )
                print(
                    f"  [{idx}/{len(ra_points)}] N={n_val:,},rho={rho},surv={surv}: "
                    f"sscc/br={_render_ci_cell(comps.get('talqor_llvm_sscc__vs__talqor_llvm_br_adaptive'))} parity={pt_parity}"
                )
                ra_rows.append({
                    "n": n_val, "rho_write_pct": rho, "survival_pct": surv, "epochs": ep,
                    "parity_ok": pt_parity, "checksum": chk_val, "stats": list(st_val),
                    "cpu_affinity": final_core,
                    "lane_summaries": {lk: spci.describe_samples(lv) for lk, lv in vals.items()},
                    "peak_rss_bytes_by_lane": rss_map,
                    "comparisons": comps,
                    "slots": slots,
                })
            pdata["real_app"] = {
                "instrumented": False,
                "benchmark_provenance": "in-house application-scale benchmark",
                "parity_ok": all_ra_parity_ok,
                "points": ra_rows,
            }

        profiles_out[pname] = pdata

    report: Dict[str, object] = {
        "schema_version": 1,
        "meta": {
            "generated_utc": datetime.now(timezone.utc).isoformat().replace("+00:00", "Z"),
            "host": {"system": platform.system(), "release": platform.release(), "machine": platform.machine()},
            "talqor_bin": str(talqor_bin),
            "thinlto_active": thinlto,
            "cold_build": cold_build,
            "n_pairs": args.n_pairs,
            "underpowered": args.n_pairs < spci.DEFAULT_MIN_PAIRS,
            "schedule_order": args.schedule_order,
            "in_process_samples": args.in_process_samples,
            "warmup": args.warmup,
            "bootstrap_resamples": args.bootstrap_resamples,
            "bootstrap_seed": args.bootstrap_seed,
            "instrumented": False,
            "preserve_negative_results": True,
            "ir_opt_engine_provenance": "in-house application-scale benchmark",
            "retracted_claims_excluded": [
                "Strong -flto 0.39x",
                "Phase 3D 0.83x",
                "DFVS-to-runtime-cost leap",
            ],
            "cross_platform_note": "Windows x64 only; Linux Nim ORC reported separately in bench/linux_nim_orc/.",
        },
        "compile_meta": compile_meta,
        "profiles": profiles_out,
    }

    json_path = out_dir / "paired_main_tables_latest.json"
    md_path = out_dir / "paired_main_tables_latest.md"
    json_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    md_path.write_text(render_markdown(report), encoding="utf-8", newline="\n")
    print(f"\n[5B-4] Wrote {json_path} and {md_path}")
    return 0 if all_ra_parity_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
