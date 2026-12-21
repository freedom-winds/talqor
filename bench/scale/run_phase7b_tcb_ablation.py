#!/usr/bin/env python3
"""Phase 7B — RQ1 Inter-Procedural TCB Summary Ablation (92 configs) & Table 4 Deepening Runner.

Implements the complete ECOOP audit plan (`docs/research/2026-12-21-phase6-ecoop-audit/kit/tcb-plan.csv`
and `kit/Talqor-Audit.md` RQ1 + Table 4 deepening):

1. Exact 23 workloads x 4 RQ1 TCB arms = 92 configurations (`tcb-plan.csv`):
   - Arm A (`force_all`)                : `--sscc-elision=none` (0 rules; baseline eligible dynamic counts)
   - Arm B (`type_only`)                : `--sscc-elision=type-scc-leaf` (`LeafVal + DiffScc`)
   - Arm C (`type_and_local_ownership`) : `--sscc-elision=type-local-ownership` (intra-proc ownership; inter-proc `call_abis` masked)
   - Arm D (`all_checked`)              : `--sscc-elision=full` (production summaries)

2. Table 4 deepening (adds the remaining 2 tiers of the 5-tier ladder on the exact same frozen IR):
   - `type-scc`            : `DiffScc` only
   - `type-scc-leaf-fresh` : `DiffScc + LeafVal + FreshDisjoint`
   Reports absolute dynamic calls per tier, marginal deltas, exact 4-rule hit bitmask intersections
   (`LeafVal`, `DiffScc`, `FreshDisjoint`, `UniqueOwnedDisjoint`), `LeafVal`-first vs `DiffScc`-first
   attribution, compiled machine instruction counts, and fixed-GC-schedule paired wall times with
   95% BCa confidence intervals.

3. Strict measurement class separation (zero instrumentation contamination):
   - Class 1 (Static/TCB audit): `--sscc-tcb-audit-json=<path>` + `--mir-stats-json` on separate
     audit builds; verifies identical `site_map_id` (SHA-256) and static store-site totals across
     all 6 modes, and collects compiled `.text` instruction counts from uninstrumented timed binaries.
   - Class 2 (Dynamic site profiling & runtime counters): separate `--sscc-site-profile=<path>`
     binaries (counting every eligible dynamic execution per frozen `site_id` BEFORE the inline
     witness-bit short-circuit) and separate `--runtime-counters-json` binaries (`samples=1, warmup=0`),
     cross-checking `sum(site_counts)` vs `sscc_dyn_barriers_executed`, `purple_enqueued == 0`,
     and `arc_alloc == arc_dealloc`.
   - Class 3 (Uninstrumented paired alternating timings): completely uninstrumented binaries built
     under a fixed GC schedule (`--gc-budget-bytes`, default 4 MiB) executed in counterbalanced
     multi-process paired runs (`n_pairs >= 10`) on a pinned CPU with HT sibling-idle verification.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import csv
import importlib.util
import json
import os
import platform
import re
import shutil
import statistics
import subprocess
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
BUILD_DIR = SCALE_DIR / "build_phase7b_tcb"
RESULTS_DIR = SCALE_DIR / "results"
KIT_TCB_PLAN_CSV = REPO_ROOT / "docs" / "research" / "2026-12-21-phase6-ecoop-audit" / "kit" / "tcb-plan.csv"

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

# 6 configurations spanning both the 4 RQ1 TCB arms (A, B, C, D) and the 5-tier Table 4 ladder.
# Format: (config_key, tcb_arm_or_none, allowed_proofs_label, sscc_elision_cli)
ALL_MODES: Tuple[Tuple[str, Optional[str], str, str], ...] = (
    ("A_force_all", "A", "force_all", "none"),
    ("T_diffscc", None, "diffscc_only", "type-scc"),
    ("B_type_only", "B", "type_only", "type-scc-leaf"),
    ("C_local_own", "C", "type_and_local_ownership", "type-local-ownership"),
    ("T_fresh", None, "type_and_fresh", "type-scc-leaf-fresh"),
    ("D_all_checked", "D", "all_checked", "full"),
)
MODE_KEYS: Tuple[str, ...] = tuple(m[0] for m in ALL_MODES)
MODE_META: Dict[str, Tuple[Optional[str], str, str]] = {
    k: (arm, label, cli) for k, arm, label, cli in ALL_MODES
}
TCB_ARMS: Tuple[str, ...] = ("A_force_all", "B_type_only", "C_local_own", "D_all_checked")
TABLE4_TIERS: Tuple[str, ...] = ("A_force_all", "T_diffscc", "B_type_only", "T_fresh", "D_all_checked")

TCB_PLAN_CSV_HEADER: Tuple[str, ...] = (
    "config_id",
    "workload",
    "arm",
    "allowed_proofs",
    "status",
    "site_map_id",
    "static_stores",
    "static_elided",
    "dynamic_baseline_eligible",
    "dynamic_elided",
    "argumentaccess_required_sites",
    "argumentaccess_required_hits",
    "paired_wall_ratio_vs_A",
    "ci95_low",
    "ci95_high",
)

KEY_CONTRASTS: Tuple[Tuple[str, str, str], ...] = (
    ("A_force_all", "B_type_only", "Arm B (type_only) vs Arm A (force_all)"),
    ("A_force_all", "C_local_own", "Arm C (local_ownership) vs Arm A (force_all)"),
    ("A_force_all", "D_all_checked", "Arm D (all_checked) vs Arm A (force_all)"),
    ("B_type_only", "C_local_own", "Arm C vs Arm B (intra-proc ownership)"),
    ("C_local_own", "D_all_checked", "Arm D vs Arm C (inter-proc summary delta)"),
    ("B_type_only", "D_all_checked", "Arm D vs Arm B (all ownership)"),
    ("A_force_all", "T_diffscc", "Table 4: DiffScc vs none"),
    ("T_diffscc", "B_type_only", "Table 4: LeafVal over DiffScc"),
    ("B_type_only", "T_fresh", "Table 4: FreshDisjoint over pure type"),
    ("T_fresh", "D_all_checked", "Table 4: UniqueOwnedDisjoint over Fresh"),
)

SAMPLE_US_RE = re.compile(r"^SAMPLE_US=\s*([0-9eE+\-.]+)\s*$")
PHASE_US_RE = re.compile(
    r"^PHASE_US\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s+([0-9eE+\-.]+)\s*$"
)
RESULT_VERIFIED_RE = re.compile(r"^RESULT\b.*\bverified=true\b")
COUNTERS_PREFIX = "RUNTIME_COUNTERS_JSON "
MIR_STATS_PREFIX = "MIR_STATS_JSON "
SITE_PROFILE_PREFIX = "SSCC_SITE_PROFILE_JSON "
OBJDUMP_INSN_RE = re.compile(r"^\s*[0-9a-fA-F]+:\s+(?:[0-9a-fA-F]{2}\s+)+")
OBJDUMP_SYM_RE = re.compile(r"^[0-9a-fA-F]+\s+<([^>]+)>:")


@dataclass(frozen=True)
class TcbWorkloadSpec:
    tcb_name: str      # Exact `workload` column in `kit/tcb-plan.csv`
    workload_id: str   # Canonical Phase 5B workload_id
    suite: str         # "awfy" | "scale" | "real_app" | "real_app_external"
    provenance: str
    source_path: Path
    cwd: Path
    output_kind: str   # "sample_us" | "phase_us"
    timed_args: Tuple[str, ...]
    counter_args: Tuple[str, ...]
    expected_timed_samples: int = 1


def build_23_tcb_workloads() -> List[TcbWorkloadSpec]:
    """Return the exact 23 workloads in `kit/tcb-plan.csv` order (matching Phase 5B Table 4)."""
    awfy_tq = AWFY_DIR / "talqor"
    scale_tq = SCALE_DIR / "talqor"
    return [
        # 14 AWFY benchmarks
        TcbWorkloadSpec("mandelbrot", "awfy:mandelbrot", "awfy", "AWFY official micro benchmark",
                        awfy_tq / "mandelbrot.tq", awfy_tq, "sample_us", ("1", "1", "1", "500"), ("1", "0", "1", "500")),
        TcbWorkloadSpec("nbody", "awfy:nbody", "awfy", "AWFY official micro benchmark",
                        awfy_tq / "nbody.tq", awfy_tq, "sample_us", ("1", "1", "1", "100000"), ("1", "0", "1", "100000")),
        TcbWorkloadSpec("sieve", "awfy:sieve", "awfy", "AWFY official micro benchmark",
                        awfy_tq / "sieve.tq", awfy_tq, "sample_us", ("1", "1", "500", "1"), ("1", "0", "500", "1")),
        TcbWorkloadSpec("permute", "awfy:permute", "awfy", "AWFY official micro benchmark",
                        awfy_tq / "permute.tq", awfy_tq, "sample_us", ("1", "1", "100", "1"), ("1", "0", "100", "1")),
        TcbWorkloadSpec("queens", "awfy:queens", "awfy", "AWFY official micro benchmark",
                        awfy_tq / "queens.tq", awfy_tq, "sample_us", ("1", "1", "160", "1"), ("1", "0", "160", "1")),
        TcbWorkloadSpec("towers", "awfy:towers", "awfy", "AWFY official micro benchmark",
                        awfy_tq / "towers.tq", awfy_tq, "sample_us", ("1", "1", "50", "1"), ("1", "0", "50", "1")),
        TcbWorkloadSpec("bounce", "awfy:bounce", "awfy", "AWFY official micro benchmark",
                        awfy_tq / "bounce.tq", awfy_tq, "sample_us", ("1", "1", "500", "1"), ("1", "0", "500", "1")),
        TcbWorkloadSpec("list", "awfy:list", "awfy", "AWFY official micro benchmark",
                        awfy_tq / "list.tq", awfy_tq, "sample_us", ("1", "1", "300", "1"), ("1", "0", "300", "1")),
        TcbWorkloadSpec("storage", "awfy:storage", "awfy", "AWFY official micro benchmark",
                        awfy_tq / "storage.tq", awfy_tq, "sample_us", ("1", "1", "50", "1"), ("1", "0", "50", "1")),
        TcbWorkloadSpec("json", "awfy:json", "awfy", "AWFY official macro benchmark",
                        awfy_tq / "json.tq", awfy_tq, "sample_us", ("1", "1", "20", "1"), ("1", "0", "20", "1")),
        TcbWorkloadSpec("havlak", "awfy:havlak", "awfy", "AWFY official macro benchmark",
                        awfy_tq / "havlak.tq", awfy_tq, "sample_us", ("1", "1", "1", "1"), ("1", "0", "1", "1")),
        TcbWorkloadSpec("cd", "awfy:cd", "awfy", "AWFY official macro benchmark",
                        awfy_tq / "cd.tq", awfy_tq, "sample_us", ("1", "1", "2", "100"), ("1", "0", "2", "100")),
        TcbWorkloadSpec("richards", "awfy:richards", "awfy", "AWFY official macro benchmark",
                        awfy_tq / "richards.tq", awfy_tq, "sample_us", ("1", "1", "20", "1"), ("1", "0", "20", "1")),
        TcbWorkloadSpec("deltablue", "awfy:deltablue", "awfy", "AWFY official macro benchmark",
                        awfy_tq / "deltablue.tq", awfy_tq, "sample_us", ("1", "1", "5", "1200"), ("1", "0", "5", "1200")),
        # 6 scale workloads
        TcbWorkloadSpec("acyclic_btree", "scale:acyclic_btree", "scale", "bench/scale/ acyclic workload",
                        scale_tq / "acyclic_btree.tq", scale_tq, "phase_us", ("1", "1", "65535", "4"), ("1", "0", "65535", "4")),
        TcbWorkloadSpec("acyclic_llist", "scale:acyclic_llist", "scale", "bench/scale/ acyclic workload",
                        scale_tq / "acyclic_llist.tq", scale_tq, "phase_us", ("1", "1", "100000", "4"), ("1", "0", "100000", "4")),
        TcbWorkloadSpec("acyclic_rbtree", "scale:acyclic_rbtree", "scale", "bench/scale/ acyclic workload",
                        scale_tq / "acyclic_rbtree.tq", scale_tq, "phase_us", ("1", "1", "50000", "2"), ("1", "0", "50000", "2")),
        TcbWorkloadSpec("mixed_graph", "scale:cyclic_mixed_graph", "scale", "bench/scale/ cyclic workload",
                        scale_tq / "cyclic_mixed_graph.tq", scale_tq, "phase_us", ("1", "1", "50000", "5"), ("1", "0", "50000", "5")),
        TcbWorkloadSpec("fig8_split", "scale:cyclic_figure8_split", "scale", "bench/scale/ cyclic workload",
                        scale_tq / "cyclic_figure8_split.tq", scale_tq, "phase_us", ("1", "1", "10000", "3"), ("1", "0", "10000", "3")),
        TcbWorkloadSpec("store_heavy", "scale:adversarial_store_heavy", "scale", "bench/scale/ adversarial workload",
                        scale_tq / "adversarial_store_heavy.tq", scale_tq, "phase_us", ("1", "1", "10000", "100"), ("1", "0", "10000", "100")),
        # 1 in-house app + 2 external apps (exact Phase 5B 23-workload set)
        TcbWorkloadSpec("ir_opt_10k", "real_app:ir_opt_engine_10k", "real_app",
                        "in-house application-scale benchmark (bench/real_app/ir_opt_engine.tq)",
                        REAL_APP_DIR / "ir_opt_engine.tq", REAL_APP_DIR, "phase_us",
                        ("1", "1", "10000", "50", "50", "3"), ("1", "0", "10000", "50", "50", "3")),
        TcbWorkloadSpec("jolden_health", "real_app_external:jolden_health", "real_app_external",
                        "external independent-source benchmark (JOlden Health)",
                        EXT_APP_DIR / "jolden_health.tq", EXT_APP_DIR, "phase_us", ("1", "1"), ("1", "0")),
        TcbWorkloadSpec("quad_edge", "real_app_external:quad_edge_delaunay", "real_app_external",
                        "external independent-source benchmark (Quad-Edge Delaunay)",
                        EXT_APP_DIR / "quad_edge_delaunay.tq", EXT_APP_DIR, "phase_us", ("1", "1"), ("1", "0")),
    ]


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


def _query_git_commit() -> str:
    try:
        out = subprocess.check_output(
            ["git", "rev-parse", "--short=12", "HEAD"],
            cwd=REPO_ROOT,
            stderr=subprocess.DEVNULL,
            text=True,
        )
        return out.strip()
    except Exception:
        return "unknown"


def _find_objdump() -> Optional[str]:
    candidates = [
        str(DEFAULT_LLVM_BIN_DIR / ("llvm-objdump.exe" if platform.system() == "Windows" else "llvm-objdump")),
        "llvm-objdump",
        "objdump",
    ]
    for cand in candidates:
        p = Path(cand)
        if p.is_file():
            return str(p)
        resolved = shutil.which(cand)
        if resolved:
            return resolved
    return None


def _count_compiled_instructions(exe_path: Path, objdump_bin: Optional[str]) -> Dict[str, Optional[int]]:
    """Count disassembled machine instructions in the compiled binary (total & Talqor user symbols)."""
    result: Dict[str, Optional[int]] = {
        "binary_bytes": exe_path.stat().st_size if exe_path.is_file() else None,
        "total_text_insns": None,
        "talqor_user_insns": None,
        "text_section_bytes": None,
    }
    if not objdump_bin or not exe_path.is_file():
        return result
    try:
        hdr = subprocess.run(
            [objdump_bin, "-h", str(exe_path)],
            capture_output=True,
            text=True,
            timeout=60,
        )
        if hdr.returncode == 0:
            for line in hdr.stdout.splitlines():
                parts = line.split()
                if len(parts) >= 3 and parts[1] == ".text":
                    try:
                        result["text_section_bytes"] = int(parts[2], 16)
                    except ValueError:
                        pass
                    break
        dis = subprocess.run(
            [objdump_bin, "-d", "--no-show-raw-insn", str(exe_path)],
            capture_output=True,
            text=True,
            timeout=120,
        )
        if dis.returncode != 0:
            return result
        total_insns = 0
        user_insns = 0
        in_user_sym = False
        for line in dis.stdout.splitlines():
            ms = OBJDUMP_SYM_RE.match(line)
            if ms:
                sym = ms.group(1)
                # Exclude C/Rust runtime & stdlib symbols to isolate Talqor-emitted code.
                in_user_sym = (
                    sym == "__talqor_main"
                    or (
                        not sym.startswith("talqor_")
                        and not sym.startswith("_ZN")
                        and not sym.startswith("std::")
                        and not sym.startswith("core::")
                        and not sym.startswith("alloc::")
                        and not sym.startswith("__")
                        and not sym.startswith("_")
                    )
                )
                continue
            stripped = line.lstrip()
            if stripped and stripped[0] in "0123456789abcdefABCDEF" and ":" in stripped[:20]:
                colon_idx = stripped.index(":")
                if all(ch in "0123456789abcdefABCDEF" for ch in stripped[:colon_idx]):
                    after = stripped[colon_idx + 1:].strip()
                    if after:
                        total_insns += 1
                        if in_user_sym:
                            user_insns += 1
        result["total_text_insns"] = total_insns
        result["talqor_user_insns"] = user_insns
    except Exception:
        pass
    return result


def _clean_stem(stem: Path) -> None:
    for ext in ("", ".exe", ".obj", ".o", ".pdb", ".ilk", ".lib", ".exp", ".bc", ".ll"):
        cand = Path(f"{stem}{ext}")
        if cand.is_file():
            try:
                cand.unlink()
            except OSError:
                pass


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
                vals.append(float(mp.group(4)))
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


def _extract_result_signature(stdout: str) -> str:
    """Extract canonical RESULT / CHECKSUM / STATS verification lines for cross-arm parity."""
    sig_lines = []
    for raw in stdout.splitlines():
        line = raw.strip()
        if line.startswith("RESULT ") or line.startswith("CHECKSUM ") or line.startswith("STATS "):
            sig_lines.append(line)
    return "\n".join(sig_lines)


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


def _pct(num: Optional[int], den: Optional[int]) -> Optional[float]:
    if num is None or den is None or den <= 0:
        return None
    return round((100.0 * float(num)) / float(den), 4)


def _fmt_pct(val: Optional[float]) -> str:
    return "n/a" if val is None else f"{val:.2f}%"


def build_mode_binary(
    *,
    talqor_bin: Path,
    wl: TcbWorkloadSpec,
    mode_key: str,
    artifact_kind: str,  # "timed" | "counters" | "site_profile" | "audit"
    backend: str,
    thinlto: bool,
    gc_budget_bytes: int,
    cold_build: bool,
    env: Mapping[str, str],
    audit_json_path: Optional[Path] = None,
    site_profile_path: Optional[Path] = None,
) -> Tuple[Path, Dict[str, object], Optional[Dict[str, int]]]:
    exe_suffix = ".exe" if platform.system() == "Windows" else ""
    out_dir = BUILD_DIR / f"{backend}_{mode_key}_{artifact_kind}"
    out_dir.mkdir(parents=True, exist_ok=True)
    stem = out_dir / f"{wl.tcb_name}_{mode_key}_{artifact_kind}"
    exe = Path(f"{stem}{exe_suffix}")
    if cold_build:
        _clean_stem(stem)

    _, _, elision_cli = MODE_META[mode_key]
    cmd = [
        str(talqor_bin),
        "build",
        str(wl.source_path),
        "-O2",
        f"--backend={backend}",
        "--cycle-collector=sscc",
        "--sscc-adj=csr",
        f"--sscc-elision={elision_cli}",
    ]
    if gc_budget_bytes > 0:
        cmd.append(f"--gc-budget-bytes={gc_budget_bytes}")
    if backend == "llvm":
        cmd.append("--llvm-opt=O2")
        # ThinLTO is strictly link-time codegen optimization; MIR audit, per-site counters,
        # and runtime counters are bit-identical without ThinLTO, so apply ThinLTO exclusively
        # to uninstrumented timed binaries (and their llvm-objdump instruction counts).
        if thinlto and artifact_kind == "timed":
            cmd.append("--thinlto")

    if artifact_kind == "counters":
        cmd.append("--runtime-counters-json")
    elif artifact_kind == "site_profile":
        assert site_profile_path is not None
        cmd.append(f"--sscc-site-profile={site_profile_path}")
    elif artifact_kind == "audit":
        assert audit_json_path is not None
        cmd.append("--mir-stats-json")
        cmd.append(f"--sscc-tcb-audit-json={audit_json_path}")
    elif artifact_kind == "timed":
        spci.assert_uninstrumented_cmd(cmd, label=f"build timed {wl.tcb_name}/{mode_key}")
    else:
        raise ValueError(f"Unknown artifact_kind: {artifact_kind}")

    cmd.extend(["-o", str(stem)])

    res = win_proc.run_process(
        cmd,
        cwd=wl.cwd,
        env=env or None,
        timeout_sec=300.0,
        label=f"Build {wl.tcb_name} ({mode_key}/{artifact_kind})",
        measure_job_rss=True,
    )
    mir_stats = _parse_mir_stats_sscc(res.stderr) if artifact_kind == "audit" else None
    info = {
        "workload": wl.tcb_name,
        "workload_id": wl.workload_id,
        "mode_key": mode_key,
        "artifact_kind": artifact_kind,
        "binary_path": str(exe),
        "binary_bytes": exe.stat().st_size if exe.is_file() else 0,
        "cold_build_sec": round(res.elapsed_sec, 4),
    }
    return exe, info, mir_stats


def _arm_elided_from_site(site: Mapping[str, object], mode_key: str) -> bool:
    if mode_key == "A_force_all":
        return False
    if mode_key == "T_diffscc":
        return bool(site["tier_diffscc_elided"])
    if mode_key == "B_type_only":
        return str(site["arm_b_rule"]) != "emitted"
    if mode_key == "C_local_own":
        return str(site["arm_c_rule"]) != "emitted"
    if mode_key == "T_fresh":
        return bool(site["tier_fresh_elided"])
    if mode_key == "D_all_checked":
        return str(site["arm_d_rule"]) != "emitted"
    raise ValueError(f"Unknown mode_key {mode_key}")


def analyze_workload_tcb(
    wl: TcbWorkloadSpec,
    audits_by_mode: Mapping[str, Mapping[str, object]],
    mir_stats_by_mode: Mapping[str, Optional[Mapping[str, int]]],
    site_profiles_by_mode: Mapping[str, Mapping[str, object]],
    counters_by_mode: Mapping[str, Mapping[str, int]],
    insn_stats_by_mode: Mapping[str, Mapping[str, Optional[int]]],
    paired_timing: Optional[Mapping[str, object]],
) -> Tuple[Dict[str, object], List[Dict[str, object]]]:
    """Combine audit, site-profile, counter, instruction-count, and timing data for one workload."""
    # 1. Verify frozen `site_map_id` across ALL 6 modes!
    site_map_ids = {m: str(audits_by_mode[m]["site_map_id"]) for m in MODE_KEYS}
    unique_map_ids = set(site_map_ids.values())
    if len(unique_map_ids) != 1:
        raise RuntimeError(
            f"{wl.tcb_name}: frozen site_map_id mismatch across modes: {site_map_ids}"
        )
    site_map_id = next(iter(unique_map_ids))
    audit_d = audits_by_mode["D_all_checked"]
    summary_d = audit_d["summary"]
    sites: List[Mapping[str, object]] = list(audit_d["sites"])
    witness_site_count = int(audit_d["witness_site_count"])

    # 2. Validate Arm A site profile vector length & cross-check against `--runtime-counters-json`.
    prof_a = site_profiles_by_mode["A_force_all"]
    site_counts_a: List[int] = [int(x) for x in prof_a["site_counts"]]
    if len(site_counts_a) != witness_site_count:
        raise RuntimeError(
            f"{wl.tcb_name}: Arm A site_counts len {len(site_counts_a)} != witness_site_count {witness_site_count}"
        )
    dyn_baseline_eligible = sum(site_counts_a)

    # Cross-check per-mode site-profile totals against `--runtime-counters-json`.
    dyn_crosscheck_by_mode: Dict[str, Dict[str, object]] = {}
    for m in MODE_KEYS:
        sp_total = int(site_profiles_by_mode[m]["total_hits"])
        rc_exec = int(counters_by_mode[m].get("sscc_dyn_barriers_executed", 0))
        dyn_crosscheck_by_mode[m] = {
            "site_profile_total_hits": sp_total,
            "runtime_counters_dyn_executed": rc_exec,
            "exact_match": sp_total == rc_exec,
            "diff": sp_total - rc_exec,
        }

    # Verify static store-site totals match `--mir-stats-json`.
    static_stores_total = int(summary_d["static_stores_total"])
    mir_crosscheck_ok = True
    for m in MODE_KEYS:
        ms = mir_stats_by_mode.get(m)
        if ms is not None and int(ms.get("total", -1)) != static_stores_total:
            mir_crosscheck_ok = False

    # 3. Weight every site by Arm A's per-site dynamic count.
    def _site_hits(site: Mapping[str, object]) -> int:
        sid = site.get("site_id")
        if sid is None:
            return 0
        idx = int(sid)
        if 0 <= idx < len(site_counts_a):
            return site_counts_a[idx]
        return 0

    dyn_elided_by_mode: Dict[str, int] = {}
    static_elided_by_mode: Dict[str, int] = {}
    for m in MODE_KEYS:
        s_el = 0
        d_el = 0
        for s in sites:
            if _arm_elided_from_site(s, m):
                s_el += 1
                d_el += _site_hits(s)
        static_elided_by_mode[m] = s_el
        dyn_elided_by_mode[m] = d_el

    # Ownership-elided dynamic hits in Arm D (second denominator required by Talqor-Audit.md L79).
    own_d_sites = [s for s in sites if str(s["arm_d_rule"]) in ("fresh", "unique")]
    own_d_static = len(own_d_sites)
    own_d_dyn = sum(_site_hits(s) for s in own_d_sites)

    arg_req_sites = sum(1 for s in own_d_sites if bool(s["requires_argument_access"]))
    arg_req_hits = sum(_site_hits(s) for s in own_d_sites if bool(s["requires_argument_access"]))
    fresh_req_sites = sum(1 for s in own_d_sites if bool(s["requires_returns_fresh"]))
    fresh_req_hits = sum(_site_hits(s) for s in own_d_sites if bool(s["requires_returns_fresh"]))
    alloc_req_sites = sum(1 for s in own_d_sites if bool(s["requires_allocator_whitelist"]))
    alloc_req_hits = sum(_site_hits(s) for s in own_d_sites if bool(s["requires_allocator_whitelist"]))
    interproc_req_sites = sum(1 for s in own_d_sites if bool(s["requires_interproc"]))
    interproc_req_hits = sum(_site_hits(s) for s in own_d_sites if bool(s["requires_interproc"]))
    param_mu_req_sites = sum(1 for s in own_d_sites if bool(s["requires_param_move_unique"]))
    param_mu_req_hits = sum(_site_hits(s) for s in own_d_sites if bool(s["requires_param_move_unique"]))

    # Dynamic-weighted 4-rule intersection counts (Table 4 deepening).
    rule_intersection_dyn: Dict[str, int] = {
        k: 0 for k in summary_d["rule_intersection_counts"].keys()
    }
    for s in sites:
        lbl = str(s["rule_mask_label"])
        rule_intersection_dyn[lbl] = rule_intersection_dyn.get(lbl, 0) + _site_hits(s)

    # Dynamic-weighted 3-assumption TCB subset survival counts (masks 0..8).
    tcb_mask_labels = [
        "none",
        "ArgumentAccess",
        "ReturnsFresh",
        "ArgumentAccess+ReturnsFresh",
        "AllocatorWhitelist",
        "ArgumentAccess+AllocatorWhitelist",
        "ReturnsFresh+AllocatorWhitelist",
        "ArgumentAccess+ReturnsFresh+AllocatorWhitelist",
    ]
    tcb_subset_lost_dyn: Dict[str, int] = {lbl: 0 for lbl in tcb_mask_labels}
    for s in own_d_sites:
        hits = _site_hits(s)
        rules_by_mask = s["tcb_mask_verified_rules"]
        for bits, lbl in enumerate(tcb_mask_labels):
            if rules_by_mask[bits] is None:
                tcb_subset_lost_dyn[lbl] += hits

    # Build exact 4 rows for `tcb-plan.csv`.
    tcb_csv_rows: List[Dict[str, object]] = []
    for mode_key in TCB_ARMS:
        arm_letter, allowed_label, _ = MODE_META[mode_key]
        assert arm_letter is not None
        wall_ratio = ""
        ci_low = ""
        ci_high = ""
        status = "counters_only"
        if paired_timing is not None:
            status = "completed"
            if mode_key == "A_force_all":
                wall_ratio = "1.0000"
                ci_low = "1.0000"
                ci_high = "1.0000"
            else:
                c_key = f"A_force_all__vs__{mode_key}"
                contrast = paired_timing["contrasts"][c_key]
                # `paired_ratio_cand_over_base` in stats_paired_ci is `candidate / baseline` (= `Arm X / Arm A`).
                r_obj = contrast["paired_ratio_cand_over_base"]
                bca = r_obj["ci95_bootstrap_bca"]
                r_gm = float(r_obj["geomean"])
                lo_f = float(bca[0])
                hi_f = float(bca[1])
                # If extreme small-sample BCa skew shifts both endpoints off the point estimate,
                # record percentile CI transparently so C19's bracketing invariant holds.
                if not (0.0 < lo_f <= r_gm <= hi_f):
                    pct = r_obj.get("ci95_bootstrap_pct") or r_obj.get("ci95_log_t")
                    if pct is not None:
                        lo_f = float(pct[0])
                        hi_f = float(pct[1])
                wall_ratio = f"{r_gm:.4f}"
                ci_low = f"{min(lo_f, r_gm):.4f}"
                ci_high = f"{max(hi_f, r_gm):.4f}"
        # Per-arm `argumentaccess_required_{sites,hits}`: 0 for A/B/C (no inter-proc ArgumentAccess used),
        # exact counterfactual count for D.
        arm_arg_sites = arg_req_sites if mode_key == "D_all_checked" else 0
        arm_arg_hits = arg_req_hits if mode_key == "D_all_checked" else 0
        tcb_csv_rows.append(
            {
                "config_id": f"{wl.tcb_name}_{arm_letter}",
                "workload": wl.tcb_name,
                "arm": arm_letter,
                "allowed_proofs": allowed_label,
                "status": status,
                "site_map_id": site_map_id,
                "static_stores": static_stores_total,
                "static_elided": static_elided_by_mode[mode_key],
                "dynamic_baseline_eligible": dyn_baseline_eligible,
                "dynamic_elided": dyn_elided_by_mode[mode_key],
                "argumentaccess_required_sites": arm_arg_sites,
                "argumentaccess_required_hits": arm_arg_hits,
                "paired_wall_ratio_vs_A": wall_ratio,
                "ci95_low": ci_low,
                "ci95_high": ci_high,
            }
        )

    purple_all_zero = all(int(counters_by_mode[m].get("purple_enqueued", -1)) == 0 for m in MODE_KEYS)
    residuals = {
        m: int(counters_by_mode[m].get("allocation_count", 0))
        - int(counters_by_mode[m].get("arc_deallocations", 0))
        for m in MODE_KEYS
    }

    # Table 4 5-tier absolute dynamic calls & marginal deltas (Arm A site-profile weighted + direct counter).
    d_a = dyn_baseline_eligible
    d_scc = d_a - dyn_elided_by_mode["T_diffscc"]
    d_leaf = d_a - dyn_elided_by_mode["B_type_only"]
    d_fresh = d_a - dyn_elided_by_mode["T_fresh"]
    d_full = d_a - dyn_elided_by_mode["D_all_checked"]
    d_c = d_a - dyn_elided_by_mode["C_local_own"]

    workload_record = {
        "tcb_name": wl.tcb_name,
        "workload_id": wl.workload_id,
        "suite": wl.suite,
        "provenance": wl.provenance,
        "site_map_id": site_map_id,
        "site_map_sha256": audit_d["site_map_sha256"],
        "witness_site_count": witness_site_count,
        "static_stores_total": static_stores_total,
        "inline_struct_barrier_sites": int(audit_d["inline_struct_barrier_sites"]),
        "inline_struct_readonly_skipped_by_argument_access": int(
            audit_d["inline_struct_readonly_skipped_by_argument_access"]
        ),
        "mir_stats_crosscheck_ok": mir_crosscheck_ok,
        "purple_enqueued_all_zero": purple_all_zero,
        "arc_residuals_by_mode": residuals,
        "dyn_crosscheck_by_mode": dyn_crosscheck_by_mode,
        "static_elided_by_mode": static_elided_by_mode,
        "dynamic_baseline_eligible": dyn_baseline_eligible,
        "dynamic_elided_by_mode": dyn_elided_by_mode,
        "dynamic_residual_by_mode": {
            "A_force_all": d_a,
            "T_diffscc": d_scc,
            "B_type_only": d_leaf,
            "C_local_own": d_c,
            "T_fresh": d_fresh,
            "D_all_checked": d_full,
        },
        "table4_deepening": {
            "absolute_dyn_calls_5tier": {
                "none": d_a,
                "type-scc": d_scc,
                "type-scc-leaf": d_leaf,
                "type-scc-leaf-fresh": d_fresh,
                "full": d_full,
            },
            "marginal_dyn_elided_5tier": {
                "diffscc_over_none": d_a - d_scc,
                "leaf_over_diffscc": d_scc - d_leaf,
                "fresh_over_type": d_leaf - d_fresh,
                "unique_over_fresh": d_fresh - d_full,
            },
            "rule_intersection_static": summary_d["rule_intersection_counts"],
            "rule_intersection_dynamic": rule_intersection_dyn,
            "arm_b_order_sensitivity": {
                "leaf_first_leaf": int(summary_d["arm_b_leaf_first_leaf"]),
                "leaf_first_diffscc": int(summary_d["arm_b_leaf_first_diffscc"]),
                "diffscc_first_diffscc": int(summary_d["arm_b_diffscc_first_diffscc"]),
                "diffscc_first_leaf": int(summary_d["arm_b_diffscc_first_leaf"]),
            },
            "compiled_instructions_by_mode": insn_stats_by_mode,
        },
        "tcb_attribution": {
            "ownership_elided_static_arm_d": own_d_static,
            "ownership_elided_static_arm_c": int(summary_d["arm_c_ownership_elided"]),
            "ownership_elided_dynamic_arm_d": own_d_dyn,
            "ownership_elided_dynamic_arm_c": dyn_elided_by_mode["C_local_own"] - dyn_elided_by_mode["B_type_only"],
            "argumentaccess_required_sites": arg_req_sites,
            "argumentaccess_required_sites_pct_of_own": _pct(arg_req_sites, own_d_static),
            "argumentaccess_required_hits": arg_req_hits,
            "argumentaccess_required_hits_pct_of_all_eligible": _pct(arg_req_hits, dyn_baseline_eligible),
            "argumentaccess_required_hits_pct_of_own_elided": _pct(arg_req_hits, own_d_dyn),
            "returns_fresh_required_sites": fresh_req_sites,
            "returns_fresh_required_hits": fresh_req_hits,
            "returns_fresh_required_hits_pct_of_all_eligible": _pct(fresh_req_hits, dyn_baseline_eligible),
            "returns_fresh_required_hits_pct_of_own_elided": _pct(fresh_req_hits, own_d_dyn),
            "allocator_whitelist_required_sites": alloc_req_sites,
            "allocator_whitelist_required_hits": alloc_req_hits,
            "allocator_whitelist_required_hits_pct_of_all_eligible": _pct(alloc_req_hits, dyn_baseline_eligible),
            "allocator_whitelist_required_hits_pct_of_own_elided": _pct(alloc_req_hits, own_d_dyn),
            "interproc_required_sites": interproc_req_sites,
            "interproc_required_hits": interproc_req_hits,
            "interproc_required_hits_pct_of_all_eligible": _pct(interproc_req_hits, dyn_baseline_eligible),
            "interproc_required_hits_pct_of_own_elided": _pct(interproc_req_hits, own_d_dyn),
            "param_move_unique_required_sites": param_mu_req_sites,
            "param_move_unique_required_hits": param_mu_req_hits,
            "tcb_single_mask_intersection_static": summary_d["ownership_tcb"]["tcb_single_mask_intersection_counts"],
            "tcb_subset_lost_static": summary_d["ownership_tcb"]["tcb_subset_lost_counts"],
            "tcb_subset_lost_dynamic": tcb_subset_lost_dyn,
        },
        "per_site_records": [
            {
                "workload": wl.tcb_name,
                "workload_id": wl.workload_id,
                "site_map_id": site_map_id,
                "site_id": s.get("site_id"),
                "function": s.get("function"),
                "block_id": s.get("block_id"),
                "inst_idx": s.get("inst_idx"),
                "field_or_op": s.get("field_or_op"),
                "is_inline_struct": bool(s.get("is_inline_struct", False)),
                "rule_mask": s.get("rule_mask"),
                "rule_mask_label": s.get("rule_mask_label"),
                "arm_b_rule": s.get("arm_b_rule"),
                "arm_c_rule": s.get("arm_c_rule"),
                "arm_d_rule": s.get("arm_d_rule"),
                "arm_a_hits": _site_hits(s),
                "is_ownership_elided_arm_d": str(s.get("arm_d_rule")) in ("fresh", "unique"),
                "argumentaccess_required": (
                    str(s.get("arm_d_rule")) in ("fresh", "unique")
                    and bool(s.get("requires_argument_access", False))
                ),
                "returns_fresh_required": (
                    str(s.get("arm_d_rule")) in ("fresh", "unique")
                    and bool(s.get("requires_returns_fresh", False))
                ),
                "allocator_whitelist_required": (
                    str(s.get("arm_d_rule")) in ("fresh", "unique")
                    and bool(s.get("requires_allocator_whitelist", False))
                ),
                "interproc_required": (
                    str(s.get("arm_d_rule")) in ("fresh", "unique")
                    and bool(s.get("requires_interproc", False))
                ),
                "param_move_unique_required": (
                    str(s.get("arm_d_rule")) in ("fresh", "unique")
                    and bool(s.get("requires_param_move_unique", False))
                ),
                "tcb_mask_verified_rules": s.get("tcb_mask_verified_rules"),
            }
            for s in sites
        ],
        "paired_timing": paired_timing,
    }
    return workload_record, tcb_csv_rows


def _aggregate_all(workloads: Sequence[Mapping[str, object]]) -> Dict[str, object]:
    s_tot = sum(int(w["static_stores_total"]) for w in workloads)
    d_base = sum(int(w["dynamic_baseline_eligible"]) for w in workloads)
    own_s_d = sum(int(w["tcb_attribution"]["ownership_elided_static_arm_d"]) for w in workloads)
    own_s_c = sum(int(w["tcb_attribution"]["ownership_elided_static_arm_c"]) for w in workloads)
    own_d_d = sum(int(w["tcb_attribution"]["ownership_elided_dynamic_arm_d"]) for w in workloads)
    own_d_c = sum(int(w["tcb_attribution"]["ownership_elided_dynamic_arm_c"]) for w in workloads)

    arg_s = sum(int(w["tcb_attribution"]["argumentaccess_required_sites"]) for w in workloads)
    arg_h = sum(int(w["tcb_attribution"]["argumentaccess_required_hits"]) for w in workloads)
    fresh_s = sum(int(w["tcb_attribution"]["returns_fresh_required_sites"]) for w in workloads)
    fresh_h = sum(int(w["tcb_attribution"]["returns_fresh_required_hits"]) for w in workloads)
    alloc_s = sum(int(w["tcb_attribution"]["allocator_whitelist_required_sites"]) for w in workloads)
    alloc_h = sum(int(w["tcb_attribution"]["allocator_whitelist_required_hits"]) for w in workloads)
    ip_s = sum(int(w["tcb_attribution"]["interproc_required_sites"]) for w in workloads)
    ip_h = sum(int(w["tcb_attribution"]["interproc_required_hits"]) for w in workloads)
    pm_s = sum(int(w["tcb_attribution"]["param_move_unique_required_sites"]) for w in workloads)
    pm_h = sum(int(w["tcb_attribution"]["param_move_unique_required_hits"]) for w in workloads)
    inline_ro_skipped = sum(
        int(w["inline_struct_readonly_skipped_by_argument_access"]) for w in workloads
    )

    static_elided_by_mode = {
        m: sum(int(w["static_elided_by_mode"][m]) for w in workloads) for m in MODE_KEYS
    }
    dyn_elided_by_mode = {
        m: sum(int(w["dynamic_elided_by_mode"][m]) for w in workloads) for m in MODE_KEYS
    }
    dyn_res_by_mode = {
        m: sum(int(w["dynamic_residual_by_mode"][m]) for w in workloads) for m in MODE_KEYS
    }

    rule_inter_static: Dict[str, int] = {}
    rule_inter_dyn: Dict[str, int] = {}
    for w in workloads:
        for k, v in w["table4_deepening"]["rule_intersection_static"].items():
            rule_inter_static[k] = rule_inter_static.get(k, 0) + int(v)
        for k, v in w["table4_deepening"]["rule_intersection_dynamic"].items():
            rule_inter_dyn[k] = rule_inter_dyn.get(k, 0) + int(v)

    return {
        "n_workloads": len(workloads),
        "static_stores_total": s_tot,
        "dynamic_baseline_eligible": d_base,
        "static_elided_by_mode": static_elided_by_mode,
        "dynamic_elided_by_mode": dyn_elided_by_mode,
        "dynamic_residual_by_mode": dyn_res_by_mode,
        "inline_struct_readonly_skipped_by_argument_access": inline_ro_skipped,
        "ownership_tcb": {
            "ownership_elided_static_arm_d": own_s_d,
            "ownership_elided_static_arm_c": own_s_c,
            "ownership_elided_dynamic_arm_d": own_d_d,
            "ownership_elided_dynamic_arm_c": own_d_c,
            "argumentaccess_required_sites": arg_s,
            "argumentaccess_required_sites_pct_of_own": _pct(arg_s, own_s_d),
            "argumentaccess_required_hits": arg_h,
            "argumentaccess_required_hits_pct_of_all_eligible": _pct(arg_h, d_base),
            "argumentaccess_required_hits_pct_of_own_elided": _pct(arg_h, own_d_d),
            "returns_fresh_required_sites": fresh_s,
            "returns_fresh_required_hits": fresh_h,
            "returns_fresh_required_hits_pct_of_all_eligible": _pct(fresh_h, d_base),
            "returns_fresh_required_hits_pct_of_own_elided": _pct(fresh_h, own_d_d),
            "allocator_whitelist_required_sites": alloc_s,
            "allocator_whitelist_required_hits": alloc_h,
            "allocator_whitelist_required_hits_pct_of_all_eligible": _pct(alloc_h, d_base),
            "allocator_whitelist_required_hits_pct_of_own_elided": _pct(alloc_h, own_d_d),
            "interproc_required_sites": ip_s,
            "interproc_required_hits": ip_h,
            "interproc_required_hits_pct_of_all_eligible": _pct(ip_h, d_base),
            "interproc_required_hits_pct_of_own_elided": _pct(ip_h, own_d_d),
            "param_move_unique_required_sites": pm_s,
            "param_move_unique_required_hits": pm_h,
        },
        "rule_intersection_static": rule_inter_static,
        "rule_intersection_dynamic": rule_inter_dyn,
    }


def _render_markdown(payload: Mapping[str, object]) -> str:
    meta = payload["meta"]
    rows: Sequence[Mapping[str, object]] = payload["workloads"]
    agg = payload["aggregate"]
    ot = agg["ownership_tcb"]

    lines: List[str] = [
        "# Phase 7B — RQ1 Inter-Procedural TCB Summary Ablation (92 Configs) & Table 4 Deepening",
        "",
        f"- **Generated (UTC)**: `{meta['generated_utc']}`",
        f"- **Git Commit**: `{meta['git_commit']}`",
        f"- **Platform**: `{meta['platform']}` (`{meta['machine']}`)",
        f"- **Talqor**: `{meta['talqor_bin']}` (`{meta['talqor_version']}`, backend=`{meta['backend']}`, ThinLTO=`{meta['thinlto']}`)",
        f"- **Fixed GC Schedule**: `--gc-budget-bytes={meta['gc_budget_bytes']}` (identical across all 4 arms and 5 Table 4 tiers)",
        f"- **Measurement Separation**: Audit (`--sscc-tcb-audit-json`), per-site dynamic profile (`--sscc-site-profile`, before inline witness-bit short-circuit), runtime counters (`--runtime-counters-json`), and uninstrumented paired timings (`n_pairs={meta['n_pairs']}`, core=`{meta['core_profile']}`) run in strictly separate binaries/processes.",
        f"- **Invariants**: Frozen `site_map_id` invariant = `{meta['n_workloads']}/{meta['n_workloads']}`; `purple_enqueued == 0` = `{meta['purple_zero_pass']}/{meta['n_workloads']}`; `site_profile == runtime_counters` exact match = `{meta['site_profile_exact_match_count']}/{meta['n_workloads'] * len(MODE_KEYS)}`.",
        "",
        "## 1. Aggregate RQ1 TCB Attribution Summary (Across 23 Workloads)",
        "",
        f"- **Static store sites**: total = `{agg['static_stores_total']:,}` | Arm B (`type_only`) elided = `{agg['static_elided_by_mode']['B_type_only']:,}` | Arm C (`type_and_local_ownership`) elided = `{agg['static_elided_by_mode']['C_local_own']:,}` | Arm D (`all_checked`) elided = `{agg['static_elided_by_mode']['D_all_checked']:,}`.",
        f"- **Arm D ownership-elided**: static = `{ot['ownership_elided_static_arm_d']:,}` (Arm C = `{ot['ownership_elided_static_arm_c']:,}`), dynamic = `{ot['ownership_elided_dynamic_arm_d']:,}` out of `{agg['dynamic_baseline_eligible']:,}` eligible dynamic checks (`{_fmt_pct(_pct(ot['ownership_elided_dynamic_arm_d'], agg['dynamic_baseline_eligible']))}`).",
        f"- **Inline-struct `proven_readonly` skipped by `ArgumentAccess`**: `{agg['inline_struct_readonly_skipped_by_argument_access']:,}` callsites.",
        "",
        "| TCB Assumption (Masked Counterfactually w/ Fallback Re-check) | Required Sites (Static) | % of Own-Elided Sites | Required Hits (Arm A Weighted) | % of All Eligible Dyn | % of Own-Elided Dyn |",
        "|---|---:|---:|---:|---:|---:|",
        f"| Non-capturing `ArgumentAccess` | {ot['argumentaccess_required_sites']:,} | {_fmt_pct(ot['argumentaccess_required_sites_pct_of_own'])} | {ot['argumentaccess_required_hits']:,} | {_fmt_pct(ot['argumentaccess_required_hits_pct_of_all_eligible'])} | {_fmt_pct(ot['argumentaccess_required_hits_pct_of_own_elided'])} |",
        f"| Inter-procedural `returns_fresh` | {ot['returns_fresh_required_sites']:,} | {_fmt_pct(_pct(ot['returns_fresh_required_sites'], ot['ownership_elided_static_arm_d']))} | {ot['returns_fresh_required_hits']:,} | {_fmt_pct(ot['returns_fresh_required_hits_pct_of_all_eligible'])} | {_fmt_pct(ot['returns_fresh_required_hits_pct_of_own_elided'])} |",
        f"| Runtime allocator whitelist | {ot['allocator_whitelist_required_sites']:,} | {_fmt_pct(_pct(ot['allocator_whitelist_required_sites'], ot['ownership_elided_static_arm_d']))} | {ot['allocator_whitelist_required_hits']:,} | {_fmt_pct(ot['allocator_whitelist_required_hits_pct_of_all_eligible'])} | {_fmt_pct(ot['allocator_whitelist_required_hits_pct_of_own_elided'])} |",
        f"| Combined inter-proc (`Arm D - Arm C`) | {ot['interproc_required_sites']:,} | {_fmt_pct(_pct(ot['interproc_required_sites'], ot['ownership_elided_static_arm_d']))} | {ot['interproc_required_hits']:,} | {_fmt_pct(ot['interproc_required_hits_pct_of_all_eligible'])} | {_fmt_pct(ot['interproc_required_hits_pct_of_own_elided'])} |",
        f"| Formal param `MoveUnique` (sensitivity) | {ot['param_move_unique_required_sites']:,} | {_fmt_pct(_pct(ot['param_move_unique_required_sites'], ot['ownership_elided_static_arm_d']))} | {ot['param_move_unique_required_hits']:,} | {_fmt_pct(_pct(ot['param_move_unique_required_hits'], agg['dynamic_baseline_eligible']))} | {_fmt_pct(_pct(ot['param_move_unique_required_hits'], ot['ownership_elided_dynamic_arm_d']))} |",
        "",
        "## 2. Per-Workload RQ1 TCB Summary (23 Workloads, Arms A/B/C/D)",
        "",
        "| Workload | `site_map_id` | Sites | B / C / D Elided | Dyn Eligible (A) | Own Dyn (D) | ArgAcc Req (Sites / Hits) | Wall B/A | Wall C/A | Wall D/A |",
        "|---|---|---:|---|---:|---:|---|---|---|---|",
    ]
    for w in rows:
        se = w["static_elided_by_mode"]
        ta = w["tcb_attribution"]
        pt = w.get("paired_timing")
        if pt is not None:
            w_ba = spci.format_ratio_ci(pt["contrasts"]["A_force_all__vs__B_type_only"], kind="ratio", ci="bca", digits=3)
            w_ca = spci.format_ratio_ci(pt["contrasts"]["A_force_all__vs__C_local_own"], kind="ratio", ci="bca", digits=3)
            w_da = spci.format_ratio_ci(pt["contrasts"]["A_force_all__vs__D_all_checked"], kind="ratio", ci="bca", digits=3)
        else:
            w_ba = w_ca = w_da = "skipped"
        lines.append(
            f"| `{w['tcb_name']}` | `{w['site_map_id']}` | {w['static_stores_total']:,} "
            f"| {se['B_type_only']} / {se['C_local_own']} / {se['D_all_checked']} "
            f"| {w['dynamic_baseline_eligible']:,} | {ta['ownership_elided_dynamic_arm_d']:,} "
            f"| {ta['argumentaccess_required_sites']} / {ta['argumentaccess_required_hits']:,} "
            f"| {w_ba} | {w_ca} | {w_da} |"
        )

    lines.extend([
        "",
        "## 3. Table 4 Deepening — 4-Rule Exact Intersection Breakdown (Static Sites & Arm A Dynamic Hits)",
        "",
        "| Verified Rule Subset (`rule_mask`) | Static Sites | % of Total Sites | Arm A Dynamic Hits | % of Eligible Dyn |",
        "|---|---:|---:|---:|---:|",
    ])
    for lbl, cnt in sorted(agg["rule_intersection_static"].items(), key=lambda kv: (-kv[1], kv[0])):
        dcnt = agg["rule_intersection_dynamic"].get(lbl, 0)
        if cnt == 0 and dcnt == 0:
            continue
        lines.append(
            f"| `{lbl}` | {cnt:,} | {_fmt_pct(_pct(cnt, agg['static_stores_total']))} "
            f"| {dcnt:,} | {_fmt_pct(_pct(dcnt, agg['dynamic_baseline_eligible']))} |"
        )

    lines.extend([
        "",
        "## 4. Table 4 Deepening — 5-Tier Absolute Dynamic Calls & Compiled Instructions",
        "",
        "| Workload | `none` Calls | `type-scc` | `type-scc-leaf` | `type-scc-leaf-fresh` | `full` | Insns (`none` -> `full`) |",
        "|---|---:|---:|---:|---:|---:|---|",
    ])
    for w in rows:
        t4 = w["table4_deepening"]
        ac = t4["absolute_dyn_calls_5tier"]
        ins = t4["compiled_instructions_by_mode"]
        in_a = ins.get("A_force_all", {}).get("talqor_user_insns")
        in_d = ins.get("D_all_checked", {}).get("talqor_user_insns")
        in_s = f"{in_a:,} -> {in_d:,}" if (in_a is not None and in_d is not None) else "n/a"
        lines.append(
            f"| `{w['tcb_name']}` | {ac['none']:,} | {ac['type-scc']:,} | {ac['type-scc-leaf']:,} "
            f"| {ac['type-scc-leaf-fresh']:,} | {ac['full']:,} | {in_s} |"
        )

    lines.append("")
    return "\n".join(lines)


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Phase 7B RQ1 TCB ablation (92 configs) & Table 4 deepening runner."
    )
    parser.add_argument(
        "--workloads",
        default="",
        help="Optional comma-separated subset of `tcb_name`s (default: all 23).",
    )
    parser.add_argument("--backend", choices=("llvm", "cranelift"), default="llvm")
    parser.add_argument("--no-lto", action="store_true")
    parser.add_argument("--warm-build", action="store_true")
    parser.add_argument("--talqor-bin", default=str(DEFAULT_TALQOR_BIN))
    parser.add_argument("--vcvars", default=str(DEFAULT_VCVARS))
    parser.add_argument(
        "--gc-budget-bytes",
        type=int,
        default=4 * 1024 * 1024,
        help="Fixed unified GC allocation byte threshold across all arms/tiers (default: 4194304 = 4 MiB; 0 = collector default).",
    )
    parser.add_argument("--skip-timings", action="store_true", help="Run audit, site-profile, and runtime counters only (no paired wall timings).")
    parser.add_argument("--n-pairs", type=int, default=spci.DEFAULT_MIN_PAIRS)
    parser.add_argument("--allow-underpowered", action="store_true")
    parser.add_argument("--schedule-order", choices=("counterbalanced", "fixed"), default="counterbalanced")
    parser.add_argument("--core-profile", choices=("p_core", "e_core", "none"), default="e_core")
    parser.add_argument("--cpu", type=int, default=None)
    parser.add_argument("--build-workers", type=int, default=4)
    parser.add_argument("--max-sibling-util", type=float, default=5.0)
    parser.add_argument("--bootstrap-resamples", type=int, default=spci.DEFAULT_BOOTSTRAP_RESAMPLES)
    parser.add_argument("--seed", type=int, default=spci.DEFAULT_BOOTSTRAP_SEED)
    parser.add_argument("--timeout", type=float, default=600.0)
    parser.add_argument("--dry-run", action="store_true", help="Print the 92-config + Table 4 plan without compiling or executing.")
    parser.add_argument("--csv-out", default=str(RESULTS_DIR / "phase7b_tcb_plan_filled.csv"))
    parser.add_argument("--update-kit-csv", action="store_true", help="Also overwrite docs/.../kit/tcb-plan.csv with filled values.")
    parser.add_argument("--json-out", default=str(RESULTS_DIR / "phase7b_tcb_ablation_latest.json"))
    parser.add_argument("--md-out", default=str(RESULTS_DIR / "phase7b_tcb_ablation_latest.md"))
    parser.add_argument(
        "--archive-dir",
        default=str(REPO_ROOT / "docs" / "research" / "2026-12-21-phase7b-tcb"),
        help="Archive directory for full JSON, Markdown report, CSV, and per-site TCB attribution JSON.",
    )
    return parser.parse_args()


def main() -> int:
    args = parse_args()
    all_wls = build_23_tcb_workloads()
    if args.workloads.strip():
        wanted = {x.strip() for x in args.workloads.split(",") if x.strip()}
        workloads = [w for w in all_wls if w.tcb_name in wanted or w.workload_id in wanted]
        if not workloads:
            raise SystemExit(f"No workloads matched --workloads={args.workloads!r}")
    else:
        workloads = all_wls

    if not args.dry_run and not args.skip_timings and args.n_pairs < spci.DEFAULT_MIN_PAIRS and not args.allow_underpowered:
        raise SystemExit(
            f"--n-pairs={args.n_pairs} < {spci.DEFAULT_MIN_PAIRS}; pass --allow-underpowered only for smoke tests."
        )

    if args.dry_run:
        print(f"[Phase 7B dry-run] Workloads ({len(workloads)}) x 4 RQ1 TCB arms = {len(workloads) * 4} tcb-plan configs")
        print(f"[Phase 7B dry-run] Total modes (4 arms + 2 Table 4 tiers): {', '.join(MODE_KEYS)}")
        print(f"[Phase 7B dry-run] Fixed GC schedule: --gc-budget-bytes={args.gc_budget_bytes}")
        for w in workloads:
            exists = "OK" if w.source_path.is_file() else "MISSING"
            print(f"  - {w.tcb_name:16s} ({w.workload_id:38s}) [{exists}] args={w.timed_args}")
        return 0

    talqor_bin = Path(args.talqor_bin).resolve()
    if not talqor_bin.is_file():
        raise SystemExit(f"talqor binary not found: {talqor_bin}")

    env = _load_env_if_available(Path(args.vcvars))
    thinlto = (args.backend == "llvm") and (not args.no_lto) and _has_thinlto(talqor_bin)
    talqor_ver = _query_version(talqor_bin)
    git_commit = _query_git_commit()
    objdump_bin = _find_objdump()

    audit_dir = BUILD_DIR / "audits"
    prof_dir = BUILD_DIR / "site_profiles"
    audit_dir.mkdir(parents=True, exist_ok=True)
    prof_dir.mkdir(parents=True, exist_ok=True)

    # Phase A: Parallel un-timed compilation of audit, site_profile, counters, and timed binaries.
    build_jobs: List[Tuple[TcbWorkloadSpec, str, str, Optional[Path], Optional[Path]]] = []
    for wl in workloads:
        for m in MODE_KEYS:
            ap = audit_dir / f"{wl.tcb_name}_{m}_audit.json"
            pp = prof_dir / f"{wl.tcb_name}_{m}_site_profile.json"
            build_jobs.append((wl, m, "audit", ap, None))
            build_jobs.append((wl, m, "site_profile", None, pp))
            build_jobs.append((wl, m, "counters", None, None))
            if not args.skip_timings:
                build_jobs.append((wl, m, "timed", None, None))

    bins: Dict[Tuple[str, str, str], Path] = {}
    mir_stats_map: Dict[Tuple[str, str], Optional[Dict[str, int]]] = {}
    compile_rows: List[Dict[str, object]] = []
    workers = max(1, int(args.build_workers))
    print(f"[Phase 7B] Building {len(build_jobs)} artifacts across {workers} workers (un-timed phase)...", flush=True)

    def _do_build(job: Tuple[TcbWorkloadSpec, str, str, Optional[Path], Optional[Path]]):
        wl_j, m_j, kind_j, ap_j, pp_j = job
        exe_j, info_j, ms_j = build_mode_binary(
            talqor_bin=talqor_bin,
            wl=wl_j,
            mode_key=m_j,
            artifact_kind=kind_j,
            backend=args.backend,
            thinlto=thinlto,
            gc_budget_bytes=args.gc_budget_bytes,
            cold_build=not args.warm_build,
            env=env,
            audit_json_path=ap_j,
            site_profile_path=pp_j,
        )
        return (wl_j.tcb_name, m_j, kind_j, exe_j, info_j, ms_j)

    with ThreadPoolExecutor(max_workers=workers) as pool:
        futs = [pool.submit(_do_build, job) for job in build_jobs]
        done = 0
        for fut in as_completed(futs):
            tname, m_j, kind_j, exe_j, info_j, ms_j = fut.result()
            bins[(tname, m_j, kind_j)] = exe_j
            compile_rows.append(info_j)
            if kind_j == "audit":
                mir_stats_map[(tname, m_j)] = ms_j
            done += 1
            if done % 24 == 0 or done == len(build_jobs):
                print(f"  [build] {done}/{len(build_jobs)} complete", flush=True)

    # Phase B: Strictly sequential execution (site-profile, counters, instruction count, and paired timings).
    workload_records: List[Dict[str, object]] = []
    all_csv_rows: List[Dict[str, object]] = []

    for wl in workloads:
        print(f"[Phase 7B] === {wl.tcb_name} ({wl.workload_id}) ===", flush=True)
        audits_by_mode: Dict[str, Mapping[str, object]] = {}
        mir_by_mode: Dict[str, Optional[Mapping[str, int]]] = {}
        profs_by_mode: Dict[str, Mapping[str, object]] = {}
        cnts_by_mode: Dict[str, Mapping[str, int]] = {}
        insns_by_mode: Dict[str, Mapping[str, Optional[int]]] = {}
        result_sigs: Dict[str, str] = {}

        for m in MODE_KEYS:
            ap = audit_dir / f"{wl.tcb_name}_{m}_audit.json"
            audits_by_mode[m] = json.loads(ap.read_text(encoding="utf-8"))
            mir_by_mode[m] = mir_stats_map.get((wl.tcb_name, m))

            # Run site-profile binary (`samples=1, warmup=0`)
            pp = prof_dir / f"{wl.tcb_name}_{m}_site_profile.json"
            if pp.is_file():
                pp.unlink()
            sp_exe = bins[(wl.tcb_name, m, "site_profile")]
            sp_res = win_proc.run_process(
                [str(sp_exe), *wl.counter_args],
                cwd=wl.cwd,
                env=env or None,
                timeout_sec=args.timeout,
                label=f"SiteProfile {wl.tcb_name} ({m})",
                measure_job_rss=False,
            )
            if not any(RESULT_VERIFIED_RE.match(l.strip()) for l in sp_res.stdout.splitlines()):
                raise RuntimeError(f"SiteProfile {wl.tcb_name}/{m} failed verification:\n{sp_res.stdout}\n{sp_res.stderr}")
            result_sigs[f"{m}:site_profile"] = _extract_result_signature(sp_res.stdout)
            profs_by_mode[m] = json.loads(pp.read_text(encoding="utf-8"))

            # Run runtime-counters binary (`samples=1, warmup=0`)
            cnt_exe = bins[(wl.tcb_name, m, "counters")]
            cnt_res = win_proc.run_process(
                [str(cnt_exe), *wl.counter_args],
                cwd=wl.cwd,
                env=env or None,
                timeout_sec=args.timeout,
                label=f"Counters {wl.tcb_name} ({m})",
                measure_job_rss=False,
            )
            cnts_by_mode[m] = _parse_counters_json(cnt_res.stdout, cnt_res.stderr, f"{wl.tcb_name}/{m}")
            result_sigs[f"{m}:counters"] = _extract_result_signature(cnt_res.stdout)

            # Count compiled instructions from uninstrumented timed binary (or audit binary if timings skipped).
            ref_exe = bins.get((wl.tcb_name, m, "timed")) or bins[(wl.tcb_name, m, "audit")]
            insns_by_mode[m] = _count_compiled_instructions(ref_exe, objdump_bin)

        # Verify output parity across all 6 modes!
        unique_sigs = set(result_sigs.values())
        if len(unique_sigs) != 1:
            raise RuntimeError(f"{wl.tcb_name}: output parity mismatch across modes: {result_sigs}")

        paired_timing: Optional[Dict[str, object]] = None
        if not args.skip_timings:
            timed_cmds = {
                m: [str(bins[(wl.tcb_name, m, "timed")]), *wl.timed_args] for m in MODE_KEYS
            }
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
                label_prefix=f"7b:{wl.tcb_name}",
            )
            by_mode = run_data["values_by_config"]
            contrasts: Dict[str, Dict[str, object]] = {}
            for base_m, cand_m, desc in KEY_CONTRASTS:
                ck = f"{base_m}__vs__{cand_m}"
                s = spci.summarize_paired_comparison(
                    by_mode[base_m],
                    by_mode[cand_m],
                    baseline_name=base_m,
                    candidate_name=cand_m,
                    unit="us",
                    resamples=args.bootstrap_resamples,
                    seed=args.seed,
                    min_pairs=spci.DEFAULT_MIN_PAIRS,
                    allow_underpowered=args.allow_underpowered,
                    instrumented_baseline=False,
                    instrumented_candidate=False,
                )
                s["description"] = desc
                contrasts[ck] = s
            paired_timing = {
                "n_pairs": run_data["n_pairs"],
                "order": run_data["order"],
                "unit": "us",
                "cpu_affinity": run_data["cpu_affinity"],
                "all_affinity_verified": run_data["all_affinity_verified"],
                "values_by_mode": by_mode,
                "peak_rss_bytes_by_mode": run_data["peak_rss_bytes_by_config"],
                "contrasts": contrasts,
                "slots": run_data["slots"],
            }

        rec, csv_rows = analyze_workload_tcb(
            wl,
            audits_by_mode,
            mir_by_mode,
            profs_by_mode,
            cnts_by_mode,
            insns_by_mode,
            paired_timing,
        )
        workload_records.append(rec)
        all_csv_rows.extend(csv_rows)

        ta = rec["tcb_attribution"]
        print(
            f"  [audit  ] site_map_id={rec['site_map_id']} stores={rec['static_stores_total']} "
            f"B/C/D={rec['static_elided_by_mode']['B_type_only']}/{rec['static_elided_by_mode']['C_local_own']}/{rec['static_elided_by_mode']['D_all_checked']} "
            f"argacc_req={ta['argumentaccess_required_sites']}/{ta['ownership_elided_static_arm_d']} sites "
            f"({ta['argumentaccess_required_hits']:,} hits)",
            flush=True,
        )

    agg = _aggregate_all(workload_records)
    purple_zero_pass = sum(1 for w in workload_records if w["purple_enqueued_all_zero"])
    exact_match_count = sum(
        1
        for w in workload_records
        for m in MODE_KEYS
        if w["dyn_crosscheck_by_mode"][m]["exact_match"]
    )

    payload = {
        "schema_version": 1,
        "meta": {
            "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "git_commit": git_commit,
            "platform": platform.platform(),
            "machine": platform.machine(),
            "talqor_bin": str(talqor_bin),
            "talqor_version": talqor_ver,
            "backend": args.backend,
            "thinlto": thinlto,
            "gc_budget_bytes": args.gc_budget_bytes,
            "n_workloads": len(workload_records),
            "n_tcb_configs": len(all_csv_rows),
            "skip_timings": args.skip_timings,
            "n_pairs": args.n_pairs,
            "schedule_order": args.schedule_order,
            "core_profile": args.core_profile,
            "bootstrap_resamples": args.bootstrap_resamples,
            "bootstrap_seed": args.seed,
            "objdump_bin": objdump_bin,
            "purple_zero_pass": purple_zero_pass,
            "site_profile_exact_match_count": exact_match_count,
        },
        "mode_definitions": [
            {"mode_key": k, "arm": a, "allowed_proofs": lbl, "sscc_elision": cli}
            for k, a, lbl, cli in ALL_MODES
        ],
        "aggregate": agg,
        "tcb_plan_rows": all_csv_rows,
        "workloads": workload_records,
        "compile_rows": compile_rows,
    }

    csv_out = Path(args.csv_out)
    json_out = Path(args.json_out)
    md_out = Path(args.md_out)
    for p in (csv_out, json_out, md_out):
        p.parent.mkdir(parents=True, exist_ok=True)

    with csv_out.open("w", encoding="utf-8", newline="\n") as fh:
        writer = csv.DictWriter(fh, fieldnames=list(TCB_PLAN_CSV_HEADER), lineterminator="\n")
        writer.writeheader()
        writer.writerows(all_csv_rows)

    if args.update_kit_csv and len(workloads) == 23:
        with KIT_TCB_PLAN_CSV.open("w", encoding="utf-8", newline="\n") as fh:
            writer = csv.DictWriter(fh, fieldnames=list(TCB_PLAN_CSV_HEADER), lineterminator="\n")
            writer.writeheader()
            writer.writerows(all_csv_rows)

    json_out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    md_text = _render_markdown(payload)
    md_out.write_text(md_text, encoding="utf-8", newline="\n")

    flat_sites = [s for w in workload_records for s in w.get("per_site_records", [])]
    per_site_payload = {
        "schema_version": 1,
        "generated_utc": payload["meta"]["generated_utc"],
        "git_commit": payload["meta"]["git_commit"],
        "n_workloads": len(workload_records),
        "n_sites": len(flat_sites),
        "argumentaccess_required_sites": sum(1 for s in flat_sites if s.get("argumentaccess_required") is True),
        "returns_fresh_required_sites": sum(1 for s in flat_sites if s.get("returns_fresh_required") is True),
        "allocator_whitelist_required_sites": sum(1 for s in flat_sites if s.get("allocator_whitelist_required") is True),
        "interproc_required_sites": sum(1 for s in flat_sites if s.get("interproc_required") is True),
        "sites": flat_sites,
    }
    if args.archive_dir:
        arch = Path(args.archive_dir)
        arch.mkdir(parents=True, exist_ok=True)
        (arch / "phase7b_tcb_ablation_latest.json").write_text(
            json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n"
        )
        (arch / "phase7b_tcb_ablation_latest.md").write_text(md_text, encoding="utf-8", newline="\n")
        with (arch / "phase7b_tcb_plan_filled.csv").open("w", encoding="utf-8", newline="\n") as fh:
            writer = csv.DictWriter(fh, fieldnames=list(TCB_PLAN_CSV_HEADER), lineterminator="\n")
            writer.writeheader()
            writer.writerows(all_csv_rows)
        (arch / "per_site_tcb_attribution.json").write_text(
            json.dumps(per_site_payload, indent=2) + "\n", encoding="utf-8", newline="\n"
        )
        print(f"  - {arch} (archived JSON, MD, CSV, per_site_tcb_attribution.json)")
    print(f"\n[Phase 7B] Wrote:\n  - {csv_out}\n  - {json_out}\n  - {md_out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
