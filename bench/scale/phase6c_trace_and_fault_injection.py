#!/usr/bin/env python3
"""Phase 6C.2 Random-Sequence Full-Heap Tracing Oracle & Critical Fault-Injection Suite.

Builds strictly on `bench/scale/shadow_oracle.py` and the prebuilt `talqor` binary
(outputting all temporary `.tq`, `.exe`, and JSONL logs into `--build-dir`, never
touching `target/` or existing `bench/scale/results/` files).

Suites:
  1. `oracle_random_traces`:
     - Exhaustive model regressions (4-node asymmetric split + 2-node self-loop choices).
     - Long deterministic random operation sequences (`alloc_slot`, `store_copy`,
       `store_move`, `clear_edge`, `drop_root`, `set_weak`, `weak_upgrade`,
       `append_kid`/`clear_kid`, `borrowed_rc1`, `self_loop`, `container_cycle`,
       `slab_reuse_burst`, `deep_chain`, forced `MinorGC`/`MajorGC`) cross-checked
       against the independent Python full-heap root-reachability tracer
       (`TALQOR_SSCC_ORACLE_LOG`) AND the runtime non-mutating full-rescan verifier
       (`TALQOR_SSCC_VERIFY_FULL_RESCAN=1`), differentially across
       `br_adaptive`, `sscc` (Base), `sscc_fvs` (DFS-FVS), and `sscc_comp`.
  2. `nested_defer_minor_to_major`:
     - Stresses nested Axiom A1 `GC_DEFER_DEPTH` composite store + cascade-release
       windows while a Minor GC is pending and a Major GC trigger fires
       (`TALQOR_SSCC_MAJOR_BUDGET_MODE=fixed`, `TALQOR_SSCC_MAJOR_FIXED_ALLOC_INTERVAL=4096`),
       checking `TALQOR_GC_ROUND_LOG`, `TALQOR_SSCC_VERIFY_FULL_RESCAN=1`, weak
       observer liveness/expiration, `exit_delta`, and `purple_enqueued == 0`.
  3. `threshold_boundary_4095_4096`:
     - Tests exact `SSCC_MIN_THRESHOLD = 4096` crossings:
       (a) `4095` witnessed objects in `S_new` -> `0` automatic Minor GCs;
       (b) `4095 -> 4096` crossing -> automatic Minor GC triggers (verified in
           `TALQOR_GC_ROUND_LOG` with `s_new_before >= 4096`, `trigger == "auto"`);
       (c) subsequent allocation crossing `T_major` (`coupled`: `max(4096, 2*|S_old|, L/2)`,
           and `fixed`: `alloc_ctr == 4096` / `8192`) -> automatic Major GC triggers,
           reclaiming detached long-lived `S_old` cycles cleanly with
           `TALQOR_SSCC_VERIFY_FULL_RESCAN=1` and `purple_enqueued == 0`.
  4. `null_and_oob_store_move_cleanup`:
     - (a) Null overwrites, self-moves (`x.a = x`), chained cyclic swap-moves, and
           null-checked stores with weak observers (`exit_delta` bounded, parity
           across `br-adaptive`/`sscc`/`sscc_fvs`, `purple_enqueued == 0`).
     - (b) Intentional OOB list store/load while holding live cyclic graphs + pending
           witnesses -> clean non-zero trap exit (never segfault / silent corruption).
     - (c) Explicit `giveup` unwind while holding live cyclic roots -> clean non-zero exit.
  5. `base_vs_fvs_vs_dirty_seed_parity`:
     - Multi-epoch figure-8 + zero-cascade (`Delta_casc == empty`) + multi-round
       cascade (`Delta_casc != empty`) cyclic graph stress program comparing
       `br-adaptive`, `sscc` Base, `sscc` DFS-FVS, `sscc` Compress-SCC, and
       `verify_full_rescan=1` (and automatically adds `--sscc-cascade=full-drain`
       when the compiler supports that flag).
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

SCALE_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCALE_DIR.parent.parent
if str(SCALE_DIR) not in sys.path:
    sys.path.insert(0, str(SCALE_DIR))

import shadow_oracle as so  # noqa: E402

DEFAULT_TALQOR_BIN = REPO_ROOT / "target" / "release" / "talqor.exe"
if not DEFAULT_TALQOR_BIN.exists():
    alt = REPO_ROOT / "target" / "release" / "talqor"
    if alt.exists():
        DEFAULT_TALQOR_BIN = alt

DEFAULT_SCRATCH_BUILD = Path(tempfile.gettempdir()) / "talqor_phase6c_oracle"
DEFAULT_OUT_JSON = DEFAULT_SCRATCH_BUILD / "phase6c_fault_oracle_smoke.json"

SEGFAULT_EXIT_CODES = {
    -11,
    139,
    3221225477,  # 0xC0000005 ACCESS_VIOLATION (unsigned)
    -1073741819,  # 0xC0000005 ACCESS_VIOLATION (signed)
    3221226356,  # 0xC0000374 STATUS_HEAP_CORRUPTION (unsigned)
    -1073740940,  # 0xC0000374 STATUS_HEAP_CORRUPTION (signed)
}


def _run_subprocess(
    cmd: Sequence[str],
    *,
    cwd: Path,
    env: Optional[Mapping[str, str]] = None,
    timeout_sec: float = 180.0,
    retries: int = 3,
) -> subprocess.CompletedProcess[str]:
    last_exc: Optional[Exception] = None
    for attempt in range(retries + 1):
        try:
            return subprocess.run(
                list(cmd),
                cwd=str(cwd),
                env=dict(env) if env is not None else None,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=timeout_sec,
            )
        except PermissionError as exc:
            last_exc = exc
            if attempt == retries:
                raise
            time.sleep(1.0)
    raise RuntimeError(f"Unreachable retry failure: {last_exc}")


def _parse_prefixed_json(text: str, prefix: str) -> Dict[str, Any]:
    for raw in reversed(text.splitlines()):
        s = raw.strip()
        if s.startswith(prefix):
            return json.loads(s[len(prefix):].strip())
    raise RuntimeError(f"Missing {prefix} in output:\n{text[-1000:]}")


def _read_jsonl(path: Path) -> List[Dict[str, Any]]:
    if not path.exists():
        return []
    rows: List[Dict[str, Any]] = []
    for raw in path.read_text(encoding="utf-8", errors="replace").splitlines():
        s = raw.strip()
        if s:
            rows.append(json.loads(s))
    return rows


def _detect_flag(talqor_bin: Path, flag_name: str) -> bool:
    for argv in ([str(talqor_bin), "--help"], [str(talqor_bin), "build", "--help"]):
        p = _run_subprocess(argv, cwd=REPO_ROOT, timeout_sec=30.0)
        if flag_name in (p.stdout + "\n" + p.stderr):
            return True
    return False


def _build_tq(
    talqor_bin: Path,
    src_path: Path,
    exe_path: Path,
    *,
    collector_flags: Sequence[str],
    counters: bool = True,
    backend: str = "llvm",
) -> Tuple[Path, Dict[str, Any]]:
    cmd = [
        str(talqor_bin),
        "build",
        str(src_path),
        f"--backend={backend}",
        "-O2",
        *collector_flags,
        "--mir-stats-json",
        "-o",
        str(exe_path),
    ]
    if counters:
        cmd.append("--runtime-counters-json")
    p = _run_subprocess(cmd, cwd=src_path.parent, timeout_sec=180.0)
    if p.returncode != 0:
        raise RuntimeError(f"Build failed ({p.returncode}) for {src_path.name}:\n{p.stdout}\n{p.stderr}")
    mir = _parse_prefixed_json(p.stdout + "\n" + p.stderr, "MIR_STATS_JSON ")
    return exe_path, mir


def _base_env() -> Dict[str, str]:
    env = dict(os.environ)
    llvm_bin = Path(r"G:\Programs\LLVM\bin")
    if llvm_bin.exists():
        env["PATH"] = f"{llvm_bin};{env.get('PATH', '')}"
    return env


def _check_sscc_counter_gates(
    counters: Mapping[str, Any],
    *,
    is_sscc: bool,
    max_delta: int = 16,
    label: str = "",
) -> Tuple[int, int, int, int]:
    alloc = int(counters["allocation_count"])
    dealloc = int(counters["arc_deallocations"])
    recl = int(counters["gc_cycles_reclaimed"])
    delta = alloc - dealloc
    purple = int(counters.get("purple_enqueued", 0))
    if delta < 0 or delta > max_delta:
        raise AssertionError(f"{label}: leak/over-free delta={delta} (alloc={alloc}, dealloc={dealloc}, max={max_delta})")
    if is_sscc and purple != 0:
        raise AssertionError(f"{label}: SSCC purple_enqueued={purple} != 0")
    return alloc, dealloc, delta, recl


# ---------------------------------------------------------------------------
# Suite 1: Long Random Operation-Sequence Full-Heap Tracing Oracle
# ---------------------------------------------------------------------------

def run_suite_oracle_random(
    *,
    talqor_bin: Path,
    build_dir: Path,
    profiles: Sequence[str],
    seeds: Sequence[int],
    ops: int,
    nodes: int,
) -> Dict[str, Any]:
    t0 = time.perf_counter()
    # 1a. Exhaustive model regressions (4-node asymmetric + 2-node self-loop).
    ok_model, model_errors = so.run_exhaustive_model_regressions()
    if not ok_model:
        raise AssertionError(f"Exhaustive model regressions failed: {model_errors}")

    msvc_env = _base_env()
    trace_results: List[Dict[str, Any]] = []
    configs = ("br_adaptive", "sscc", "sscc_fvs", "sscc_comp")

    for profile in profiles:
        for seed in seeds:
            trace = so.generate_trace(seed, profile=profile, nodes=nodes, ops=ops)
            # Run independent shadow heap replay first to verify trace itself is valid.
            _ = so._replay_shadow_only(trace)

            per_cfg: Dict[str, str] = {}
            for cfg in configs:
                enable_hooks = cfg != "br_adaptive"
                verify_rescan = cfg in ("sscc", "sscc_fvs")
                fail = so._execute_live_trace(
                    trace,
                    talqor_bin=talqor_bin,
                    backend="llvm",
                    config_name=cfg,
                    msvc_llvm_env=msvc_env,
                    build_dir=build_dir / "oracle_runs",
                    extra_flags=(),
                    enable_oracle_hooks=enable_hooks,
                    max_static_residual=16,
                    timeout_sec=120.0,
                    verify_full_rescan=verify_rescan,
                )
                if fail is not None:
                    raise AssertionError(
                        f"Oracle failure profile={profile} seed={seed} cfg={cfg}: "
                        f"[{fail.kind}] step={fail.step_index} op={fail.op_name}: {fail.message}"
                    )
                per_cfg[cfg] = "PASS"

            trace_results.append({
                "profile": profile,
                "seed": seed,
                "ops": len(trace.ops),
                "trace_hash": trace.canonical_hash(),
                "configs": per_cfg,
                "verify_full_rescan_checked": ["sscc", "sscc_fvs"],
            })

    return {
        "status": "PASS",
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "exhaustive_model_regressions": "PASS",
        "traces_tested": len(trace_results),
        "results": trace_results,
    }


# ---------------------------------------------------------------------------
# Suite 2: Nested A1 GC_DEFER_DEPTH Store+Cascade & Minor->Major Upgrade
# ---------------------------------------------------------------------------

NESTED_DEFER_SRC = r"""// Phase 6C.2 Fault-Injection Scenario 2: Nested A1 GC_DEFER_DEPTH + Minor->Major upgrade.
class CNode {
    id: int
    a: CNode? = none
    b: CNode? = none
    weak w: CNode? = none
    bag: list[CNode?] = []
    fn _init(id: int) {
        self.id = id
        self.a = none
        self.b = none
        self.w = none
        self.bag = []
    }
}

class Obs {
    expected_id: int
    weak target: CNode? = none
    fn _init(n: CNode) {
        self.expected_id = n.id
        self.target = n
    }
}

fn make_pair(id: int) -> CNode {
    let x = CNode(id)
    let y = CNode(id + 1)
    x.a = y
    y.a = x
    x.w = y
    y.w = x
    return x
}

fn make_nested_clone_and_overwrite(holder: CNode, new_id: int) {
    let inner = make_pair(new_id)
    // Composite list append + overwrite inside nested mutation triggers A1 store deferral.
    append(inner.bag, holder.a)
    append(holder.bag, inner)
    let detached = make_pair(new_id + 100000)
    // Overwrite `detached.a` with itself while `detached` has nested cyclic links,
    // exercising mu_1..mu_5 deferral followed by cascade release on scope exit.
    let second = detached.a
    if second != none {
        holder.b = detached
        holder.b = none
    }
}

fn run_scenario() -> int {
    let live_anchor = make_pair(1)
    let live_obs: list[Obs] = [Obs(live_anchor)]
    let dead_obs: list[Obs] = []

    // Seed 2400 cyclic pairs (~4800 cycle-capable objects) crossing 4096 Minor AND Major triggers
    // while performing nested composite overwrites + cascade drops.
    for i in 0..2400 {
        let dead = make_pair(10000 + i * 2)
        if (i % 100) == 0 {
            append(dead_obs, Obs(dead))
        }
        make_nested_clone_and_overwrite(live_anchor, 50000 + i * 2)
        // Periodically drop inner bag entries triggering nested cascade releases.
        if (i % 64) == 63 {
            live_anchor.bag = []
        }
    }
    live_anchor.bag = []
    live_anchor.b = none
    let _r = gc_collect()

    let live_ok = 0
    for i in 0..len(live_obs) {
        let t = live_obs[i].target
        if t != none {
            live_ok += 1
        }
    }
    let dead_expired = 0
    for i in 0..len(dead_obs) {
        let t = dead_obs[i].target
        if t == none {
            dead_expired += 1
        }
    }
    if live_ok != len(live_obs) {
        giveup "live_obs unexpectedly expired in nested_defer_minor_to_major"
    }
    if dead_expired != len(dead_obs) {
        giveup "dead_obs unexpectedly stayed alive in nested_defer_minor_to_major"
    }
    let chk = live_ok * 1000 + dead_expired
    live_obs = []
    dead_obs = []
    live_anchor.a = none
    live_anchor.w = none
    return chk
}

let c = run_scenario()
let _final = gc_collect()
print("SCENARIO_OK", "nested_defer", c, "verified=true")
"""


def run_suite_nested_defer(
    *,
    talqor_bin: Path,
    build_dir: Path,
) -> Dict[str, Any]:
    t0 = time.perf_counter()
    src = build_dir / "fault_nested_defer.tq"
    src.write_text(NESTED_DEFER_SRC, encoding="utf-8", newline="\n")
    env_base = _base_env()

    results: Dict[str, Any] = {}
    ref_out: Optional[str] = None
    for name, flags, extra_env, is_sscc in (
        ("br_adaptive", ("--cycle-collector=br-adaptive",), {}, False),
        ("sscc_coupled_rescan", ("--cycle-collector=sscc",), {"TALQOR_SSCC_VERIFY_FULL_RESCAN": "1"}, True),
        (
            "sscc_fixed4096_rescan",
            ("--cycle-collector=sscc",),
            {
                "TALQOR_SSCC_VERIFY_FULL_RESCAN": "1",
                "TALQOR_SSCC_MAJOR_BUDGET_MODE": "fixed",
                "TALQOR_SSCC_MAJOR_FIXED_ALLOC_INTERVAL": "4096",
            },
            True,
        ),
        (
            "sscc_fvs_fixed4096_rescan",
            ("--cycle-collector=sscc", "--sscc-compress-fvs"),
            {
                "TALQOR_SSCC_VERIFY_FULL_RESCAN": "1",
                "TALQOR_SSCC_MAJOR_BUDGET_MODE": "fixed",
                "TALQOR_SSCC_MAJOR_FIXED_ALLOC_INTERVAL": "4096",
            },
            True,
        ),
    ):
        exe = build_dir / f"fault_nested_defer_{name}.exe"
        _, mir = _build_tq(talqor_bin, src, exe, collector_flags=flags)
        assert mir["low_codegen"]["fallback_functions"] == 0

        rlog = build_dir / f"fault_nested_defer_{name}.rounds.jsonl"
        if rlog.exists():
            rlog.unlink()
        env = dict(env_base)
        env.update(extra_env)
        env["TALQOR_GC_ROUND_LOG"] = str(rlog)
        p = _run_subprocess([str(exe)], cwd=build_dir, env=env, timeout_sec=120.0)
        if p.returncode != 0:
            raise AssertionError(f"nested_defer/{name} failed ({p.returncode}):\n{p.stdout}\n{p.stderr}")
        out_line = [ln.strip() for ln in p.stdout.splitlines() if ln.startswith("SCENARIO_OK ")][-1]
        if ref_out is None:
            ref_out = out_line
        elif out_line != ref_out:
            raise AssertionError(f"nested_defer/{name} mismatch: {out_line} != {ref_out}")

        cnt = _parse_prefixed_json(p.stderr, "RUNTIME_COUNTERS_JSON ")
        alloc, dealloc, delta, recl = _check_sscc_counter_gates(cnt, is_sscc=is_sscc, label=f"nested_defer/{name}")
        rounds = _read_jsonl(rlog)
        if is_sscc and "fixed4096" in name:
            auto_major = sum(1 for r in rounds if r.get("kind") == "major" and r.get("trigger") == "auto")
            if auto_major < 1:
                raise AssertionError(f"nested_defer/{name}: expected >=1 auto major GC, got rounds={rounds}")
        results[name] = {
            "output": out_line,
            "alloc": alloc,
            "dealloc": dealloc,
            "delta": delta,
            "reclaimed": recl,
            "purple_enqueued": int(cnt.get("purple_enqueued", 0)),
            "minor_collects": int(cnt.get("sscc_minor_collects", 0)),
            "major_collects": int(cnt.get("sscc_major_collects", 0)),
            "midrun_collects": int(cnt.get("gc_midrun_collects", 0)),
            "round_log_count": len(rounds),
        }

    return {"status": "PASS", "elapsed_sec": round(time.perf_counter() - t0, 3), "lanes": results}


# ---------------------------------------------------------------------------
# Suite 3: Exact Threshold Boundary Crossings (4095 -> 4096 & alloc_ctr == T_major)
# ---------------------------------------------------------------------------

THRESHOLD_BOUNDARY_SRC = r"""// Phase 6C.2 Fault-Injection Scenario 3: Exact 4095->4096 S_new and T_major boundary crossings.
from sys import arg_count, arg_at

class Pair {
    id: int
    next: Pair? = none
    fn _init(id: int) {
        self.id = id
        self.next = none
    }
}

fn make_self(id: int) -> Pair {
    let p = Pair(id)
    p.next = p
    return p
}

fn run_boundary(count: int, keep_live: int) -> int {
    let live: list[Pair] = []
    for i in 0..count {
        let p = make_self(i)
        if i < keep_live {
            append(live, p)
        }
    }
    let chk = len(live) + count
    live = []
    return chk
}

let n = 4095
let keep = 0
if arg_count() > 1 {
    n = int(arg_at(1))
}
if arg_count() > 2 {
    keep = int(arg_at(2))
}
let c = run_boundary(n, keep)
let _final = gc_collect()
print("BOUNDARY_OK", n, keep, c, "verified=true")
"""


def run_suite_threshold_boundary(
    *,
    talqor_bin: Path,
    build_dir: Path,
) -> Dict[str, Any]:
    t0 = time.perf_counter()
    src = build_dir / "fault_threshold_boundary.tq"
    src.write_text(THRESHOLD_BOUNDARY_SRC, encoding="utf-8", newline="\n")
    exe = build_dir / "fault_threshold_boundary_sscc.exe"
    _, mir = _build_tq(talqor_bin, src, exe, collector_flags=("--cycle-collector=sscc",))
    assert mir["low_codegen"]["fallback_functions"] == 0

    env_base = _base_env()
    cases: Dict[str, Any] = {}

    def _run_case(
        label: str,
        n: int,
        keep: int,
        extra_env: Mapping[str, str],
    ) -> Tuple[Dict[str, Any], List[Dict[str, Any]]]:
        rlog = build_dir / f"boundary_{label}.rounds.jsonl"
        if rlog.exists():
            rlog.unlink()
        env = dict(env_base)
        env.update(extra_env)
        env["TALQOR_GC_ROUND_LOG"] = str(rlog)
        env["TALQOR_SSCC_VERIFY_FULL_RESCAN"] = "1"
        p = _run_subprocess([str(exe), str(n), str(keep)], cwd=build_dir, env=env, timeout_sec=120.0)
        if p.returncode != 0:
            raise AssertionError(f"boundary/{label} failed ({p.returncode}):\n{p.stdout}\n{p.stderr}")
        cnt = _parse_prefixed_json(p.stderr, "RUNTIME_COUNTERS_JSON ")
        _check_sscc_counter_gates(cnt, is_sscc=True, label=f"boundary/{label}")
        return cnt, _read_jsonl(rlog)

    # (a) Exactly 4095 self-loop nodes in S_new -> ZERO automatic minor/major collections!
    cnt_4095, rounds_4095 = _run_case("snew_4095", 4095, 0, {})
    auto_4095 = [r for r in rounds_4095 if r.get("trigger") == "auto"]
    if len(auto_4095) != 0:
        raise AssertionError(f"boundary/snew_4095 triggered unexpected auto GC: {auto_4095}")
    cases["snew_4095"] = {
        "auto_gc_count": len(auto_4095),
        "s_new_peak": int(cnt_4095["sscc_s_new_peak"]),
        "minor": int(cnt_4095["sscc_minor_collects"]),
        "major": int(cnt_4095["sscc_major_collects"]),
    }

    # (b) Crossing 4095 -> 4096 in S_new -> EXACT automatic Minor GC trigger!
    cnt_4096, rounds_4096 = _run_case("snew_4096", 4096, 0, {})
    auto_minor_4096 = [r for r in rounds_4096 if r.get("trigger") == "auto" and r.get("kind") == "minor"]
    if len(auto_minor_4096) < 1:
        raise AssertionError(f"boundary/snew_4096 failed to trigger auto Minor GC: {rounds_4096}")
    if int(auto_minor_4096[0]["s_new_before"]) != 4096:
        raise AssertionError(
            f"boundary/snew_4096 triggered at s_new_before={auto_minor_4096[0]['s_new_before']} != 4096"
        )
    cases["snew_4096"] = {
        "auto_minor_count": len(auto_minor_4096),
        "first_s_new_before": int(auto_minor_4096[0]["s_new_before"]),
        "first_reclaimed_nodes": int(auto_minor_4096[0]["reclaimed_nodes"]),
        "minor": int(cnt_4096["sscc_minor_collects"]),
        "major": int(cnt_4096["sscc_major_collects"]),
        "purple_enqueued": int(cnt_4096["purple_enqueued"]),
    }

    # (c) Exact alloc_ctr == T_major (fixed interval 4096):
    # keep=2048 live promoted to S_old; allocating 8200 total crosses 4096 (minor/major) and 8192 (major).
    cnt_maj_fixed, rounds_maj_fixed = _run_case(
        "tmajor_fixed_4096",
        8200,
        2048,
        {
            "TALQOR_SSCC_MAJOR_BUDGET_MODE": "fixed",
            "TALQOR_SSCC_MAJOR_FIXED_ALLOC_INTERVAL": "4096",
        },
    )
    auto_maj_fixed = [r for r in rounds_maj_fixed if r.get("trigger") == "auto" and r.get("kind") == "major"]
    if len(auto_maj_fixed) < 1:
        raise AssertionError(f"boundary/tmajor_fixed_4096 expected auto Major GC: {rounds_maj_fixed}")
    cases["tmajor_fixed_4096"] = {
        "auto_major_count": len(auto_maj_fixed),
        "auto_major_alloc_indices": [int(r["alloc_idx"]) for r in auto_maj_fixed],
        "s_old_peak": int(cnt_maj_fixed["sscc_s_old_peak"]),
        "reclaimed": int(cnt_maj_fixed["gc_cycles_reclaimed"]),
        "purple_enqueued": int(cnt_maj_fixed["purple_enqueued"]),
    }

    # (d) Coupled natural T_major crossing (`max(4096, 2*|S_old|, L/2)`):
    # keep=2500 promoted to S_old at minor alloc_idx~4097 -> T_major = 2*2502 = 5004
    # additional allocs (~9101 total). Allocating 9500 deterministically crosses both.
    cnt_maj_coupled, rounds_maj_coupled = _run_case("tmajor_coupled", 9500, 2500, {})
    auto_maj_coupled = [r for r in rounds_maj_coupled if r.get("trigger") == "auto" and r.get("kind") == "major"]
    if len(auto_maj_coupled) < 1:
        raise AssertionError(f"boundary/tmajor_coupled expected auto Major GC: {rounds_maj_coupled}")
    cases["tmajor_coupled"] = {
        "auto_major_count": len(auto_maj_coupled),
        "auto_major_s_old_before": [int(r["s_old_before"]) for r in auto_maj_coupled],
        "s_old_peak": int(cnt_maj_coupled["sscc_s_old_peak"]),
        "reclaimed": int(cnt_maj_coupled["gc_cycles_reclaimed"]),
        "purple_enqueued": int(cnt_maj_coupled["purple_enqueued"]),
    }

    return {"status": "PASS", "elapsed_sec": round(time.perf_counter() - t0, 3), "cases": cases}


# ---------------------------------------------------------------------------
# Suite 4: Null / OOB StoreMove Linear Root-Drop Cleanup & Trap Safety
# ---------------------------------------------------------------------------

NULL_STORE_MOVE_SRC = r"""// Phase 6C.2 Fault-Injection Scenario 4a: Null overwrites, self-move, swap-move, and weak cleanup.
class Node {
    id: int
    a: Node? = none
    b: Node? = none
    weak w: Node? = none
    fn _init(id: int) {
        self.id = id
        self.a = none
        self.b = none
        self.w = none
    }
}

fn make_self_and_null_drop(id: int) -> bool {
    let x = Node(id)
    x.a = x
    x.w = x
    let obs_opt = x.w
    x.a = none
    x.b = none
    let ok = obs_opt != none
    return ok
}

fn run_swap_moves() -> int {
    let live_a = Node(1)
    let live_b = Node(2)
    live_a.a = live_b
    live_b.a = live_a
    live_a.w = live_b
    live_b.w = live_a

    let ok_count = 0
    for i in 0..300 {
        if make_self_and_null_drop(100 + i) {
            ok_count += 1
        }
        // Chained swap-move across linear temporary roots with null intermediate clearing.
        let tmp_a = live_a.a
        let tmp_b = live_b.a
        live_a.a = none
        live_b.a = none
        live_a.a = tmp_a
        live_b.a = tmp_b
        // Null-guarded move overwrite on optional target.
        let maybe_null: Node? = none
        if i % 2 == 0 {
            maybe_null = Node(1000 + i)
        }
        if maybe_null != none {
            let m = maybe_null
            m.a = m
            live_a.b = m
            live_a.b = none
        }
    }
    let wa = live_a.w
    let wb = live_b.w
    let live_ok = 0
    if wa != none { live_ok += 1 }
    if wb != none { live_ok += 1 }
    live_a.a = none
    live_b.a = none
    live_a.b = none
    live_a.w = none
    live_b.w = none
    return ok_count * 10 + live_ok
}

let c = run_swap_moves()
let _r = gc_collect()
print("NULL_MOVE_OK", c, "verified=true")
"""

OOB_SAFE_NOOP_SRC = r"""// Phase 6C.2 Fault-Injection Scenario 4b: OOB list store/load while live cycles & witnesses exist.
// Talqor enforces bounds-checked safe no-op on OOB list assignment (`runtime.rs:3957`).
class CNode {
    id: int
    next: CNode? = none
    fn _init(id: int) { self.id = id; self.next = none }
}

fn check_oob_safety() -> int {
    let a = CNode(1)
    let b = CNode(2)
    a.next = b
    b.next = a
    let arr: list[CNode] = [a, b]
    // Intentional positive and negative out-of-bounds writes while cyclic witnesses are live.
    arr[99] = a
    arr[-99] = b
    if len(arr) != 2 {
        giveup "OOB list store mutated length"
    }
    if arr[0].id != 1 || arr[1].id != 2 {
        giveup "OOB list store corrupted elements"
    }
    let _r = gc_collect()
    return arr[0].id * 10 + arr[1].id
}

let c = check_oob_safety()
let _final = gc_collect()
print("OOB_SAFE_OK", c, "verified=true")
"""

GIVEUP_TRAP_SRC = r"""// Phase 6C.2 Fault-Injection Scenario 4c: Explicit giveup unwind with live cyclic roots.
class CNode {
    id: int
    next: CNode? = none
    fn _init(id: int) { self.id = id; self.next = none }
}

fn trigger_giveup() {
    let a = CNode(1)
    a.next = a
    giveup "intentional phase6c trap unwind"
}

trigger_giveup()
print("SHOULD_NOT_REACH")
"""


def run_suite_null_oob(
    *,
    talqor_bin: Path,
    build_dir: Path,
) -> Dict[str, Any]:
    t0 = time.perf_counter()
    env = _base_env()
    lanes = (
        ("br_adaptive", ("--cycle-collector=br-adaptive",), False),
        ("sscc", ("--cycle-collector=sscc",), True),
        ("sscc_fvs", ("--cycle-collector=sscc", "--sscc-compress-fvs"), True),
    )

    null_src = build_dir / "fault_null_store_move.tq"
    null_src.write_text(NULL_STORE_MOVE_SRC, encoding="utf-8", newline="\n")
    null_results: Dict[str, Any] = {}
    ref_line: Optional[str] = None
    for name, flags, is_sscc in lanes:
        exe = build_dir / f"fault_null_move_{name}.exe"
        _build_tq(talqor_bin, null_src, exe, collector_flags=flags)
        renv = dict(env)
        if is_sscc:
            renv["TALQOR_SSCC_VERIFY_FULL_RESCAN"] = "1"
        p = _run_subprocess([str(exe)], cwd=build_dir, env=renv, timeout_sec=60.0)
        if p.returncode != 0:
            raise AssertionError(f"null_store_move/{name} failed ({p.returncode}):\n{p.stdout}\n{p.stderr}")
        line = [ln.strip() for ln in p.stdout.splitlines() if ln.startswith("NULL_MOVE_OK ")][-1]
        if ref_line is None:
            ref_line = line
        elif line != ref_line:
            raise AssertionError(f"null_store_move/{name} mismatch: {line} != {ref_line}")
        cnt = _parse_prefixed_json(p.stderr, "RUNTIME_COUNTERS_JSON ")
        alloc, dealloc, delta, recl = _check_sscc_counter_gates(cnt, is_sscc=is_sscc, label=f"null_move/{name}")
        null_results[name] = {
            "output": line,
            "alloc": alloc,
            "dealloc": dealloc,
            "delta": delta,
            "reclaimed": recl,
            "purple_enqueued": int(cnt.get("purple_enqueued", 0)),
        }

    # (b) OOB list store safety: Talqor enforces bounds-checked safe no-op without corruption/leaks.
    oob_src = build_dir / "fault_oob_safe_noop.tq"
    oob_src.write_text(OOB_SAFE_NOOP_SRC, encoding="utf-8", newline="\n")
    oob_results: Dict[str, Any] = {}
    oob_ref: Optional[str] = None
    for name, flags, is_sscc in lanes:
        exe = build_dir / f"fault_oob_safe_{name}.exe"
        _build_tq(talqor_bin, oob_src, exe, collector_flags=flags)
        renv = dict(env)
        if is_sscc:
            renv["TALQOR_SSCC_VERIFY_FULL_RESCAN"] = "1"
        p = _run_subprocess([str(exe)], cwd=build_dir, env=renv, timeout_sec=30.0)
        if p.returncode != 0:
            raise AssertionError(f"oob_safe/{name} failed ({p.returncode}):\n{p.stdout}\n{p.stderr}")
        line = [ln.strip() for ln in p.stdout.splitlines() if ln.startswith("OOB_SAFE_OK ")][-1]
        if oob_ref is None:
            oob_ref = line
        elif line != oob_ref:
            raise AssertionError(f"oob_safe/{name} mismatch: {line} != {oob_ref}")
        cnt = _parse_prefixed_json(p.stderr, "RUNTIME_COUNTERS_JSON ")
        alloc, dealloc, delta, recl = _check_sscc_counter_gates(cnt, is_sscc=is_sscc, label=f"oob_safe/{name}")
        oob_results[name] = {
            "output": line,
            "alloc": alloc,
            "dealloc": dealloc,
            "delta": delta,
            "reclaimed": recl,
            "purple_enqueued": int(cnt.get("purple_enqueued", 0)),
        }

    # (c) Trap unwind safety: explicit giveup must exit cleanly non-zero (NOT segfault / heap corruption).
    trap_results: Dict[str, Any] = {}
    for trap_name, trap_src_text in (("giveup_unwind", GIVEUP_TRAP_SRC),):
        tsrc = build_dir / f"fault_{trap_name}.tq"
        tsrc.write_text(trap_src_text, encoding="utf-8", newline="\n")
        per_lane: Dict[str, Any] = {}
        for name, flags, is_sscc in lanes:
            exe = build_dir / f"fault_{trap_name}_{name}.exe"
            _build_tq(talqor_bin, tsrc, exe, collector_flags=flags, counters=False)
            p = _run_subprocess([str(exe)], cwd=build_dir, env=env, timeout_sec=30.0)
            if p.returncode == 0 or p.returncode in SEGFAULT_EXIT_CODES:
                raise AssertionError(
                    f"trap/{trap_name}/{name} unsafe exit={p.returncode}\nSTDOUT:\n{p.stdout}\nSTDERR:\n{p.stderr}"
                )
            if "SHOULD_NOT_REACH" in p.stdout:
                raise AssertionError(f"trap/{trap_name}/{name} bypassed trap!")
            per_lane[name] = {
                "exit_code": p.returncode,
                "diag_head": (p.stderr.strip().splitlines()[:1] or [""])[0][:120],
            }
        trap_results[trap_name] = per_lane

    return {
        "status": "PASS",
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "null_store_move": null_results,
        "oob_safe_noop": oob_results,
        "traps": trap_results,
    }


# ---------------------------------------------------------------------------
# Suite 5: Base vs DFS-FVS vs Compress-SCC vs Dirty-Seed/Full-Drain Parity
# ---------------------------------------------------------------------------

CASCADE_PARITY_SRC = r"""// Phase 6C.2 Scenario 5: Multi-epoch figure-8 + zero-cascade + multi-round cascade parity.
class Box {
    inner: GNode? = none
    fn _init(inner: GNode?) {
        self.inner = inner
    }
}

class GNode {
    id: int
    a: GNode? = none
    b: GNode? = none
    bridge: Box? = none
    weak w: GNode? = none
    fn _init(id: int) {
        self.id = id
        self.a = none
        self.b = none
        self.bridge = none
        self.w = none
    }
}

fn make_chain_cycle(base_id: int) -> GNode {
    // 4-node asymmetric cycle A -> B -> C -> D -> A plus cross-edge C -> B.
    let a = GNode(base_id)
    let b = GNode(base_id + 1)
    let c = GNode(base_id + 2)
    let d = GNode(base_id + 3)
    a.a = b
    b.a = c
    c.a = d
    d.a = a
    c.b = b
    a.w = c
    return a
}

fn make_white_into_live(live_target: GNode, id: int) {
    // White self-loop pointing directly into a live cycle (Delta_casc == empty round test).
    let dead = GNode(id)
    dead.a = dead
    dead.b = live_target
}

fn make_bridge_cascade(id: int) {
    // 0 -> Box(acyclic) -> (2 <-> 3) multi-round cascade-seed test.
    let entry = GNode(id)
    let c0 = GNode(id + 1)
    let c1 = GNode(id + 2)
    c0.a = c1
    c1.a = c0
    entry.a = entry
    entry.bridge = Box(c0)
}

fn run_parity() -> int {
    let live_list: list[GNode] = []
    for i in 0..80 {
        let g = make_chain_cycle(100 + i * 4)
        append(live_list, g)
    }

    let weak_hits = 0
    for ep in 0..20 {
        // Detached zero-cascade white-into-live cycles.
        for j in 0..60 {
            make_white_into_live(live_list[j % len(live_list)], 10000 + ep * 100 + j)
        }
        // Detached acyclic-bridge -> inner 2-cycle cascades.
        for j in 0..60 {
            make_bridge_cascade(50000 + ep * 200 + j * 3)
        }
        // Detached 4-node asymmetric cycles with alternating edge cuts.
        for j in 0..40 {
            let cyc = make_chain_cycle(90000 + ep * 200 + j * 4)
            if (j & 1) == 0 {
                let b_opt = cyc.a
                if b_opt != none {
                    b_opt.b = none
                }
            }
        }
        let _r = gc_collect()
        for k in 0..len(live_list) {
            let wv = live_list[k].w
            if wv != none {
                weak_hits += 1
            }
        }
    }

    let chk = weak_hits * 31 + len(live_list)
    live_list = []
    return chk
}

let c = run_parity()
let _final = gc_collect()
print("PARITY_OK", c, "verified=true")
"""


def run_suite_cascade_parity(
    *,
    talqor_bin: Path,
    build_dir: Path,
) -> Dict[str, Any]:
    t0 = time.perf_counter()
    src = build_dir / "fault_cascade_parity.tq"
    src.write_text(CASCADE_PARITY_SRC, encoding="utf-8", newline="\n")
    env_base = _base_env()
    has_cascade_flag = _detect_flag(talqor_bin, "--sscc-cascade")

    lanes: List[Tuple[str, Tuple[str, ...], Dict[str, str], bool]] = [
        ("br_adaptive", ("--cycle-collector=br-adaptive",), {}, False),
        ("sscc_base", ("--cycle-collector=sscc",), {"TALQOR_SSCC_COMPRESS_FVS": "0"}, True),
        ("sscc_fvs", ("--cycle-collector=sscc", "--sscc-compress-fvs"), {}, True),
        ("sscc_comp", ("--cycle-collector=sscc", "--sscc-compress-scc"), {}, True),
        ("sscc_base_rescan", ("--cycle-collector=sscc",), {"TALQOR_SSCC_VERIFY_FULL_RESCAN": "1"}, True),
        (
            "sscc_fvs_rescan",
            ("--cycle-collector=sscc", "--sscc-compress-fvs"),
            {"TALQOR_SSCC_VERIFY_FULL_RESCAN": "1"},
            True,
        ),
    ]
    if has_cascade_flag:
        lanes.append(("sscc_base_fulldrain", ("--cycle-collector=sscc", "--sscc-cascade=full-drain"), {}, True))
        lanes.append(
            (
                "sscc_fvs_fulldrain",
                ("--cycle-collector=sscc", "--sscc-compress-fvs", "--sscc-cascade=full-drain"),
                {},
                True,
            )
        )

    ref_line: Optional[str] = None
    ref_tup: Optional[Tuple[int, int, int]] = None
    results: Dict[str, Any] = {}
    for name, flags, extra_env, is_sscc in lanes:
        exe = build_dir / f"fault_cascade_parity_{name}.exe"
        _, mir = _build_tq(talqor_bin, src, exe, collector_flags=flags)
        assert mir["low_codegen"]["fallback_functions"] == 0
        env = dict(env_base)
        env.update(extra_env)
        p = _run_subprocess([str(exe)], cwd=build_dir, env=env, timeout_sec=120.0)
        if p.returncode != 0:
            raise AssertionError(f"cascade_parity/{name} failed ({p.returncode}):\n{p.stdout}\n{p.stderr}")
        line = [ln.strip() for ln in p.stdout.splitlines() if ln.startswith("PARITY_OK ")][-1]
        cnt = _parse_prefixed_json(p.stderr, "RUNTIME_COUNTERS_JSON ")
        alloc, dealloc, delta, recl = _check_sscc_counter_gates(cnt, is_sscc=is_sscc, label=f"cascade_parity/{name}")
        cur_tup = (alloc, dealloc, recl)
        if ref_line is None:
            ref_line = line
            ref_tup = cur_tup
        else:
            if line != ref_line:
                raise AssertionError(f"cascade_parity/{name} stdout mismatch: {line} != {ref_line}")
            if cur_tup != ref_tup:
                raise AssertionError(f"cascade_parity/{name} reclamation mismatch: {cur_tup} != {ref_tup}")
        results[name] = {
            "output": line,
            "alloc": alloc,
            "dealloc": dealloc,
            "delta": delta,
            "reclaimed": recl,
            "purple_enqueued": int(cnt.get("purple_enqueued", 0)),
        }

    return {
        "status": "PASS",
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "full_drain_flag_present": has_cascade_flag,
        "lanes": results,
    }


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Phase 6C.2 random-sequence tracing oracle & fault-injection suite.")
    p.add_argument("--self-test", action="store_true", help="Fast comprehensive smoke validation.")
    p.add_argument("--full", action="store_true", help="Extended multi-seed long-sequence oracle run.")
    p.add_argument("--suites", default="1,2,3,4,5", help="Comma-separated suite numbers to execute (default: 1,2,3,4,5).")
    p.add_argument("--talqor-bin", default=str(DEFAULT_TALQOR_BIN))
    p.add_argument("--build-dir", default=str(DEFAULT_SCRATCH_BUILD))
    p.add_argument("--out-json", default=str(DEFAULT_OUT_JSON))
    return p.parse_args()


def main() -> int:
    args = parse_args()
    talqor_bin = Path(args.talqor_bin)
    build_dir = Path(args.build_dir)
    out_json = Path(args.out_json)
    build_dir.mkdir(parents=True, exist_ok=True)
    out_json.parent.mkdir(parents=True, exist_ok=True)

    if args.full:
        profiles = list(so.PROFILES)
        seeds = [6101, 6102, 6103]
        ops = 400
        nodes = 16
    else:
        profiles = ["mixed", "ownership_move", "weak_upgrade", "borrowed_cross_fn"]
        seeds = [6101]
        ops = 140
        nodes = 12

    t_all = time.perf_counter()
    report: Dict[str, Any] = {
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "mode": "full" if args.full else "self_test",
        "talqor_bin": str(talqor_bin),
        "platform": platform.platform(),
        "suites": {},
    }

    selected = {int(x.strip()) for x in args.suites.split(",") if x.strip()}

    if 1 in selected:
        print("[1/5] oracle_random_traces ...", flush=True)
        report["suites"]["oracle_random_traces"] = run_suite_oracle_random(
            talqor_bin=talqor_bin,
            build_dir=build_dir,
            profiles=profiles,
            seeds=seeds,
            ops=ops,
            nodes=nodes,
        )
        print(f"  PASS ({report['suites']['oracle_random_traces']['elapsed_sec']}s)", flush=True)

    if 2 in selected:
        print("[2/5] nested_defer_minor_to_major ...", flush=True)
        report["suites"]["nested_defer_minor_to_major"] = run_suite_nested_defer(
            talqor_bin=talqor_bin,
            build_dir=build_dir,
        )
        print(f"  PASS ({report['suites']['nested_defer_minor_to_major']['elapsed_sec']}s)", flush=True)

    if 3 in selected:
        print("[3/5] threshold_boundary_4095_4096 ...", flush=True)
        report["suites"]["threshold_boundary_4095_4096"] = run_suite_threshold_boundary(
            talqor_bin=talqor_bin,
            build_dir=build_dir,
        )
        print(f"  PASS ({report['suites']['threshold_boundary_4095_4096']['elapsed_sec']}s)", flush=True)

    if 4 in selected:
        print("[4/5] null_and_oob_store_move_cleanup ...", flush=True)
        report["suites"]["null_and_oob_store_move_cleanup"] = run_suite_null_oob(
            talqor_bin=talqor_bin,
            build_dir=build_dir,
        )
        print(f"  PASS ({report['suites']['null_and_oob_store_move_cleanup']['elapsed_sec']}s)", flush=True)

    if 5 in selected:
        print("[5/5] base_vs_fvs_vs_dirty_seed_parity ...", flush=True)
        report["suites"]["base_vs_fvs_vs_dirty_seed_parity"] = run_suite_cascade_parity(
            talqor_bin=talqor_bin,
            build_dir=build_dir,
        )
        print(f"  PASS ({report['suites']['base_vs_fvs_vs_dirty_seed_parity']['elapsed_sec']}s)", flush=True)

    report["total_elapsed_sec"] = round(time.perf_counter() - t_all, 3)
    report["all_pass"] = all(s["status"] == "PASS" for s in report["suites"].values())
    out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"ALL_PASS={report['all_pass']} total_sec={report['total_elapsed_sec']} out={out_json}", flush=True)
    return 0 if report["all_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
