#!/usr/bin/env python3
"""Milestone 3C/3D Differential Cycle-Collector Fuzzer & Stress Harness.

Generates deterministic, self-contained Talqor programs covering:
  - Acyclic trees/DAGs with multi-SCC types (`Leaf` vs `Node`)
  - Guardrail A: `Borrowed` + `rc == 1` heap-owned receiver cycle closure
  - Guardrail B: `Fresh` / `UniqueOwned` self-loops (`x.a = x`) & aliased stores
  - Guardrail C: Figure-8 single-SCC bridge deletions with alternating lobe drops
  - `weak` observers + cyclic `list[Node?]` / `list[any]` (`SCC_ID_UNIVERSAL`) cycles
  - Random mixed graph mutation/split/drop sequences

Every mutation step is factored into a small helper `fn` so Talqor's function-scoped
ARC cleanup releases all temporary locals BEFORE every mid-run and teardown
`gc_collect()` call (avoiding pinned temporaries and O(ops) local blowup).

Compiles and runs each seed differentially across selected `(backend, config)` pairs
(`llvm`/`cranelift` x `br_fixed`, `br_adaptive`, `sscc`, `sscc_comp`), asserting:
  1. Exit code 0 (zero compiler ICEs, verifier rejects, traps, or UAF crashes)
  2. Byte-identical `FUZZ_CHECK` stdout oracle (live checksums + weak-observer
     liveness/expiration counts match across every backend & collector)
  3. Zero cyclic leaks via `--runtime-counters-json` (`allocation_count - arc_deallocations`
     within O(1) process-static bound AND exact parity against the reference collector)

Any failing seed is automatically preserved under `bench/scale/results/fuzz_failures/`.
"""
from __future__ import annotations

import argparse
import json
import platform
import random
import re
import shlex
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

SCALE_DIR = Path(__file__).resolve().parent
AWFY_DIR = SCALE_DIR.parent / "awfy"
if str(AWFY_DIR) not in sys.path:
    sys.path.insert(0, str(AWFY_DIR))

from check_counters import parse_counters_output, summarize_counters  # noqa: E402
from run_awfy import (  # noqa: E402
    DEFAULT_LLVM_BIN_DIR,
    DEFAULT_TALQOR_BIN,
    DEFAULT_VCVARS,
    FALLBACK_FROZEN_TALQOR_BIN,
    has_thinlto_runtime,
    load_msvc_llvm_env,
    query_version,
    resolve_binary,
    run_checked,
)


FUZZ_BUILD_DIR = SCALE_DIR / "build" / "fuzz"
FUZZ_RESULTS_DIR = SCALE_DIR / "results"
FUZZ_FAIL_DIR = FUZZ_RESULTS_DIR / "fuzz_failures"

FUZZ_CONFIGS: Dict[str, Tuple[str, ...]] = {
    "br_fixed": ("--cycle-collector=br-fixed",),
    "br_adaptive": ("--cycle-collector=br-adaptive",),
    "sscc_raw": ("--cycle-collector=sscc", "--no-sscc-elision"),
    "sscc": ("--cycle-collector=sscc",),
    "sscc_comp": ("--cycle-collector=sscc", "--sscc-compress-scc"),
}

PROFILES = (
    "mixed",
    "acyclic",
    "self_loop",
    "borrowed_rc1",
    "figure8_split",
    "weak_and_containers",
)

FUZZ_CHECK_RE = re.compile(
    r"^FUZZ_CHECK\s+(\d+)\s+(\S+)\s+(\d+)\s+(\d+)\s+(\d+)\s+verified=true\s*$"
)


def _common_preamble() -> List[str]:
    return [
        "// Auto-generated Talqor differential cycle-collector fuzz test.",
        "class Leaf {",
        "    tag: int",
        "    fn _init(tag: int) {",
        "        self.tag = tag",
        "    }",
        "}",
        "",
        "class Node {",
        "    id: int",
        "    leaf: Leaf? = none",
        "    a: Node? = none",
        "    b: Node? = none",
        "    weak w: Node? = none",
        "    kids: list[Node?] = []",
        "",
        "    fn _init(id: int) {",
        "        self.id = id",
        "        self.leaf = Leaf(id * 3 + 1)",
        "        self.a = none",
        "        self.b = none",
        "        self.w = none",
        "        self.kids = []",
        "    }",
        "}",
        "",
        "// Separate open-SCC class so `Node` remains in a closed non-zero SCC for DiffScc fuzzing.",
        "class DynBagNode {",
        "    id: int",
        "    bag: list = []",
        "    link: Node? = none",
        "",
        "    fn _init(id: int) {",
        "        self.id = id",
        "        self.bag = []",
        "        self.link = none",
        "    }",
        "}",
        "",
        "class WeakObs {",
        "    expected_id: int",
        "    weak target: Node? = none",
        "",
        "    fn _init(node: Node) {",
        "        self.expected_id = node.id",
        "        self.target = node",
        "    }",
        "}",
        "",
        "class Holder {",
        "    slot: Node? = none",
        "    fn _init(n: Node?) {",
        "        self.slot = n",
        "    }",
        "}",
        "",
        "// Guardrail A helper: dst arrives Borrowed while owned by a heap Holder slot.",
        "fn wire_borrowed(dst: Node, src: Node) {",
        "    dst.a = src",
        "}",
        "",
        "fn attach_obs_from_holder(h: Holder, obs: list[WeakObs?]) {",
        "    let n = h.slot",
        "    if n != none {",
        "        append(obs, WeakObs(n))",
        "    }",
        "}",
        "",
        "fn wire_holder_self_borrowed(h: Holder) {",
        "    let p = h.slot",
        "    if p != none {",
        "        wire_borrowed(p, p)",
        "    }",
        "}",
        "",
        "fn wire_holders_cycle_borrowed(ha: Holder, hb: Holder) {",
        "    let pa = ha.slot",
        "    let pb = hb.slot",
        "    if pa != none && pb != none {",
        "        wire_borrowed(pa, pb)",
        "        wire_borrowed(pb, pa)",
        "    }",
        "}",
        "",
        "// Guardrail B helper: self-loop on Fresh / UniqueOwned node.",
        "fn make_self_loop(id: int) -> Node {",
        "    let x = Node(id)",
        "    x.a = x",
        "    x.w = x",
        "    return x",
        "}",
        "",
        "// Function-scoped step helpers so every temporary ARC local releases before gc_collect().",
        "fn step_alloc_slot(roots: list[Node?], obs: list[WeakObs?], slot: int, id: int) {",
        "    let n = Node(id)",
        "    roots[slot] = n",
        "    append(obs, WeakObs(n))",
        "}",
        "",
        "fn step_set_edge(roots: list[Node?], u: int, v: int, use_b: bool) {",
        "    let eu = roots[u]",
        "    let ev = roots[v]",
        "    if eu != none {",
        "        if use_b {",
        "            eu.b = ev",
        "        } else {",
        "            eu.a = ev",
        "        }",
        "    }",
        "}",
        "",
        "fn step_set_weak(roots: list[Node?], u: int, v: int) {",
        "    let wu = roots[u]",
        "    let wv = roots[v]",
        "    if wu != none {",
        "        wu.w = wv",
        "    }",
        "}",
        "",
        "fn step_clear_edge(roots: list[Node?], u: int, use_b: bool) {",
        "    let cu = roots[u]",
        "    if cu != none {",
        "        if use_b {",
        "            cu.b = none",
        "        } else {",
        "            cu.a = none",
        "        }",
        "    }",
        "}",
        "",
        "fn step_self_loop(roots: list[Node?], obs: list[WeakObs?], slot: int, id: int, keep_in_root: bool) {",
        "    let sl = make_self_loop(id)",
        "    append(obs, WeakObs(sl))",
        "    if keep_in_root {",
        "        roots[slot] = sl",
        "    }",
        "}",
        "",
        "fn step_borrowed_rc1(roots: list[Node?], obs: list[WeakObs?], slot: int, id1: int, id2: int, keep_in_root: bool, self_alias: bool) {",
        "    if self_alias {",
        "        // Single heap owner Holder holds Node with rc == 1 before wire_borrowed(p, p).",
        "        let h = Holder(Node(id1))",
        "        attach_obs_from_holder(h, obs)",
        "        wire_holder_self_borrowed(h)",
        "        if keep_in_root {",
        "            roots[slot] = h.slot",
        "        }",
        "        h.slot = none",
        "    } else {",
        "        // Each Holder uniquely owns its Node (rc == 1) before wire_borrowed closes 2-cycle.",
        "        let ha = Holder(Node(id1))",
        "        let hb = Holder(Node(id2))",
        "        attach_obs_from_holder(ha, obs)",
        "        attach_obs_from_holder(hb, obs)",
        "        wire_holders_cycle_borrowed(ha, hb)",
        "        if keep_in_root {",
        "            roots[slot] = ha.slot",
        "        }",
        "        ha.slot = none",
        "        hb.slot = none",
        "    }",
        "}",
        "",
        "fn step_figure8_build(roots: list[Node?], obs: list[WeakObs?], slot_left: int, slot_right: int, base_id: int, root_right: bool) {",
        "    let a = Node(base_id)",
        "    let b = Node(base_id + 1)",
        "    let c = Node(base_id + 2)",
        "    let d = Node(base_id + 3)",
        "    let e = Node(base_id + 4)",
        "    a.a = b",
        "    b.a = c",
        "    c.a = a",
        "    d.a = e",
        "    e.a = d",
        "    b.b = d",
        "    d.b = b",
        "    append(obs, WeakObs(a))",
        "    append(obs, WeakObs(d))",
        "    roots[slot_left] = a",
        "    if root_right {",
        "        roots[slot_right] = d",
        "    }",
        "}",
        "",
        "fn step_figure8_sever(roots: list[Node?], slot_left: int, slot_right: int, drop_left_first: bool) {",
        "    let left_root = roots[slot_left]",
        "    if left_root != none {",
        "        let fb = left_root.a",
        "        if fb != none {",
        "            let fd = fb.b",
        "            if fd != none {",
        "                fd.b = none",
        "            }",
        "            fb.b = none",
        "        }",
        "    }",
        "    if drop_left_first {",
        "        // Drop left lobe while keeping right lobe rooted (tests both sides of 1-rep compressed SCC).",
        "        roots[slot_left] = none",
        "    } else {",
        "        // Keep left lobe rooted while severing right lobe to unreachable garbage.",
        "        roots[slot_right] = none",
        "    }",
        "}",
        "",
        "fn step_container_cycle(roots: list[Node?], obs: list[WeakObs?], u: int, v: int, id: int) {",
        "    // 1. Self-referential dynamic list[any] holding a WeakObs-tracked Node in dl[1].",
        "    let dl: list = [none; 2]",
        "    let tracked = Node(id)",
        "    append(obs, WeakObs(tracked))",
        "    dl[0] = dl",
        "    dl[1] = tracked",
        "    // 2. Open-SCC DynBagNode (SCC 0) cyclic with list[any] (SCC 0) and referencing closed-SCC Node.",
        "    let cyc_n = Node(id + 1)",
        "    append(obs, WeakObs(cyc_n))",
        "    let db = DynBagNode(id + 2)",
        "    let dyn_l: list = [none; 2]",
        "    dyn_l[0] = db",
        "    dyn_l[1] = cyc_n",
        "    db.bag = dyn_l",
        "    db.link = cyc_n",
        "    // 3. Typed list[Node?] container cycle/overwrite stress (closed non-zero SCC).",
        "    let nu = roots[u]",
        "    let nv = roots[v]",
        "    if nu != none && nv != none {",
        "        append(nu.kids, nv)",
        "        if len(nu.kids) > 3 {",
        "            nu.kids[0] = none",
        "        }",
        "    }",
        "}",
        "",
        "fn observe_all(obs: list[WeakObs?], stats: list[int]) {",
        "    let alive = 0",
        "    let dead = 0",
        "    let h = stats[0]",
        "    let n = len(obs)",
        "    for i in 0..n {",
        "        let entry = obs[i]",
        "        if entry != none {",
        "            let strong = entry.target",
        "            if strong != none {",
        "                if strong.id != entry.expected_id {",
        "                    giveup \"Corrupted node id observed via weak ref\"",
        "                }",
        "                let lf = strong.leaf",
        "                if lf == none || lf.tag != strong.id * 3 + 1 {",
        "                    giveup \"Corrupted leaf field observed via weak ref\"",
        "                }",
        "                alive += 1",
        "                h = ((h * 31) + strong.id + i) & 1073741823",
        "            } else {",
        "                dead += 1",
        "                h = ((h * 31) + 7 + i) & 1073741823",
        "            }",
        "        }",
        "    }",
        "    stats[0] = h",
        "    stats[1] += alive",
        "    stats[2] += dead",
        "}",
        "",
        "fn verify_zero_live_weak(obs: list[WeakObs?]) {",
        "    let leaked_weak = 0",
        "    for i in 0..len(obs) {",
        "        let entry = obs[i]",
        "        if entry != none {",
        "            let strong = entry.target",
        "            if strong != none {",
        "                leaked_weak += 1",
        "            }",
        "        }",
        "    }",
        "    if leaked_weak != 0 {",
        "        giveup \"Unreclaimed live node detected after full teardown + gc_collect()\"",
        "    }",
        "}",
        "",
    ]


def generate_fuzz_program(
    seed: int,
    *,
    nodes: int = 24,
    ops: int = 80,
    profile: str = "mixed",
) -> Tuple[str, Dict[str, object]]:
    """Generate a deterministic, valid Talqor `.tq` fuzz program for `seed`."""
    if profile not in PROFILES:
        raise ValueError(f"Unknown fuzz profile: {profile}")
    if nodes < 2:
        raise ValueError(f"--nodes must be >= 2 (got {nodes})")

    rng = random.Random(seed)
    lines = _common_preamble()
    lines.extend(
        [
            "fn run_fuzz() {",
            f"    let roots: list[Node?] = [none; {nodes}]",
            "    let obs: list[WeakObs?] = []",
            "    let stats: list[int] = [17, 0, 0]",
            "    let next_id = 1",
            "",
        ]
    )

    for idx in range(nodes):
        lines.append(f"    step_alloc_slot(roots, obs, {idx}, next_id)")
        lines.append("    next_id += 1")
    lines.append("")

    features_hit: Dict[str, int] = {
        "strong_edges": 0,
        "weak_edges": 0,
        "self_loops": 0,
        "borrowed_rc1": 0,
        "figure8_splits": 0,
        "container_cycles": 0,
        "gc_collects": 0,
    }

    def emit_self_loop(step: int) -> None:
        slot = rng.randrange(nodes)
        keep = "true" if rng.random() < 0.5 else "false"
        lines.append(f"    // step {step}: Guardrail B self-loop")
        lines.append(f"    step_self_loop(roots, obs, {slot}, next_id, {keep})")
        lines.append("    next_id += 1")
        features_hit["self_loops"] += 1

    def emit_borrowed_rc1(step: int) -> None:
        slot = rng.randrange(nodes)
        keep = "true" if rng.random() < 0.4 else "false"
        self_alias = "true" if (step % 2 == 0) else "false"
        lines.append(f"    // step {step}: Guardrail A Borrowed + rc == 1 cycle closure")
        lines.append(
            f"    step_borrowed_rc1(roots, obs, {slot}, next_id, next_id + 1, {keep}, {self_alias})"
        )
        lines.append("    next_id += 2")
        features_hit["borrowed_rc1"] += 1

    def emit_figure8_split(step: int) -> None:
        slot_left = rng.randrange(nodes)
        slot_right = (slot_left + 1) % nodes
        drop_left_first = (step % 2) == 0
        root_right_s = "true" if drop_left_first else "false"
        drop_left_s = "true" if drop_left_first else "false"
        lines.append(f"    // step {step}: Guardrail C figure-8 SCC bridge split")
        lines.append(
            f"    step_figure8_build(roots, obs, {slot_left}, {slot_right}, next_id, {root_right_s})"
        )
        lines.append("    next_id += 5")
        lines.append("    let _gc_f8_live = gc_collect()")
        lines.append(
            f"    step_figure8_sever(roots, {slot_left}, {slot_right}, {drop_left_s})"
        )
        lines.append("    let _gc_f8_split = gc_collect()")
        lines.append("    observe_all(obs, stats)")
        features_hit["figure8_splits"] += 1
        features_hit["gc_collects"] += 2

    def emit_container_cycle(step: int) -> None:
        u = rng.randrange(nodes)
        v = rng.randrange(nodes)
        lines.append(f"    // step {step}: dynamic list[any] (SCC 0) & typed list[Node?] cycle stress")
        lines.append(f"    step_container_cycle(roots, obs, {u}, {v}, next_id)")
        lines.append("    next_id += 3")
        features_hit["container_cycles"] += 1

    def emit_edge_or_drop(step: int, *, allow_cycles: bool) -> None:
        u = rng.randrange(nodes)
        v = rng.randrange(nodes)
        if not allow_cycles and u >= v:
            if u == v:
                v = (u + 1) % nodes
            if u > v:
                u, v = v, u
        action = rng.randrange(10)
        if action < 4:
            use_b = "true" if rng.random() < 0.5 else "false"
            lines.append(f"    step_set_edge(roots, {u}, {v}, {use_b})")
            features_hit["strong_edges"] += 1
        elif action < 6:
            lines.append(f"    step_set_weak(roots, {u}, {v})")
            features_hit["weak_edges"] += 1
        elif action < 8:
            use_b = "true" if rng.random() < 0.5 else "false"
            lines.append(f"    step_clear_edge(roots, {u}, {use_b})")
        elif action == 8:
            lines.append(f"    roots[{u}] = none")
        else:
            lines.append(f"    step_alloc_slot(roots, obs, {u}, next_id)")
            lines.append("    next_id += 1")

    for step in range(ops):
        if profile == "acyclic":
            emit_edge_or_drop(step, allow_cycles=False)
        elif profile == "self_loop":
            if step % 3 == 0:
                emit_self_loop(step)
            else:
                emit_edge_or_drop(step, allow_cycles=True)
        elif profile == "borrowed_rc1":
            if step % 3 == 0:
                emit_borrowed_rc1(step)
            else:
                emit_edge_or_drop(step, allow_cycles=True)
        elif profile == "figure8_split":
            if step % 5 == 0:
                emit_figure8_split(step)
            else:
                emit_edge_or_drop(step, allow_cycles=True)
        elif profile == "weak_and_containers":
            if step % 3 == 0:
                emit_container_cycle(step)
            else:
                emit_edge_or_drop(step, allow_cycles=True)
        else:
            roll = rng.randrange(20)
            if roll == 0:
                emit_self_loop(step)
            elif roll == 1:
                emit_borrowed_rc1(step)
            elif roll == 2:
                emit_figure8_split(step)
            elif roll == 3:
                emit_container_cycle(step)
            else:
                emit_edge_or_drop(step, allow_cycles=True)

        if (step + 1) % 16 == 0:
            lines.append("    let _gc_mid = gc_collect()")
            lines.append("    observe_all(obs, stats)")
            features_hit["gc_collects"] += 1

    lines.extend(
        [
            "",
            "    // Teardown: drop all roots and verify zero surviving cycles via weak oracle.",
            f"    for i in 0..{nodes} {{",
            "        roots[i] = none",
            "    }",
            "    let _gc_end = gc_collect()",
            "    verify_zero_live_weak(obs)",
            "    observe_all(obs, stats)",
            "    for i in 0..len(obs) {",
            "        obs[i] = none",
            "    }",
            f"    print(\"FUZZ_CHECK\", {seed}, \"{profile}\", stats[0], stats[1], stats[2], \"verified=true\")",
            "}",
            "",
            "run_fuzz()",
            "",
        ]
    )
    features_hit["gc_collects"] += 1

    return "\n".join(lines), {
        "seed": seed,
        "profile": profile,
        "nodes": nodes,
        "ops": ops,
        "features": features_hit,
    }


def parse_fuzz_stdout(stdout: str, label: str) -> str:
    for raw_line in stdout.splitlines():
        line = raw_line.strip()
        if FUZZ_CHECK_RE.match(line):
            return line
    raise RuntimeError(f"{label} did not emit valid FUZZ_CHECK line:\n{stdout}")


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Differential random-graph cycle-collector fuzzer for Talqor v1.8."
    )
    parser.add_argument(
        "--seeds",
        type=int,
        default=20,
        help="Number of random graph programs to generate and run (default: 20).",
    )
    parser.add_argument(
        "--seed-start",
        type=int,
        default=1000,
        help="Starting integer seed (default: 1000).",
    )
    parser.add_argument(
        "--profile",
        choices=("all", *PROFILES),
        default="all",
        help="Fuzz profile ('all' cycles through all 6 profiles, default: all).",
    )
    parser.add_argument(
        "--nodes",
        type=int,
        default=24,
        help="Root pool size per generated program (must be >= 2, default: 24).",
    )
    parser.add_argument(
        "--ops",
        type=int,
        default=80,
        help="Random graph operations per generated program (default: 80).",
    )
    parser.add_argument(
        "--configs",
        default="br_fixed,br_adaptive,sscc,sscc_comp",
        help=(
            "Comma-separated collector configs from "
            f"{','.join(FUZZ_CONFIGS.keys())} (default: br_fixed,br_adaptive,sscc,sscc_comp)."
        ),
    )
    parser.add_argument(
        "--backends",
        default="llvm,cranelift",
        help="Comma-separated backends from llvm,cranelift (default: llvm,cranelift).",
    )
    parser.add_argument(
        "--no-lto",
        action="store_true",
        help="Disable --thinlto on LLVM backend.",
    )
    parser.add_argument(
        "--no-counters",
        action="store_true",
        help="Skip --runtime-counters-json (faster crash/oracle-only fuzzing).",
    )
    parser.add_argument(
        "--max-static-residual",
        type=int,
        default=8,
        help="Max allowed O(1) process-static residual allocation_count - arc_deallocations (default: 8).",
    )
    parser.add_argument(
        "--assert-sscc-zero-purple",
        action="store_true",
        help="Assert purple_enqueued == 0 on sscc/sscc_raw/sscc_comp runs.",
    )
    parser.add_argument(
        "--talqor-bin",
        default="",
        help="Path to talqor executable (default: target/release/talqor.exe).",
    )
    parser.add_argument(
        "--talqor-extra-flags",
        default="",
        help="Optional extra flags passed to all `talqor build` invocations.",
    )
    parser.add_argument(
        "--vcvars",
        default=str(DEFAULT_VCVARS),
        help=f"MSVC vcvars64.bat path on Windows (default: {DEFAULT_VCVARS}).",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=120.0,
        help="Per-process timeout in seconds (default: 120).",
    )
    parser.add_argument(
        "--json-out",
        default=str(FUZZ_RESULTS_DIR / "fuzz_latest.json"),
        help="Output JSON summary path.",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run generator & parser self-tests without invoking talqor/cargo.",
    )
    return parser.parse_args()


def run_self_test() -> int:
    # Verify --nodes < 2 rejection
    rejected = False
    try:
        generate_fuzz_program(1, nodes=1, ops=4, profile="acyclic")
    except ValueError:
        rejected = True
    assert rejected, "Expected ValueError for nodes < 2"

    for idx, prof in enumerate(PROFILES):
        src1, meta1 = generate_fuzz_program(
            2026 + idx, nodes=12, ops=32, profile=prof
        )
        src2, _ = generate_fuzz_program(
            2026 + idx, nodes=12, ops=32, profile=prof
        )
        assert src1 == src2, f"Non-deterministic generator for {prof}"
        assert "weak target: Node? = none" in src1
        assert "let strong = entry.target" in src1
        assert "fn step_figure8_sever(" in src1
        assert "fn step_container_cycle(" in src1
        assert "class DynBagNode {" in src1
        assert "dl[1] = tracked" in src1
        assert "db.bag = dyn_l" in src1
        node_decl = src1.split("class Node {", 1)[1].split("class DynBagNode {", 1)[0]
        assert "bag:" not in node_decl, "Node must stay closed (no dynamic list field)"
        assert "wire_holder_self_borrowed(" in src1
        assert "gc_collect()" in src1
        assert "FUZZ_CHECK" in src1
        assert "verified=true" in src1
        assert "\r" not in src1
        assert meta1["features"]["gc_collects"] >= 1
        # Ensure run_fuzz() keeps zero per-step local temps (all steps factored into helpers)
        run_fuzz_body = src1.split("fn run_fuzz() {", 1)[1]
        assert "let init_" not in run_fuzz_body
        assert "let f8_a_" not in run_fuzz_body
        assert "let sl_" not in run_fuzz_body

    sample_line = "FUZZ_CHECK 1000 mixed 12345 40 20 verified=true"
    assert parse_fuzz_stdout(sample_line + "\n", "self-test") == sample_line
    print(f"[fuzz] SELF_TEST_OK ({len(PROFILES)} profiles verified, function-scoped helpers confirmed)")
    return 0


def main() -> int:
    args = parse_args()
    if args.self_test:
        return run_self_test()

    if args.nodes < 2:
        raise ValueError(f"--nodes must be >= 2 (got {args.nodes})")

    configs = [c.strip() for c in args.configs.split(",") if c.strip()]
    unknown_cfg = [c for c in configs if c not in FUZZ_CONFIGS]
    if unknown_cfg:
        raise ValueError(f"Unknown config(s): {', '.join(unknown_cfg)}")

    backends = [b.strip() for b in args.backends.split(",") if b.strip()]
    unknown_be = [b for b in backends if b not in ("llvm", "cranelift")]
    if unknown_be:
        raise ValueError(f"Unknown backend(s): {', '.join(unknown_be)}")

    extra_flags = (
        shlex.split(args.talqor_extra_flags)
        if args.talqor_extra_flags.strip()
        else []
    )
    msvc_llvm_env = load_msvc_llvm_env(Path(args.vcvars), DEFAULT_LLVM_BIN_DIR)
    talqor_bin = resolve_binary(
        args.talqor_bin,
        DEFAULT_TALQOR_BIN,
        "talqor",
        fallbacks=(FALLBACK_FROZEN_TALQOR_BIN,),
    )
    tq_ver = query_version([str(talqor_bin), "version"], env=msvc_llvm_env)
    has_lto, _ = has_thinlto_runtime(talqor_bin)
    thinlto_active = (not args.no_lto) and has_lto

    FUZZ_BUILD_DIR.mkdir(parents=True, exist_ok=True)
    FUZZ_RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    exe_suffix = ".exe" if platform.system() == "Windows" else ""

    seed_reports: List[Dict[str, object]] = []
    failures: List[Dict[str, object]] = []
    total_executions = 0

    for offset in range(args.seeds):
        seed = args.seed_start + offset
        prof = PROFILES[offset % len(PROFILES)] if args.profile == "all" else args.profile
        src_text, gen_meta = generate_fuzz_program(
            seed, nodes=args.nodes, ops=args.ops, profile=prof
        )
        src_path = FUZZ_BUILD_DIR / f"fuzz_seed_{seed}_{prof}.tq"
        src_path.write_text(src_text, encoding="utf-8", newline="\n")

        ref_oracle: Optional[str] = None
        ref_residual: Optional[int] = None
        seed_failed = False
        per_run: Dict[str, Dict[str, object]] = {}

        for backend in backends:
            for cfg in configs:
                run_key = f"{backend}:{cfg}"
                total_executions += 1
                stem = FUZZ_BUILD_DIR / f"fuzz_{seed}_{backend}_{cfg}"
                exe = FUZZ_BUILD_DIR / f"fuzz_{seed}_{backend}_{cfg}{exe_suffix}"

                used_thinlto = backend == "llvm" and thinlto_active
                build_cmd = [
                    str(talqor_bin),
                    "build",
                    str(src_path),
                    "-O2",
                    f"--backend={backend}",
                ]
                if backend == "llvm":
                    build_cmd.append("--llvm-opt=O2")
                    if used_thinlto:
                        build_cmd.append("--thinlto")
                if not args.no_counters:
                    build_cmd.append("--runtime-counters-json")
                build_cmd.extend(FUZZ_CONFIGS[cfg])
                build_cmd.extend(extra_flags)
                build_cmd.extend(["-o", str(stem)])

                try:
                    try:
                        run_checked(
                            build_cmd,
                            cwd=FUZZ_BUILD_DIR,
                            env=msvc_llvm_env,
                            timeout_sec=180.0,
                            label=f"Build seed={seed} ({run_key})",
                        )
                    except RuntimeError as err:
                        if used_thinlto and "ThinLTO runtime" in str(err):
                            print(
                                f"  [warn] ThinLTO runtime mismatch on seed={seed} ({run_key}); "
                                "falling back to non-LTO LLVM -O2.",
                                file=sys.stderr,
                            )
                            thinlto_active = False
                            used_thinlto = False
                            fb = [c for c in build_cmd if c != "--thinlto"]
                            run_checked(
                                fb,
                                cwd=FUZZ_BUILD_DIR,
                                env=msvc_llvm_env,
                                timeout_sec=180.0,
                                label=f"Build seed={seed} ({run_key} non-LTO)",
                            )
                        else:
                            raise

                    stdout, stderr, elapsed = run_checked(
                        [str(exe)],
                        cwd=FUZZ_BUILD_DIR,
                        env=msvc_llvm_env,
                        timeout_sec=args.timeout,
                        label=f"Run seed={seed} ({run_key})",
                    )
                    oracle = parse_fuzz_stdout(stdout, f"seed={seed} ({run_key})")
                    run_info: Dict[str, object] = {
                        "oracle": oracle,
                        "thinlto": used_thinlto,
                        "elapsed_sec": round(elapsed, 4),
                    }

                    if ref_oracle is None:
                        ref_oracle = oracle
                    elif oracle != ref_oracle:
                        raise RuntimeError(
                            f"Differential stdout mismatch on seed={seed} ({run_key}):\n"
                            f"  ref: {ref_oracle}\n  got: {oracle}"
                        )

                    if not args.no_counters:
                        raw_cnt = parse_counters_output(
                            "RESULT verified=true\n",
                            stderr,
                            f"Counters seed={seed} ({run_key})",
                        )
                        cnt_sum = summarize_counters(raw_cnt)
                        residual = int(cnt_sum["static_residual"])
                        run_info["counters"] = cnt_sum
                        if residual < 0 or residual > args.max_static_residual:
                            raise RuntimeError(
                                f"Leak on seed={seed} ({run_key}): "
                                f"static_residual={residual} outside [0, {args.max_static_residual}]"
                            )
                        if ref_residual is None:
                            ref_residual = residual
                        elif residual != ref_residual:
                            raise RuntimeError(
                                f"Differential leak on seed={seed} ({run_key}): "
                                f"static_residual={residual} != ref {ref_residual}"
                            )
                        if (
                            args.assert_sscc_zero_purple
                            and cfg.startswith("sscc")
                            and int(cnt_sum["purple_enqueued"]) != 0
                        ):
                            raise RuntimeError(
                                f"SSCC purple_enqueued={cnt_sum['purple_enqueued']} != 0 "
                                f"on seed={seed} ({run_key})"
                            )

                    per_run[run_key] = run_info
                except Exception as exc:
                    seed_failed = True
                    FUZZ_FAIL_DIR.mkdir(parents=True, exist_ok=True)
                    saved = FUZZ_FAIL_DIR / f"seed_{seed}_{prof}.tq"
                    saved.write_text(src_text, encoding="utf-8", newline="\n")
                    failures.append(
                        {
                            "seed": seed,
                            "profile": prof,
                            "run_key": run_key,
                            "repro_path": str(saved),
                            "error": str(exc),
                        }
                    )
                    print(f"[FAIL] seed={seed} ({prof}) [{run_key}]: {exc}", file=sys.stderr)

        status = "FAIL" if seed_failed else "PASS"
        print(
            f"[fuzz {offset + 1:3d}/{args.seeds}] seed={seed} profile={prof:20s} -> {status}"
        )
        seed_reports.append(
            {
                **gen_meta,
                "status": status,
                "runs": per_run,
            }
        )

    payload = {
        "meta": {
            "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "talqor_bin": str(talqor_bin),
            "talqor_version": tq_ver,
            "thinlto_active": thinlto_active,
            "seeds": args.seeds,
            "seed_start": args.seed_start,
            "profile": args.profile,
            "backends": backends,
            "configs": configs,
            "max_static_residual": args.max_static_residual,
            "total_executions": total_executions,
            "failure_count": len(failures),
        },
        "failures": failures,
        "seeds": seed_reports,
    }

    json_out = Path(args.json_out)
    json_out.parent.mkdir(parents=True, exist_ok=True)
    with json_out.open("w", encoding="utf-8", newline="\n") as fh:
        json.dump(payload, fh, indent=2)
        fh.write("\n")

    print(
        f"\n[fuzz] Done: {args.seeds} seeds, {total_executions} executions, "
        f"{len(failures)} failures. Report: {json_out}"
    )
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
