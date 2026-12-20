#!/usr/bin/env python3
"""Milestone 4.0c Independent Python Shadow Graph Oracle & Delta-Shrinking Harness.

Independently models Talqor's heap semantics (object IDs, monotonic slab reuse
epochs, multigraph strong edges, external root multiset, `StoreCopy`/`StoreMove`/
borrow discipline, `WeakControlBlock` observers, and exact root reachability)
to verify cycle-collector executions beyond same-source differential testing.

Checked invariants on every runtime JSONL snapshot (`TALQOR_SSCC_ORACLE_LOG`):
  - After every Major GC / teardown:  V_runtime == Reachable(G, R)
  - After every ordinary step / Minor GC:  Reachable(G, R) <= V_runtime
  - Base SSCC (non-compressed):  G[V_cyc \\ W] is a DAG (W = S_new U S_old)
  - Structural:  S_new & S_old == empty, W <= V_cyc, header-bit bijection,
                 rc(o) >= deg^-_heap(o) (exact == when roots accounted),
                 monotonic alloc_epoch across slab reuse, weak observer parity,
                 edge-for-edge bound multigraph equality, and purple_enqueued == 0.

Also provides:
  - Deterministic trace generators across 10 graph/ownership profiles
  - Zeller-Hildebrandt `ddmin` delta-shrinking reducer with failure-class pinning
  - Deterministic JSON & standalone `.tq` replay (`--replay`)
  - Counterexample regression suite (`--regression-suite`) covering every
    representative choice of the 4-node asymmetric split and 2-node self-loop
  - Self-contained fault-injection test suite (`--self-test`, zero talqor needed)
"""
from __future__ import annotations

import argparse
from collections import Counter, deque
from dataclasses import dataclass, field
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import re
import shlex
import sys
from typing import Any, Callable, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

SCALE_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCALE_DIR.parent.parent
AWFY_DIR = SCALE_DIR.parent / "awfy"
DEFAULT_FAIL_DIR = SCALE_DIR / "results" / "oracle_failures"
DEFAULT_BUILD_DIR = SCALE_DIR / "build" / "oracle"
ARCHIVED_FAILURES_DIR = REPO_ROOT / "bench" / "baselines" / "phase3d_pre_refactor" / "failures"

if str(AWFY_DIR) not in sys.path:
    sys.path.insert(0, str(AWFY_DIR))
if str(SCALE_DIR) not in sys.path:
    sys.path.insert(0, str(SCALE_DIR))

PROFILES: Tuple[str, ...] = (
    "self_loop",
    "multiedge",
    "multi_cycle_split",
    "weak_upgrade",
    "borrowed_cross_fn",
    "ownership_move",
    "slab_reuse",
    "deep_chain",
    "arbitrary_gc",
    "mixed",
)

COLLECTOR_CONFIGS: Dict[str, Tuple[str, ...]] = {
    "br_fixed": ("--cycle-collector=br-fixed",),
    "br_adaptive": ("--cycle-collector=br-adaptive",),
    "sscc_raw": ("--cycle-collector=sscc", "--no-sscc-elision"),
    "sscc": ("--cycle-collector=sscc",),
    "sscc_fvs": ("--cycle-collector=sscc", "--sscc-compress-fvs"),
    "sscc_comp": ("--cycle-collector=sscc", "--sscc-compress-scc"),
}

FVS_DAG_CONFIGS: Tuple[str, ...] = ("sscc", "sscc_raw", "sscc_fvs")
COMPRESS_SCC_OVERRIDE_NOTE = (
    "sscc_compress_scc_overrides_compress_fvs "
    "(crates/talqor/src/runtime_sscc.rs:804: use_fvs = compress_fvs && is_major && !compress_scc)"
)

TAG_OBJECT = 5
TAG_LIST = 6
TAG_TUPLE = 7
TAG_DICT = 8
TAG_CLOSURE = 9
TAG_ITERATOR = 10
TAG_TASK = 11

ORACLE_OBS_RE = re.compile(r"^ORACLE_OBS\s+(-?\d+)\s+(\d+)\s+(\d+)\s*(\S*)\s*$")
ORACLE_CHECK_RE = re.compile(
    r"^ORACLE_CHECK\s+(\d+)\s+(\S+)\s+(\d+)\s+(\d+)\s+(\d+)\s+verified=true\s*$"
)


# ---------------------------------------------------------------------------
# Pure-data trace representation (JSON-serializable for shrinking & replay)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class TraceOp:
    op: str
    args: Dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> Dict[str, Any]:
        return {"op": self.op, "args": dict(self.args)}

    @staticmethod
    def from_dict(raw: Mapping[str, Any]) -> "TraceOp":
        return TraceOp(op=str(raw["op"]), args=dict(raw.get("args", {})))


@dataclass
class Trace:
    seed: int
    profile: str
    nodes: int
    ops: List[TraceOp]
    meta: Dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> Dict[str, Any]:
        return {
            "seed": self.seed,
            "profile": self.profile,
            "nodes": self.nodes,
            "ops": [o.to_dict() for o in self.ops],
            "meta": dict(self.meta),
        }

    @staticmethod
    def from_dict(raw: Mapping[str, Any]) -> "Trace":
        return Trace(
            seed=int(raw["seed"]),
            profile=str(raw["profile"]),
            nodes=int(raw["nodes"]),
            ops=[TraceOp.from_dict(x) for x in raw.get("ops", [])],
            meta=dict(raw.get("meta", {})),
        )

    def canonical_hash(self) -> str:
        payload = json.dumps(
            {"nodes": self.nodes, "ops": [o.to_dict() for o in self.ops]},
            sort_keys=True,
            separators=(",", ":"),
        )
        return hashlib.sha256(payload.encode("utf-8")).hexdigest()[:16]


@dataclass
class OracleFailure:
    kind: str
    step_id: int
    event: str
    message: str
    details: Dict[str, Any] = field(default_factory=dict)

    def __str__(self) -> str:
        return f"[{self.kind}] step={self.step_id} event={self.event}: {self.message}"


# ---------------------------------------------------------------------------
# Iterative graph algorithms (safe for 50k+ deep chains)
# ---------------------------------------------------------------------------

def is_dag(
    nodes: Iterable[Any],
    adj: Mapping[Any, Sequence[Any]],
    excluded: Set[Any] = frozenset(),
) -> Tuple[bool, Optional[List[Any]]]:
    """Return `(True, None)` iff induced subgraph `G[nodes \\ excluded]` is a DAG.

    Uses iterative Kahn's algorithm for linear-time confirmation, falling back to
    iterative 3-color DFS on the non-peeled remainder to extract an exact closed
    cycle witness `[u, ..., u]` (including self-loops `[u, u]`).
    """
    active: Set[Any] = {u for u in nodes if u not in excluded}
    if not active:
        return True, None

    indeg: Dict[Any, int] = {u: 0 for u in active}
    for u in active:
        for v in adj.get(u, ()):
            if v in active:
                if v == u:
                    return False, [u, u]
                indeg[v] += 1

    q: deque[Any] = deque(u for u, d in indeg.items() if d == 0)
    peeled = 0
    while q:
        u = q.popleft()
        peeled += 1
        for v in adj.get(u, ()):
            if v in indeg:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)

    if peeled == len(active):
        return True, None

    # Extract a concrete cycle from nodes still having positive in-degree.
    rem = {u for u, d in indeg.items() if d > 0}
    color: Dict[Any, int] = {}  # 0/absent=white, 1=gray, 2=black
    parent: Dict[Any, Any] = {}
    for start in sorted(rem, key=str):
        if color.get(start, 0) != 0:
            continue
        color[start] = 1
        stack: List[Tuple[Any, int, List[Any]]] = [
            (start, 0, [v for v in adj.get(start, ()) if v in rem])
        ]
        while stack:
            u, idx, nbrs = stack[-1]
            if idx >= len(nbrs):
                color[u] = 2
                stack.pop()
                continue
            stack[-1] = (u, idx + 1, nbrs)
            v = nbrs[idx]
            cv = color.get(v, 0)
            if cv == 1:
                cycle = [v]
                cur = u
                seen_guard = 0
                while cur != v and seen_guard <= len(rem):
                    cycle.append(cur)
                    cur = parent[cur]
                    seen_guard += 1
                cycle.append(v)
                cycle.reverse()
                return False, cycle
            if cv == 0:
                parent[v] = u
                color[v] = 1
                stack.append((v, 0, [w for w in adj.get(v, ()) if w in rem]))
    return False, sorted(rem, key=str)[:16]


def reachable_iterative(roots: Iterable[int], adj: Mapping[int, Sequence[int]]) -> Set[int]:
    visited: Set[int] = set()
    q: deque[int] = deque()
    for r in roots:
        if r not in visited:
            visited.add(r)
            q.append(r)
    while q:
        u = q.popleft()
        for v in adj.get(u, ()):
            if v not in visited:
                visited.add(v)
                q.append(v)
    return visited


def compute_sccs_iterative(
    nodes: Iterable[Any],
    adj: Mapping[Any, Sequence[Any]],
) -> List[Tuple[List[Any], bool]]:
    """Iterative Tarjan SCC returning `(members, is_cyclic)` pairs."""
    node_list = list(nodes)
    node_set = set(node_list)
    index: Dict[Any, int] = {}
    lowlink: Dict[Any, int] = {}
    on_stack: Set[Any] = set()
    tstack: List[Any] = []
    next_idx = 0
    sccs: List[Tuple[List[Any], bool]] = []

    for start in node_list:
        if start in index:
            continue
        index[start] = lowlink[start] = next_idx
        next_idx += 1
        tstack.append(start)
        on_stack.add(start)
        call: List[Tuple[Any, int, List[Any]]] = [
            (start, 0, [v for v in adj.get(start, ()) if v in node_set])
        ]
        while call:
            u, eidx, nbrs = call[-1]
            if eidx < len(nbrs):
                call[-1] = (u, eidx + 1, nbrs)
                v = nbrs[eidx]
                if v not in index:
                    index[v] = lowlink[v] = next_idx
                    next_idx += 1
                    tstack.append(v)
                    on_stack.add(v)
                    call.append((v, 0, [w for w in adj.get(v, ()) if w in node_set]))
                elif v in on_stack and index[v] < lowlink[u]:
                    lowlink[u] = index[v]
            else:
                call.pop()
                if call:
                    p = call[-1][0]
                    if lowlink[u] < lowlink[p]:
                        lowlink[p] = lowlink[u]
                if lowlink[u] == index[u]:
                    members: List[Any] = []
                    while True:
                        w = tstack.pop()
                        on_stack.remove(w)
                        members.append(w)
                        if w == u:
                            break
                    self_loop = any(v == u for v in adj.get(u, ()))
                    is_cyclic = len(members) > 1 or self_loop
                    sccs.append((members, is_cyclic))
    return sccs


# ---------------------------------------------------------------------------
# Independent Shadow Heap Reference Model
# ---------------------------------------------------------------------------

@dataclass
class ShadowObj:
    obj_id: int
    kind: str  # "Node" | "Leaf" | "Holder" | "DynBagNode" | "List" | "WeakObs"
    cycle_capable: bool
    alive: bool = True
    alloc_epoch: int = 0
    strong_fields: Dict[str, Optional[int]] = field(default_factory=dict)
    kids: List[Optional[int]] = field(default_factory=list)
    weak_fields: Dict[str, Optional[int]] = field(default_factory=dict)
    expected_id: Optional[int] = None

    def iter_strong_targets(self) -> Iterable[int]:
        for target in self.strong_fields.values():
            if target is not None:
                yield target
        for target in self.kids:
            if target is not None:
                yield target


@dataclass
class WeakObserver:
    obs_id: int
    target_id: int
    expected_id: int
    expired: bool = False


class ShadowHeap:
    """Independent reference semantics matching Talqor ARC + Weak + strong graphs.

    Tracks:
      - Exact strong multigraph edges (parallel `a`/`b` fields + `kids` list)
      - Exact external root multiset (`Counter[int]`) + explicit slot table
      - Exact `StoreCopy` (retain-before-release) vs `StoreMove` (zero-retain ownership transfer)
      - Non-owning borrows (verified live, zero rc mutation)
      - `WeakControlBlock` liveness/expiration mirroring `runtime.rs:5939-5983`
      - Immediate ARC 0-rc cascading free on every drop/overwrite
      - Monotonic `alloc_epoch` counter across allocations
    """

    def __init__(self, num_slots: int) -> None:
        if num_slots < 2:
            raise ValueError(f"ShadowHeap requires >= 2 slots (got {num_slots})")
        self.num_slots = num_slots
        self.next_epoch = 1
        self.next_obj_id = 1
        self.next_user_id = 1
        self.objs: Dict[int, ShadowObj] = {}
        self.root_slots: List[Optional[int]] = [None] * num_slots
        self.roots: Counter[int] = Counter()
        self.weak_obs: List[WeakObserver] = []
        self.obs_ids: Set[int] = set()
        self.last_step_id = 0
        self.teardown_done = False

    def _alloc(
        self,
        kind: str,
        *,
        obj_id: Optional[int] = None,
        cycle_capable: bool = True,
        expected_id: Optional[int] = None,
    ) -> ShadowObj:
        if obj_id is None:
            oid = self.next_obj_id
            self.next_obj_id += 1
        else:
            oid = obj_id
            if oid in self.objs:
                # Guarantee distinct internal IDs if a shrunk trace replays an explicit ID.
                oid = max(self.next_obj_id, max(self.objs.keys()) + 1)
                self.next_obj_id = oid + 1
            else:
                self.next_obj_id = max(self.next_obj_id, oid + 1)
        epoch = self.next_epoch
        self.next_epoch += 1
        obj = ShadowObj(
            obj_id=oid,
            kind=kind,
            cycle_capable=cycle_capable,
            alive=True,
            alloc_epoch=epoch,
            expected_id=expected_id if expected_id is not None else oid,
        )
        self.objs[oid] = obj
        return obj

    def _retain_root(self, oid: Optional[int]) -> None:
        if oid is None:
            return
        obj = self.objs[oid]
        assert obj.alive, f"retain on dead object {oid}"
        self.roots[oid] += 1

    def _release_root(self, oid: Optional[int]) -> None:
        if oid is None:
            return
        cur = self.roots[oid]
        assert cur > 0, f"root underflow releasing object {oid}"
        if cur == 1:
            del self.roots[oid]
        else:
            self.roots[oid] = cur - 1
        self._cascade_zero_rc([oid])

    def heap_indegrees(self) -> Counter[int]:
        deg: Counter[int] = Counter()
        for obj in self.objs.values():
            if not obj.alive:
                continue
            for tgt in obj.iter_strong_targets():
                deg[tgt] += 1
        return deg

    def expected_rc(self, oid: int) -> int:
        obj = self.objs.get(oid)
        if obj is None or not obj.alive:
            return 0
        deg = self.heap_indegrees()
        return deg[oid] + self.roots[oid]

    def _expire_weak_to(self, dead_oid: int) -> None:
        for w in self.weak_obs:
            if w.target_id == dead_oid:
                w.expired = True

    def _cascade_zero_rc(self, candidates: Sequence[int]) -> List[int]:
        """Iterative ARC 1->0 cascade free (exact model of zero-rc immediate drop)."""
        freed: List[int] = []
        work: deque[int] = deque(candidates)
        in_work: Set[int] = set(candidates)
        deg = self.heap_indegrees()
        while work:
            oid = work.popleft()
            in_work.discard(oid)
            obj = self.objs.get(oid)
            if obj is None or not obj.alive:
                continue
            if self.roots[oid] + deg[oid] != 0:
                continue
            obj.alive = False
            freed.append(oid)
            self._expire_weak_to(oid)
            children = list(obj.iter_strong_targets())
            obj.strong_fields.clear()
            obj.kids.clear()
            obj.weak_fields.clear()
            for ch in children:
                deg[ch] -= 1
                if deg[ch] == 0 and self.roots[ch] == 0 and ch not in in_work:
                    work.append(ch)
                    in_work.add(ch)
        return freed

    def set_root_slot(self, slot: int, new_oid: Optional[int], *, move: bool = False) -> None:
        """Assign `root_slots[slot] = new_oid` (retain-new before release-old)."""
        s = slot % self.num_slots
        old = self.root_slots[s]
        if not move:
            self._retain_root(new_oid)
        self.root_slots[s] = new_oid
        self._release_root(old)

    def store_copy(self, dst_oid: int, field_name: str, val_oid: Optional[int]) -> None:
        """`StoreCopy`: retain incoming value -> overwrite slot -> release old value."""
        dst = self.objs[dst_oid]
        assert dst.alive, f"store_copy on dead dst {dst_oid}"
        if val_oid is not None:
            assert self.objs[val_oid].alive, f"store_copy of dead val {val_oid}"
            self._retain_root(val_oid)
        old = dst.strong_fields.get(field_name)
        dst.strong_fields[field_name] = val_oid
        if val_oid is not None:
            # Transferred retained ref into heap edge without net root delta.
            if self.roots[val_oid] == 1:
                del self.roots[val_oid]
            else:
                self.roots[val_oid] -= 1
        if old is not None:
            self._cascade_zero_rc([old])

    def store_move(self, dst_slot: int, field_name: str, src_slot: int) -> None:
        """`StoreMove`: consume owning root from `src_slot` (retain_new == 0)."""
        ds = dst_slot % self.num_slots
        ss = src_slot % self.num_slots
        dst_oid = self.root_slots[ds]
        val_oid = self.root_slots[ss]
        if dst_oid is None:
            # Null receiver: moved value is simply dropped.
            self.root_slots[ss] = None
            self._release_root(val_oid)
            return
        dst = self.objs[dst_oid]
        assert dst.alive
        # Detach source root first (ownership moves into the heap slot or drops if overwritten).
        self.root_slots[ss] = None
        if val_oid is not None:
            if self.roots[val_oid] == 1:
                del self.roots[val_oid]
            else:
                self.roots[val_oid] -= 1
        old = dst.strong_fields.get(field_name)
        dst.strong_fields[field_name] = val_oid
        if old is not None:
            self._cascade_zero_rc([old])

    def borrow_read(self, oid: int) -> ShadowObj:
        """Non-owning borrow: asserts liveness without mutating root multiplicity."""
        obj = self.objs[oid]
        assert obj.alive, f"borrow_read on dead object {oid}"
        return obj

    def weak_downgrade(self, target_oid: int) -> WeakObserver:
        assert self.objs[target_oid].alive, f"weak_downgrade on dead object {target_oid}"
        obs_obj = self._alloc("WeakObs", cycle_capable=False, expected_id=target_oid)
        self.roots[obs_obj.obj_id] += 1  # held alive by `obs: list[WeakObs?]`
        obs = WeakObserver(obs_id=obs_obj.obj_id, target_id=target_oid, expected_id=target_oid)
        self.weak_obs.append(obs)
        self.obs_ids.add(obs.obs_id)
        return obs

    def weak_upgrade(self, obs_idx: int) -> Optional[int]:
        if not self.weak_obs:
            return None
        w = self.weak_obs[obs_idx % len(self.weak_obs)]
        if w.expired:
            return None
        tgt = self.objs.get(w.target_id)
        if tgt is None or not tgt.alive:
            w.expired = True
            return None
        return tgt.obj_id

    def alloc_node(self, explicit_id: Optional[int] = None, *, with_obs: bool = True) -> int:
        user_id = self.next_user_id if explicit_id is None else explicit_id
        self.next_user_id = max(self.next_user_id + 1, user_id + 1)
        node = self._alloc("Node", cycle_capable=True, expected_id=user_id)
        # Model `Node.leaf` child (acyclic).
        leaf = self._alloc("Leaf", cycle_capable=False)
        node.strong_fields["leaf"] = leaf.obj_id
        self.roots[node.obj_id] += 1
        if with_obs:
            self.weak_downgrade(node.obj_id)
        return node.obj_id

    def user_id_of(self, oid: int) -> int:
        obj = self.objs[oid]
        return obj.expected_id if obj.expected_id is not None else oid

    def user_id_map(self) -> Dict[int, int]:
        """Map live Talqor `oracle_bind` user_id -> internal ShadowHeap `obj_id`."""
        return {
            self.user_id_of(oid): oid
            for oid, obj in self.objs.items()
            if obj.alive and obj.kind in ("Node", "DynBagNode")
        }

    def reachable_user_node_ids(self) -> Set[int]:
        return {self.user_id_of(oid) for oid in self.reachable_node_ids()}

    def alive_ids(self, *, kind: Optional[str] = None, cycle_capable_only: bool = False) -> Set[int]:
        out: Set[int] = set()
        for oid, obj in self.objs.items():
            if not obj.alive:
                continue
            if kind is not None and obj.kind != kind:
                continue
            if cycle_capable_only and not obj.cycle_capable:
                continue
            out.add(oid)
        return out

    def strong_adj(self) -> Dict[int, List[int]]:
        adj: Dict[int, List[int]] = {}
        for oid, obj in self.objs.items():
            if obj.alive:
                adj[oid] = list(obj.iter_strong_targets())
        return adj

    def reachable_from_roots(self) -> Set[int]:
        return reachable_iterative(self.roots.keys(), self.strong_adj())

    def reachable_node_ids(self) -> Set[int]:
        return {oid for oid in self.reachable_from_roots() if self.objs[oid].kind == "Node"}

    def bound_node_strong_edges(self) -> Dict[int, Counter[int]]:
        """Multiset of outgoing `Node -> Node` strong edges for every alive `Node`."""
        out: Dict[int, Counter[int]] = {}
        for oid, obj in self.objs.items():
            if not obj.alive or obj.kind != "Node":
                continue
            ctr: Counter[int] = Counter()
            for tgt in obj.iter_strong_targets():
                t_obj = self.objs.get(tgt)
                if t_obj is not None and t_obj.alive and t_obj.kind == "Node":
                    ctr[tgt] += 1
            out[oid] = ctr
        return out

    def check_accounting_invariant(self) -> None:
        """Verify fundamental ARC invariant rc(o) == deg^-_heap(o) + deg^-_root(o)."""
        deg = self.heap_indegrees()
        for oid, obj in self.objs.items():
            if obj.alive:
                rc = deg[oid] + self.roots[oid]
                assert rc >= 1, f"Alive object {oid} has rc={rc}"
            else:
                assert self.roots[oid] == 0, f"Dead object {oid} still rooted"
                assert deg[oid] == 0, f"Dead object {oid} still has heap indeg={deg[oid]}"

    def collect_garbage_major(self) -> List[int]:
        """Exact reference Major GC: reclaim all alive objects not reachable from roots."""
        reach = self.reachable_from_roots()
        reclaimed: List[int] = []
        for oid, obj in self.objs.items():
            if obj.alive and oid not in reach:
                obj.alive = False
                obj.strong_fields.clear()
                obj.kids.clear()
                obj.weak_fields.clear()
                self._expire_weak_to(oid)
                reclaimed.append(oid)
        reclaimed.sort()
        return reclaimed

    def apply_op(self, step: TraceOp) -> str:
        """Apply one `TraceOp` and return the resulting event label."""
        op = step.op
        a = step.args

        if op == "alloc_slot":
            oid = self.alloc_node()
            self.set_root_slot(int(a["slot"]), oid, move=True)
            return "step"

        if op == "store_copy":
            u = self.root_slots[int(a["u"]) % self.num_slots]
            v = self.root_slots[int(a["v"]) % self.num_slots]
            if u is not None:
                self.borrow_read(u)
                if v is not None:
                    self.borrow_read(v)
                self.store_copy(u, str(a["field"]), v)
            return "step"

        if op == "store_move":
            self.store_move(int(a["dst"]), str(a["field"]), int(a["src"]))
            return "step"

        if op == "clear_edge":
            u = self.root_slots[int(a["u"]) % self.num_slots]
            if u is not None:
                self.store_copy(u, str(a["field"]), None)
            return "step"

        if op == "set_weak":
            u = self.root_slots[int(a["u"]) % self.num_slots]
            v = self.root_slots[int(a["v"]) % self.num_slots]
            if u is not None:
                self.objs[u].weak_fields["w"] = v
            return "step"

        if op == "drop_root":
            self.set_root_slot(int(a["slot"]), None, move=True)
            return "step"

        if op == "append_kid":
            u = self.root_slots[int(a["u"]) % self.num_slots]
            v = self.root_slots[int(a["v"]) % self.num_slots]
            if u is not None and v is not None:
                self.borrow_read(u)
                self.borrow_read(v)
                self.objs[u].kids.append(v)
                if len(self.objs[u].kids) > 4:
                    old = self.objs[u].kids[0]
                    self.objs[u].kids[0] = None
                    if old is not None:
                        self._cascade_zero_rc([old])
            return "step"

        if op == "clear_kid":
            u = self.root_slots[int(a["u"]) % self.num_slots]
            if u is not None and self.objs[u].kids:
                idx = int(a["idx"]) % len(self.objs[u].kids)
                old = self.objs[u].kids[idx]
                self.objs[u].kids[idx] = None
                if old is not None:
                    self._cascade_zero_rc([old])
            return "step"

        if op == "self_loop":
            oid = self.alloc_node()
            self.store_copy(oid, "a", oid)
            self.objs[oid].weak_fields["w"] = oid
            if bool(a.get("keep", False)):
                self.set_root_slot(int(a["slot"]), oid, move=True)
            else:
                self._release_root(oid)
            return "step"

        if op == "borrowed_rc1":
            keep = bool(a.get("keep", False))
            self_alias = bool(a.get("self_alias", False))
            if self_alias:
                h = self._alloc("Holder", cycle_capable=True)
                self.roots[h.obj_id] += 1
                n1 = self.alloc_node()
                self.store_copy(h.obj_id, "slot", n1)
                self._release_root(n1)
                p = self.borrow_read(h.obj_id).strong_fields["slot"]
                assert p is not None
                self.store_copy(p, "a", p)
                if keep:
                    self.set_root_slot(int(a["slot"]), p, move=False)
                self.store_copy(h.obj_id, "slot", None)
                self._release_root(h.obj_id)
                self.next_user_id += 1  # match emitter's `next_id += 2`
            else:
                ha = self._alloc("Holder", cycle_capable=True)
                hb = self._alloc("Holder", cycle_capable=True)
                self.roots[ha.obj_id] += 1
                self.roots[hb.obj_id] += 1
                n1 = self.alloc_node()
                n2 = self.alloc_node()
                self.store_copy(ha.obj_id, "slot", n1)
                self.store_copy(hb.obj_id, "slot", n2)
                self._release_root(n1)
                self._release_root(n2)
                pa = self.borrow_read(ha.obj_id).strong_fields["slot"]
                pb = self.borrow_read(hb.obj_id).strong_fields["slot"]
                assert pa is not None and pb is not None
                self.store_copy(pa, "a", pb)
                self.store_copy(pb, "a", pa)
                if keep:
                    self.set_root_slot(int(a["slot"]), pa, move=False)
                self.store_copy(ha.obj_id, "slot", None)
                self.store_copy(hb.obj_id, "slot", None)
                self._release_root(ha.obj_id)
                self._release_root(hb.obj_id)
            return "step"

        if op == "weak_upgrade":
            res = self.weak_upgrade(int(a["obs_idx"]))
            if bool(a.get("keep", False)) and res is not None:
                self.set_root_slot(int(a["slot"]), res, move=False)
            return "step"

        if op == "build_2node_selfloop":
            sa = int(a["slot_a"]) % self.num_slots
            sb = int(a["slot_b"]) % self.num_slots
            if sa == sb:
                sb = (sa + 1) % self.num_slots
            na = self.alloc_node()
            nb = self.alloc_node()
            self.store_copy(na, "a", nb)
            self.store_copy(nb, "a", na)
            self.store_copy(nb, "b", nb)
            self.set_root_slot(sa, na, move=True)
            self.set_root_slot(sb, nb, move=True)
            return "step"

        if op == "build_4node_asym":
            base = int(a["slot_a"]) % self.num_slots
            slots = [(base + i) % self.num_slots for i in range(4)]
            if len(set(slots)) < 4:
                # Guarantee distinct slots when nodes >= 4 (fallback aliases harmlessly if nodes < 4).
                slots = [i % self.num_slots for i in range(4)]
            na = self.alloc_node()
            nb = self.alloc_node()
            nc = self.alloc_node()
            nd = self.alloc_node()
            self.store_copy(na, "a", nb)
            self.store_copy(nb, "a", nc)
            self.store_copy(nc, "a", nd)
            self.store_copy(nd, "a", nc)
            self.store_copy(nd, "b", na)
            for s, nid in zip(slots, (na, nb, nc, nd)):
                self.set_root_slot(s, nid, move=True)
            return "step"

        if op == "build_figure8":
            sl = int(a["slot_l"]) % self.num_slots
            sr = int(a["slot_r"]) % self.num_slots
            if sl == sr:
                sr = (sl + 1) % self.num_slots
            na = self.alloc_node()
            nb = self.alloc_node()
            nc = self.alloc_node()
            nd = self.alloc_node()
            ne = self.alloc_node()
            self.store_copy(na, "a", nb)
            self.store_copy(nb, "a", nc)
            self.store_copy(nc, "a", na)
            self.store_copy(nd, "a", ne)
            self.store_copy(ne, "a", nd)
            self.store_copy(nb, "b", nd)
            self.store_copy(nd, "b", nb)
            self.set_root_slot(sl, na, move=True)
            if bool(a.get("root_right", False)):
                self.set_root_slot(sr, nd, move=True)
            else:
                self._release_root(nd)
            self._release_root(nb)
            self._release_root(nc)
            self._release_root(ne)
            return "step"

        if op == "sever_figure8":
            sl = int(a["slot_l"]) % self.num_slots
            sr = int(a["slot_r"]) % self.num_slots
            if sl == sr:
                sr = (sl + 1) % self.num_slots
            lr = self.root_slots[sl]
            if lr is not None:
                fb = self.objs[lr].strong_fields.get("a")
                if fb is not None:
                    fd = self.objs[fb].strong_fields.get("b")
                    if fd is not None:
                        self.store_copy(fd, "b", None)
                    self.store_copy(fb, "b", None)
            if bool(a.get("drop_left_first", False)):
                self.set_root_slot(sl, None, move=True)
            else:
                self.set_root_slot(sr, None, move=True)
            return "step"

        if op == "container_cycle":
            # 1. Self-referential dynamic list[any] holding a WeakObs-tracked Node.
            dl = self._alloc("List", cycle_capable=True)
            self.roots[dl.obj_id] += 1
            tracked = self.alloc_node()
            dl.kids.extend([dl.obj_id, tracked])
            self._release_root(tracked)
            self._release_root(dl.obj_id)
            # 2. DynBagNode cyclic with dynamic list[any] pointing to closed-SCC Node.
            cyc_n = self.alloc_node()
            db_uid = self.next_user_id
            self.next_user_id += 1
            db = self._alloc("DynBagNode", cycle_capable=True, expected_id=db_uid)
            self.roots[db.obj_id] += 1
            dyn_l = self._alloc("List", cycle_capable=True)
            self.roots[dyn_l.obj_id] += 1
            dyn_l.kids.extend([db.obj_id, cyc_n])
            self.store_copy(db.obj_id, "bag", dyn_l.obj_id)
            self.store_copy(db.obj_id, "link", cyc_n)
            self._release_root(cyc_n)
            self._release_root(dyn_l.obj_id)
            self._release_root(db.obj_id)
            # 3. Typed multiedge list[Node?].
            u = self.root_slots[int(a["u"]) % self.num_slots]
            v = self.root_slots[int(a["v"]) % self.num_slots]
            if u is not None and v is not None:
                self.objs[u].kids.append(v)
                if len(self.objs[u].kids) > 3:
                    old = self.objs[u].kids[0]
                    self.objs[u].kids[0] = None
                    if old is not None:
                        self._cascade_zero_rc([old])
            return "step"

        if op == "slab_reuse_burst":
            slot = int(a["slot"]) % self.num_slots
            count = int(a.get("count", 8))
            for _ in range(count):
                nid = self.alloc_node()
                self.set_root_slot(slot, nid, move=True)
                self.set_root_slot(slot, None, move=True)
            return "step"

        if op == "deep_chain":
            length = max(1, int(a.get("length", 64)))
            head = self.alloc_node(with_obs=False)
            self.weak_downgrade(head)
            tail = head
            for _ in range(length - 1):
                nxt = self.alloc_node(with_obs=False)
                self.store_copy(tail, "a", nxt)
                self._release_root(nxt)
                tail = nxt
            if bool(a.get("drop_immediately", False)):
                self._release_root(head)
            else:
                self.set_root_slot(int(a["slot"]), head, move=True)
            return "step"

        if op == "gc_collect":
            # Talqor's `gc_collect()` intrinsic always invokes Major GC (`run_sscc_collect(true)`).
            # Reserve Minor GC testing for thresholded allocations rather than explicit `gc_collect()`.
            self.collect_garbage_major()
            return "major_gc_exit"

        raise ValueError(f"Unknown TraceOp: {op}")

    def teardown(self) -> List[int]:
        for s in range(self.num_slots):
            self.set_root_slot(s, None, move=True)
        reclaimed = self.collect_garbage_major()
        self.teardown_done = True
        return reclaimed


# ---------------------------------------------------------------------------
# Snapshot Verifier (checks runtime JSONL dumps against ShadowHeap)
# ---------------------------------------------------------------------------

class SnapshotVerifier:
    """Stateful verifier checking monotonic epochs and invariants across snapshots."""

    def __init__(
        self,
        *,
        is_sscc: bool = True,
        check_fvs_dag: bool = True,
        check_bound_edges: bool = True,
        check_strict_rc: bool = False,
        check_reachability: bool = True,
        use_user_ids: bool = False,
    ) -> None:
        self.is_sscc = is_sscc
        self.check_fvs_dag = check_fvs_dag
        self.check_bound_edges = check_bound_edges
        self.check_strict_rc = check_strict_rc
        self.check_reachability = check_reachability
        self.use_user_ids = use_user_ids
        # Maps (tag, ptr) -> (last_epoch, currently_alive_in_prev_snapshot)
        self.seen_epochs: Dict[Tuple[int, int], Tuple[int, bool]] = {}

    def verify_snapshot(
        self,
        shadow: ShadowHeap,
        snapshot: Mapping[str, Any],
        *,
        observed_weak_live_ids: Optional[Set[int]] = None,
    ) -> Optional[OracleFailure]:
        event = str(snapshot.get("event", "step"))
        step_id = int(snapshot.get("step_id", 0))
        nodes_raw = snapshot.get("nodes", [])
        s_new_raw = [(int(t), int(p)) for t, p in snapshot.get("s_new", [])]
        s_old_raw = [(int(t), int(p)) for t, p in snapshot.get("s_old", [])]

        s_new_set = set(s_new_raw)
        s_old_set = set(s_old_raw)

        # 1. Witness set disjointness (`S_new & S_old == empty`).
        overlap = s_new_set & s_old_set
        if overlap:
            return OracleFailure(
                "header_bit_mismatch",
                step_id,
                event,
                f"S_new and S_old overlap on {len(overlap)} node(s): {sorted(overlap)[:4]}",
                {"overlap": sorted(overlap)[:8]},
            )

        live_map: Dict[Tuple[int, int], Mapping[str, Any]] = {}
        current_keys: Set[Tuple[int, int]] = set()
        bound_node_ids: Set[int] = set()
        oid_to_key: Dict[int, Tuple[int, int]] = {}
        cyc_nodes: Set[Tuple[int, int]] = set()
        adj: Dict[Tuple[int, int], List[Tuple[int, int]]] = {}
        heap_indeg: Counter[Tuple[int, int]] = Counter()

        for entry in nodes_raw:
            tag = int(entry["tag"])
            ptr = int(entry["ptr"])
            key = (tag, ptr)
            epoch = int(entry.get("epoch", 0))
            if key in live_map:
                return OracleFailure(
                    "epoch_reuse",
                    step_id,
                    event,
                    f"Duplicate live node entry for {key}",
                )
            prev = self.seen_epochs.get(key)
            if prev is not None:
                prev_epoch, was_alive = prev
                if was_alive and epoch != prev_epoch:
                    return OracleFailure(
                        "epoch_reuse",
                        step_id,
                        event,
                        f"Live node {key} epoch changed unexpectedly {prev_epoch} -> {epoch}",
                    )
                if (not was_alive) and epoch <= prev_epoch:
                    return OracleFailure(
                        "epoch_reuse",
                        step_id,
                        event,
                        f"Reused address {key} failed monotonic epoch check ({prev_epoch} -> {epoch})",
                        {"key": key, "prev_epoch": prev_epoch, "epoch": epoch},
                    )
            self.seen_epochs[key] = (epoch, True)
            live_map[key] = entry
            current_keys.add(key)

            if entry.get("cycle_capable", False):
                cyc_nodes.add(key)
            oid = entry.get("oid")
            if oid is not None:
                oid_int = int(oid)
                bound_node_ids.add(oid_int)
                oid_to_key[oid_int] = key

            edges = [(int(dt), int(dp)) for dt, dp in entry.get("edges", [])]
            adj[key] = edges
            for dst in edges:
                heap_indeg[dst] += 1

        # Mark absent keys as no longer alive for future slab-reuse epoch checks.
        for key, (ep, was_alive) in list(self.seen_epochs.items()):
            if was_alive and key not in current_keys:
                self.seen_epochs[key] = (ep, False)

        # 2. Check witness set liveness, cycle-capability, and header-bit bijection.
        for key in s_new_set:
            if key not in live_map:
                return OracleFailure(
                    "epoch_reuse",
                    step_id,
                    event,
                    f"Dangling pointer {key} present in S_new (not in live set)",
                )
        for key in s_old_set:
            if key not in live_map:
                return OracleFailure(
                    "epoch_reuse",
                    step_id,
                    event,
                    f"Dangling pointer {key} present in S_old (not in live set)",
                )

        if self.is_sscc:
            for key, entry in live_map.items():
                in_new = key in s_new_set
                in_old = key in s_old_set
                e_new = bool(entry.get("in_new", in_new))
                e_old = bool(entry.get("in_old", in_old))
                hdr_buf = bool(entry.get("hdr_buf", in_new or in_old))
                hdr_old = bool(entry.get("hdr_old", in_old))
                if e_new != in_new or e_old != in_old:
                    return OracleFailure(
                        "header_bit_mismatch",
                        step_id,
                        event,
                        f"Snapshot in_new/in_old mismatch on {key}",
                    )
                if hdr_buf != (in_new or in_old) or hdr_old != in_old:
                    return OracleFailure(
                        "header_bit_mismatch",
                        step_id,
                        event,
                        f"Header bit bijection violated on {key}: "
                        f"hdr_buf={hdr_buf} hdr_old={hdr_old} in_new={in_new} in_old={in_old}",
                    )
                if (in_new or in_old) and not entry.get("cycle_capable", False):
                    return OracleFailure(
                        "header_bit_mismatch",
                        step_id,
                        event,
                        f"Non-cycle-capable node {key} present in witness set W",
                    )

        # 3. RC accounting check (`rc >= 1` and `rc >= deg^-_heap`, exact if `check_strict_rc`).
        uid_to_oid = shadow.user_id_map() if self.use_user_ids else None

        def resolve_oid(raw_oid: int) -> Optional[int]:
            if uid_to_oid is not None:
                return uid_to_oid.get(raw_oid)
            return raw_oid

        for key, entry in live_map.items():
            rc = int(entry.get("rc", 0))
            if rc < 1:
                return OracleFailure(
                    "rc_mismatch",
                    step_id,
                    event,
                    f"Live node {key} has invalid rc={rc} < 1",
                )
            hdeg = heap_indeg[key]
            if rc < hdeg:
                return OracleFailure(
                    "rc_mismatch",
                    step_id,
                    event,
                    f"Node {key} rc={rc} < runtime heap indeg={hdeg}",
                )
            if self.check_strict_rc and entry.get("oid") is not None:
                oid = resolve_oid(int(entry["oid"]))
                if oid is not None and oid in shadow.objs and shadow.objs[oid].alive:
                    exp_rc = shadow.expected_rc(oid)
                    if rc != exp_rc:
                        return OracleFailure(
                            "rc_mismatch",
                            step_id,
                            event,
                            f"Node oid={oid} ({key}) rc={rc} != shadow expected_rc={exp_rc}",
                            {"oid": oid, "runtime_rc": rc, "expected_rc": exp_rc},
                        )

        # 4. Reachability completeness & soundness (`V_runtime` vs `Reachable(G, R)`).
        reach_nodes = (
            shadow.reachable_user_node_ids() if self.use_user_ids else shadow.reachable_node_ids()
        )
        runtime_node_ids: Optional[Set[int]] = None
        if self.check_reachability:
            runtime_node_ids = bound_node_ids
        elif observed_weak_live_ids is not None:
            runtime_node_ids = set(observed_weak_live_ids)

        if runtime_node_ids is not None:
            missing = sorted(reach_nodes - runtime_node_ids)
            if missing:
                return OracleFailure(
                    "premature_free",
                    step_id,
                    event,
                    f"Reachable Node(s) missing from runtime live set: {missing[:8]}",
                    {"missing": missing},
                )
            if event in ("major_gc_exit", "teardown"):
                leaked = sorted(runtime_node_ids - reach_nodes)
                if leaked:
                    return OracleFailure(
                        "major_leak",
                        step_id,
                        event,
                        f"Unreachable Node(s) leaked after {event}: {leaked[:8]}",
                        {"leaked": leaked},
                    )
        elif event == "teardown" and cyc_nodes:
            return OracleFailure(
                "major_leak",
                step_id,
                event,
                f"{len(cyc_nodes)} raw cycle-capable node(s) leaked after teardown",
                {"leaked_count": len(cyc_nodes)},
            )

        # 5. Weak observer parity (when reported).
        if observed_weak_live_ids is not None:
            for w in shadow.weak_obs:
                tgt_live = shadow.objs[w.target_id].alive
                cmp_id = shadow.user_id_of(w.target_id) if self.use_user_ids else w.target_id
                rt_sees = cmp_id in observed_weak_live_ids
                if tgt_live and cmp_id in reach_nodes and not rt_sees:
                    return OracleFailure(
                        "weak_mismatch",
                        step_id,
                        event,
                        f"Weak observer for reachable target oid={cmp_id} returned expired",
                    )
                if (not tgt_live) and rt_sees:
                    return OracleFailure(
                        "weak_mismatch",
                        step_id,
                        event,
                        f"Weak observer for freed target oid={cmp_id} still reports alive",
                    )
                if event in ("major_gc_exit", "teardown") and (rt_sees != (cmp_id in reach_nodes)):
                    return OracleFailure(
                        "weak_mismatch",
                        step_id,
                        event,
                        f"Post-{event} weak observer mismatch for oid={cmp_id}: "
                        f"runtime={rt_sees} expected={cmp_id in reach_nodes}",
                    )

        # 6. Bound strong-edge multiset equality.
        if self.check_bound_edges and bound_node_ids:
            shadow_edges = shadow.bound_node_strong_edges()
            for raw_oid, key in oid_to_key.items():
                oid = resolve_oid(raw_oid)
                if oid is None or oid not in shadow_edges:
                    continue
                rt_ctr: Counter[int] = Counter()
                for dst in adj.get(key, ()):
                    dst_entry = live_map.get(dst)
                    if dst_entry is None:
                        continue
                    if dst_entry.get("oid") is not None:
                        d_oid = resolve_oid(int(dst_entry["oid"]))
                        if d_oid is not None and d_oid in shadow_edges:
                            rt_ctr[d_oid] += 1
                    elif int(dst_entry.get("tag", -1)) == TAG_LIST:
                        # Traverse `Node.kids: list[Node?]` (one-hop container edge in ShadowHeap).
                        for list_dst in adj.get(dst, ()):
                            le = live_map.get(list_dst)
                            if le is not None and le.get("oid") is not None:
                                d_oid = resolve_oid(int(le["oid"]))
                                if d_oid is not None and d_oid in shadow_edges:
                                    rt_ctr[d_oid] += 1
                if rt_ctr != shadow_edges[oid]:
                    return OracleFailure(
                        "edge_mismatch",
                        step_id,
                        event,
                        f"Bound edges mismatch on oid={raw_oid}: runtime={dict(rt_ctr)} "
                        f"shadow={dict(shadow_edges[oid])}",
                    )

        # 7. Base SSCC FVS invariant: G[V_cyc \ W] is a DAG.
        if self.is_sscc and self.check_fvs_dag:
            witness_set = s_new_set | s_old_set
            ok, cycle = is_dag(cyc_nodes, adj, witness_set)
            if not ok:
                return OracleFailure(
                    "fvs_violation",
                    step_id,
                    event,
                    f"G[V_cyc \\ W] contains a directed cycle: {cycle}",
                    {"cycle": cycle, "w_size": len(witness_set), "v_cyc_size": len(cyc_nodes)},
                )

        return None


# ---------------------------------------------------------------------------
# Deterministic Trace Generators (all 10 profiles)
# ---------------------------------------------------------------------------

def generate_trace(
    seed: int,
    *,
    profile: str = "mixed",
    nodes: int = 12,
    ops: int = 60,
) -> Trace:
    if profile not in PROFILES:
        raise ValueError(f"Unknown oracle profile: {profile}")
    if nodes < 4:
        raise ValueError(f"nodes must be >= 4 (got {nodes})")

    rng = random.Random(seed)
    steps: List[TraceOp] = []
    for s in range(nodes):
        steps.append(TraceOp("alloc_slot", {"slot": s}))

    for i in range(ops):
        if profile == "self_loop":
            if i % 2 == 0:
                steps.append(
                    TraceOp(
                        "self_loop",
                        {"slot": rng.randrange(nodes), "keep": rng.random() < 0.5},
                    )
                )
            else:
                steps.append(
                    TraceOp(
                        "store_copy",
                        {
                            "u": rng.randrange(nodes),
                            "v": rng.randrange(nodes),
                            "field": "a" if rng.random() < 0.5 else "b",
                        },
                    )
                )
        elif profile == "multiedge":
            r = rng.randrange(4)
            u = rng.randrange(nodes)
            v = rng.randrange(nodes)
            if r == 0:
                steps.append(TraceOp("store_copy", {"u": u, "v": v, "field": "a"}))
                steps.append(TraceOp("store_copy", {"u": u, "v": v, "field": "b"}))
            elif r == 1:
                steps.append(TraceOp("append_kid", {"u": u, "v": v}))
            elif r == 2:
                steps.append(TraceOp("clear_kid", {"u": u, "idx": rng.randrange(4)}))
            else:
                steps.append(TraceOp("clear_edge", {"u": u, "field": "a" if rng.random() < 0.5 else "b"}))
        elif profile == "multi_cycle_split":
            r = i % 4
            base = rng.randrange(nodes)
            if r == 0:
                steps.append(
                    TraceOp(
                        "build_4node_asym",
                        {"slot_a": base},
                    )
                )
                steps.append(TraceOp("gc_collect", {"kind": "major"}))
                # Sever D -> A.
                steps.append(TraceOp("clear_edge", {"u": (base + 3) % nodes, "field": "b"}))
                steps.append(TraceOp("gc_collect", {"kind": "major"}))
            elif r == 1:
                sa = base
                sb = (base + 1) % nodes
                steps.append(TraceOp("build_2node_selfloop", {"slot_a": sa, "slot_b": sb}))
                steps.append(TraceOp("gc_collect", {"kind": "major"}))
                # Sever B -> A while B -> B persists.
                steps.append(TraceOp("clear_edge", {"u": sb, "field": "a"}))
                steps.append(TraceOp("gc_collect", {"kind": "major"}))
            elif r == 2:
                steps.append(
                    TraceOp(
                        "build_figure8",
                        {"slot_l": base, "slot_r": (base + 1) % nodes, "root_right": (i % 8 == 2)},
                    )
                )
                steps.append(TraceOp("gc_collect", {"kind": "major"}))
                steps.append(
                    TraceOp(
                        "sever_figure8",
                        {"slot_l": base, "slot_r": (base + 1) % nodes, "drop_left_first": (i % 8 == 2)},
                    )
                )
            else:
                steps.append(TraceOp("gc_collect", {"kind": "major"}))
        elif profile == "weak_upgrade":
            r = rng.randrange(5)
            u = rng.randrange(nodes)
            v = rng.randrange(nodes)
            if r == 0:
                steps.append(TraceOp("set_weak", {"u": u, "v": v}))
            elif r == 1:
                steps.append(TraceOp("store_copy", {"u": u, "v": v, "field": "a"}))
            elif r == 2:
                steps.append(TraceOp("drop_root", {"slot": u}))
            elif r == 3:
                steps.append(
                    TraceOp(
                        "weak_upgrade",
                        {"obs_idx": rng.randrange(max(1, nodes * 2)), "slot": u, "keep": rng.random() < 0.6},
                    )
                )
            else:
                steps.append(TraceOp("alloc_slot", {"slot": u}))
        elif profile == "borrowed_cross_fn":
            if i % 2 == 0:
                steps.append(
                    TraceOp(
                        "borrowed_rc1",
                        {
                            "slot": rng.randrange(nodes),
                            "keep": rng.random() < 0.5,
                            "self_alias": (i % 4 == 0),
                        },
                    )
                )
            else:
                steps.append(
                    TraceOp(
                        "store_copy",
                        {"u": rng.randrange(nodes), "v": rng.randrange(nodes), "field": "a"},
                    )
                )
        elif profile == "ownership_move":
            r = rng.randrange(4)
            u = rng.randrange(nodes)
            v = rng.randrange(nodes)
            f = "a" if rng.random() < 0.5 else "b"
            if r == 0:
                steps.append(TraceOp("store_move", {"dst": u, "src": v, "field": f}))
            elif r == 1:
                steps.append(TraceOp("alloc_slot", {"slot": v}))
            elif r == 2:
                steps.append(TraceOp("clear_edge", {"u": u, "field": f}))
            else:
                steps.append(TraceOp("store_copy", {"u": u, "v": v, "field": f}))
        elif profile == "slab_reuse":
            if i % 3 == 0:
                steps.append(
                    TraceOp(
                        "slab_reuse_burst",
                        {"slot": rng.randrange(nodes), "count": rng.randint(4, 12)},
                    )
                )
            elif i % 3 == 1:
                steps.append(
                    TraceOp(
                        "self_loop",
                        {"slot": rng.randrange(nodes), "keep": False},
                    )
                )
            else:
                steps.append(TraceOp("gc_collect", {"kind": "major"}))
        elif profile == "deep_chain":
            if i == 0:
                steps.append(
                    TraceOp(
                        "deep_chain",
                        {"slot": 0, "length": max(64, ops * 4), "drop_immediately": False},
                    )
                )
            elif i == ops // 2:
                steps.append(TraceOp("drop_root", {"slot": 0}))
            elif i == ops - 1:
                steps.append(
                    TraceOp(
                        "deep_chain",
                        {"slot": 1, "length": max(64, ops * 2), "drop_immediately": True},
                    )
                )
            else:
                steps.append(TraceOp("gc_collect", {"kind": "minor" if i % 2 == 0 else "major"}))
        elif profile == "arbitrary_gc":
            r = rng.randrange(6)
            u = rng.randrange(nodes)
            v = rng.randrange(nodes)
            if r < 2:
                steps.append(TraceOp("store_copy", {"u": u, "v": v, "field": "a" if r == 0 else "b"}))
            elif r == 2:
                steps.append(TraceOp("clear_edge", {"u": u, "field": "a" if rng.random() < 0.5 else "b"}))
            elif r == 3:
                steps.append(TraceOp("drop_root", {"slot": u}))
            elif r == 4:
                steps.append(TraceOp("alloc_slot", {"slot": u}))
            else:
                steps.append(TraceOp("gc_collect", {"kind": "minor" if rng.random() < 0.4 else "major"}))
        else:  # mixed
            roll = rng.randrange(12)
            u = rng.randrange(nodes)
            v = rng.randrange(nodes)
            f = "a" if rng.random() < 0.5 else "b"
            if roll == 0:
                steps.append(TraceOp("self_loop", {"slot": u, "keep": rng.random() < 0.5}))
            elif roll == 1:
                steps.append(
                    TraceOp("borrowed_rc1", {"slot": u, "keep": rng.random() < 0.5, "self_alias": rng.random() < 0.5})
                )
            elif roll == 2:
                steps.append(TraceOp("build_figure8", {"slot_l": u, "slot_r": v, "root_right": rng.random() < 0.5}))
            elif roll == 3:
                steps.append(TraceOp("sever_figure8", {"slot_l": u, "slot_r": v, "drop_left_first": rng.random() < 0.5}))
            elif roll == 4:
                steps.append(TraceOp("container_cycle", {"u": u, "v": v}))
            elif roll == 5:
                steps.append(TraceOp("store_move", {"dst": u, "src": v, "field": f}))
            elif roll == 6:
                steps.append(TraceOp("append_kid", {"u": u, "v": v}))
            elif roll == 7:
                steps.append(TraceOp("weak_upgrade", {"obs_idx": rng.randrange(max(1, nodes * 2)), "slot": u, "keep": True}))
            elif roll == 8:
                steps.append(TraceOp("clear_edge", {"u": u, "field": f}))
            elif roll == 9:
                steps.append(TraceOp("drop_root", {"slot": u}))
            elif roll == 10:
                steps.append(TraceOp("alloc_slot", {"slot": u}))
            else:
                steps.append(TraceOp("store_copy", {"u": u, "v": v, "field": f}))

        if profile not in ("multi_cycle_split", "deep_chain") and (i + 1) % 12 == 0:
            steps.append(TraceOp("gc_collect", {"kind": "major"}))

    return Trace(seed=seed, profile=profile, nodes=nodes, ops=steps)


# ---------------------------------------------------------------------------
# Pure-Python Simulated Collector (for --self-test & exhaustive rep checking)
# ---------------------------------------------------------------------------

def _simulated_sscc_collect_snapshots(
    trace: Trace,
    *,
    mode: str = "base_sscc",  # "base_sscc" | "compress_buggy" | "compress_fallback"
    forced_rep_order: Optional[Sequence[int]] = None,
    inject_fault: Optional[str] = None,
) -> Optional[OracleFailure]:
    """Execute `trace` against ShadowHeap + a pluggable abstract collector model."""
    shadow = ShadowHeap(trace.nodes)
    verifier = SnapshotVerifier(
        is_sscc=True,
        check_fvs_dag=(mode == "base_sscc"),
        check_bound_edges=True,
        check_strict_rc=True,
    )
    witness_new: Set[int] = set()
    witness_old: Set[int] = set()
    compressed: Set[int] = set()
    leaked_pool: Set[int] = set()  # tracks nodes leaked by simulated buggy compress_scc
    # Map live oid -> ptr stand-in (for epoch reuse testing)
    oid_to_ptr: Dict[int, int] = {}
    ptr_reuse_pool: Dict[str, int] = {}
    ptr_epoch_map: Dict[int, int] = {}
    next_ptr = 0x10000
    seq = 0

    def ensure_ptrs() -> None:
        nonlocal next_ptr
        for oid, obj in shadow.objs.items():
            if obj.alive and oid not in oid_to_ptr:
                ptr = ptr_reuse_pool.pop(obj.kind, None)
                if ptr is None:
                    ptr = next_ptr
                    next_ptr += 0x40
                oid_to_ptr[oid] = ptr
                ptr_epoch_map[ptr] = obj.alloc_epoch
        for oid in list(oid_to_ptr.keys()):
            obj = shadow.objs.get(oid)
            if obj is None or not obj.alive:
                ptr = oid_to_ptr.pop(oid)
                ptr_reuse_pool[shadow.objs[oid].kind] = ptr
                witness_new.discard(oid)
                witness_old.discard(oid)
                compressed.discard(oid)

    def rep_sort_key(oid: int) -> Tuple[int, int]:
        if forced_rep_order is not None and oid in forced_rep_order:
            return (0, list(forced_rep_order).index(oid))
        return (1, oid)

    def insert_new(oid: int) -> None:
        if shadow.objs[oid].alive and shadow.objs[oid].cycle_capable and oid not in witness_old:
            witness_new.add(oid)

    def record_edge_witness(u: int, v: Optional[int], old_v: Optional[int]) -> None:
        if v is not None:
            insert_new(v)
        # Compressed overwrite guard (mirrors `talqor_sscc_release_and_guard_compressed`).
        if mode != "base_sscc" and u in compressed and old_v is not None and shadow.objs.get(old_v) is not None:
            insert_new(old_v)

    def build_snapshot(event: str, step_id: int) -> Dict[str, Any]:
        nonlocal seq
        seq += 1
        ensure_ptrs()
        deg = shadow.heap_indegrees()
        nodes_payload: List[Dict[str, Any]] = []
        s_new_pairs: List[List[int]] = []
        s_old_pairs: List[List[int]] = []

        for oid, obj in shadow.objs.items():
            if not obj.alive:
                continue
            # Fault injection: hide a live reachable node.
            if inject_fault == "premature_free" and oid in shadow.reachable_node_ids() and step_id >= 1:
                continue
            ptr = oid_to_ptr[oid]
            ep = ptr_epoch_map[ptr]
            if inject_fault == "epoch_reuse" and step_id >= 2:
                ep = 1  # non-monotonic stale epoch
            in_new = oid in witness_new
            in_old = oid in witness_old
            hdr_buf = in_new or in_old
            hdr_old = in_old
            if inject_fault == "header_bit_mismatch":
                hdr_buf = not hdr_buf
            rc = deg[oid] + shadow.roots[oid]
            if inject_fault == "rc_mismatch" and obj.kind == "Node":
                rc = max(0, rc - 1)
            edges: List[List[int]] = []
            for tgt in obj.iter_strong_targets():
                if tgt in oid_to_ptr:
                    ttag = TAG_LIST if shadow.objs[tgt].kind == "List" else TAG_OBJECT
                    edges.append([ttag, oid_to_ptr[tgt]])
            tag = TAG_LIST if obj.kind == "List" else TAG_OBJECT
            if in_new:
                s_new_pairs.append([tag, ptr])
            if in_old:
                s_old_pairs.append([tag, ptr])
            nodes_payload.append(
                {
                    "tag": tag,
                    "ptr": ptr,
                    "epoch": ep,
                    "oid": oid if obj.kind in ("Node", "DynBagNode", "Holder") else None,
                    "type_id": 1 if obj.kind == "Node" else 2,
                    "cycle_capable": obj.cycle_capable,
                    "rc": rc,
                    "in_new": in_new,
                    "in_old": in_old,
                    "in_comp": oid in compressed,
                    "hdr_buf": hdr_buf,
                    "hdr_old": hdr_old,
                    "hdr_comp": oid in compressed,
                    "edges": edges,
                }
            )

        if inject_fault == "fvs_violation":
            s_new_pairs.clear()
            s_old_pairs.clear()
            for n in nodes_payload:
                n["in_new"] = False
                n["in_old"] = False
                n["hdr_buf"] = False
                n["hdr_old"] = False

        # Also include simulated leaked unreachable nodes.
        for oid in sorted(leaked_pool):
            if oid in shadow.objs and shadow.objs[oid].alive:
                continue
            if oid in shadow.objs:
                ptr = oid_to_ptr.get(oid, next_ptr + oid * 0x40)
                nodes_payload.append(
                    {
                        "tag": TAG_OBJECT,
                        "ptr": ptr,
                        "epoch": shadow.objs[oid].alloc_epoch,
                        "oid": oid,
                        "type_id": 1,
                        "cycle_capable": True,
                        "rc": 1,
                        "in_new": False,
                        "in_old": False,
                        "in_comp": True,
                        "hdr_buf": False,
                        "hdr_old": False,
                        "hdr_comp": True,
                        "edges": [],
                    }
                )

        if inject_fault == "major_leak" and event in ("major_gc_exit", "teardown"):
            nodes_payload.append(
                {
                    "tag": TAG_OBJECT,
                    "ptr": next_ptr + 0xF00000,
                    "epoch": 1,
                    "oid": 999999,
                    "type_id": 1,
                    "cycle_capable": True,
                    "rc": 1,
                    "in_new": False,
                    "in_old": False,
                    "in_comp": False,
                    "hdr_buf": False,
                    "hdr_old": False,
                    "hdr_comp": False,
                    "edges": [],
                }
            )

        return {
            "seq": seq,
            "event": event,
            "step_id": step_id,
            "nodes": nodes_payload,
            "s_new": s_new_pairs,
            "s_old": s_old_pairs,
        }

    def run_simulated_major_gc() -> None:
        nonlocal leaked_pool
        # 1. Drain W = S_new U S_old.
        drained = set(witness_new) | set(witness_old)
        witness_new.clear()
        witness_old.clear()
        # 2. Reachable from drained (simulated BFS).
        adj = shadow.strong_adj()
        visited = reachable_iterative(drained, adj)
        reach = shadow.reachable_from_roots()
        live_set = {x for x in visited if x in reach}
        # Reclaim only white nodes found by BFS from drained witnesses.
        white = visited - live_set
        # Classify surviving live_set SCCs.
        if live_set:
            sccs = compute_sccs_iterative(live_set, adj)
            for members, is_cyclic in sccs:
                if not is_cyclic:
                    if mode != "base_sscc":
                        for m in members:
                            compressed.discard(m)
                elif mode == "base_sscc":
                    for m in members:
                        if m in drained:
                            witness_old.add(m)
                else:
                    drained_in = sorted([m for m in members if m in drained], key=rep_sort_key)
                    if drained_in:
                        witness_old.add(drained_in[0])
                        compressed.update(members)
                    elif mode == "compress_fallback":
                        # 4-line fallback: re-elect a representative on split witnessless SCC.
                        rep = sorted(members, key=rep_sort_key)[0]
                        witness_old.add(rep)
                        compressed.update(members)
                    # else compress_buggy: drops witness silently!

        # Free white nodes via ShadowHeap-compatible immediate mark dead.
        for w in white:
            obj = shadow.objs.get(w)
            if obj is not None and obj.alive:
                obj.alive = False
                obj.strong_fields.clear()
                obj.kids.clear()
                shadow._expire_weak_to(w)
        # Note: unreachable nodes NOT reachable from `drained` stay alive (true leak!)
        # Track them in shadow AND leak pool check via runtime_node_ids!
        for oid, obj in shadow.objs.items():
            if obj.alive and oid not in reach and obj.kind == "Node":
                leaked_pool.add(oid)
        # Actually remove leaked nodes from shadow's true reachable check only?
        # No: `ShadowHeap` keeps them dead after `collect_garbage_major()`, so we
        # sync `shadow` only for nodes actually freed and leave leaked nodes visible
        # in the snapshot payload.
        shadow.collect_garbage_major()

    for idx, step in enumerate(trace.ops, start=1):
        # Track edge changes to update simulated witnesses accurately.
        prev_edges: Dict[Tuple[int, str], Optional[int]] = {}
        sever_old_edges: List[Tuple[int, Optional[int]]] = []
        if step.op in ("store_copy", "clear_edge"):
            u = shadow.root_slots[int(step.args["u"]) % shadow.num_slots]
            if u is not None:
                f = str(step.args["field"])
                prev_edges[(u, f)] = shadow.objs[u].strong_fields.get(f)
        elif step.op == "store_move":
            u = shadow.root_slots[int(step.args["dst"]) % shadow.num_slots]
            if u is not None:
                f = str(step.args["field"])
                prev_edges[(u, f)] = shadow.objs[u].strong_fields.get(f)
        elif step.op == "sever_figure8":
            sl = int(step.args["slot_l"]) % shadow.num_slots
            sr = int(step.args["slot_r"]) % shadow.num_slots
            if sl == sr:
                sr = (sl + 1) % shadow.num_slots
            lr = shadow.root_slots[sl]
            if lr is not None:
                fb = shadow.objs[lr].strong_fields.get("a")
                if fb is not None:
                    fd = shadow.objs[fb].strong_fields.get("b")
                    if fd is not None:
                        sever_old_edges.append((fd, shadow.objs[fd].strong_fields.get("b")))
                    sever_old_edges.append((fb, shadow.objs[fb].strong_fields.get("b")))

        prev_alive = shadow.alive_ids()
        ev = shadow.apply_op(step)
        shadow.check_accounting_invariant()

        if step.op == "gc_collect":
            run_simulated_major_gc()
        else:
            # Witness newly added strong edges and newly built cycles (simulated store barrier).
            for (u, f), old_v in prev_edges.items():
                if shadow.objs[u].alive:
                    new_v = shadow.objs[u].strong_fields.get(f)
                    record_edge_witness(u, new_v, old_v)
            if step.op in ("self_loop", "borrowed_rc1", "build_2node_selfloop", "build_4node_asym", "build_figure8", "container_cycle"):
                for oid in shadow.alive_ids() - prev_alive:
                    insert_new(oid)
                if step.op == "container_cycle":
                    v = shadow.root_slots[int(step.args["v"]) % shadow.num_slots]
                    if v is not None:
                        insert_new(v)
            elif step.op == "sever_figure8":
                if mode == "base_sscc":
                    for oid in shadow.alive_ids(cycle_capable_only=True):
                        insert_new(oid)
                else:
                    # Mirror `talqor_sscc_release_and_guard_compressed` on severed bridge edges.
                    for u_sev, old_v_sev in sever_old_edges:
                        if u_sev in compressed and old_v_sev is not None:
                            obj_old = shadow.objs.get(old_v_sev)
                            if obj_old is not None and obj_old.alive:
                                insert_new(old_v_sev)
            elif step.op in ("append_kid",):
                v = shadow.root_slots[int(step.args["v"]) % shadow.num_slots]
                if v is not None:
                    insert_new(v)

        snap = build_snapshot(ev, idx)
        obs_live: Optional[Set[int]] = None
        if inject_fault == "weak_mismatch" and shadow.weak_obs:
            # Falsely claim the first expired (or reachable) weak target flipped.
            obs_live = set(shadow.reachable_node_ids())
            w0 = shadow.weak_obs[0].target_id
            if w0 in obs_live:
                obs_live.remove(w0)
            else:
                obs_live.add(w0)

        fail = verifier.verify_snapshot(shadow, snap, observed_weak_live_ids=obs_live)
        if fail is not None:
            return fail

    # Teardown check.
    for s in range(shadow.num_slots):
        shadow.set_root_slot(s, None, move=True)
    run_simulated_major_gc()
    snap = build_snapshot("teardown", len(trace.ops) + 1)
    return verifier.verify_snapshot(shadow, snap)


# ---------------------------------------------------------------------------
# Zeller-Hildebrandt `ddmin` Delta-Shrinking Reducer
# ---------------------------------------------------------------------------

def shrink_trace(
    trace: Trace,
    runner: Callable[[Trace], Optional[OracleFailure]],
    *,
    target_kind: str,
    max_evals: int = 400,
) -> Tuple[Trace, Optional[OracleFailure], int]:
    """Shrink `trace.ops` via `ddmin` + 1-minimal pass preserving `target_kind`.

    Because every `TraceOp` indexes slots modulo `trace.nodes` and no-ops on
    empty slots, every subsequence of `ops` is guaranteed valid.
    """
    cache: Dict[str, Optional[OracleFailure]] = {}
    evals = 0

    def test_ops(ops: List[TraceOp]) -> Optional[OracleFailure]:
        nonlocal evals
        cand = Trace(seed=trace.seed, profile=trace.profile, nodes=trace.nodes, ops=ops, meta=trace.meta)
        h = cand.canonical_hash()
        if h in cache:
            return cache[h]
        if evals >= max_evals:
            return None
        evals += 1
        res = runner(cand)
        cache[h] = res
        return res

    best_ops = list(trace.ops)
    best_fail = test_ops(best_ops)
    if best_fail is None or best_fail.kind != target_kind:
        return trace, best_fail, evals

    # Phase 1: Chunk-halving ddmin on complements.
    n = 2
    while len(best_ops) >= 2 and evals < max_evals:
        chunk_size = max(1, (len(best_ops) + n - 1) // n)
        reduced = False
        start = 0
        while start < len(best_ops) and evals < max_evals:
            end = min(len(best_ops), start + chunk_size)
            comp = best_ops[:start] + best_ops[end:]
            res = test_ops(comp)
            if res is not None and res.kind == target_kind:
                best_ops = comp
                best_fail = res
                n = max(n - 1, 2)
                reduced = True
                break
            start += chunk_size
        if not reduced:
            if n >= len(best_ops):
                break
            n = min(len(best_ops), n * 2)

    # Phase 2: 1-minimal fixed-point cleanup.
    changed = True
    while changed and len(best_ops) >= 1 and evals < max_evals:
        changed = False
        for i in range(len(best_ops)):
            if evals >= max_evals:
                break
            comp = best_ops[:i] + best_ops[i + 1 :]
            res = test_ops(comp)
            if res is not None and res.kind == target_kind:
                best_ops = comp
                best_fail = res
                changed = True
                break

    shrunk = Trace(
        seed=trace.seed,
        profile=trace.profile,
        nodes=trace.nodes,
        ops=best_ops,
        meta={**trace.meta, "shrunk_from_ops": len(trace.ops), "shrink_evals": evals},
    )
    return shrunk, best_fail, evals


# ---------------------------------------------------------------------------
# Standalone Talqor `.tq` Code Emitter (LF, UTF-8, function-scoped ARC drops)
# ---------------------------------------------------------------------------

def emit_talqor_program(trace: Trace, *, emit_oracle_hooks: bool = False) -> str:
    """Emit a deterministic, self-contained Talqor `.tq` program for `trace`."""
    lines: List[str] = [
        "// Auto-generated by bench/scale/shadow_oracle.py (Milestone 4.0c).",
        f"// seed={trace.seed} profile={trace.profile} nodes={trace.nodes} ops={len(trace.ops)}",
        "class Leaf {",
        "    tag: int",
        "    fn _init(tag: int) { self.tag = tag }",
        "}",
        "",
        "class Node {",
        "    id: int",
        "    leaf: Leaf? = none",
        "    a: Node? = none",
        "    b: Node? = none",
        "    weak w: Node? = none",
        "    kids: list[Node?] = []",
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
        "class DynBagNode {",
        "    id: int",
        "    bag: list = []",
        "    link: Node? = none",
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
        "    fn _init(n: Node) {",
        "        self.expected_id = n.id",
        "        self.target = n",
        "    }",
        "}",
        "",
        "class Holder {",
        "    slot: Node? = none",
        "    fn _init(n: Node?) { self.slot = n }",
        "}",
        "",
        "fn wire_borrowed(dst: Node, src: Node) { dst.a = src }",
        "",
        "fn make_node(id: int, obs: list[WeakObs?]) -> Node {",
        "    let n = Node(id)",
    ]
    if emit_oracle_hooks:
        lines.append("    oracle_bind(n, id)")
    lines.extend(
        [
            "    append(obs, WeakObs(n))",
            "    return n",
            "}",
            "",
            "fn step_alloc_slot(roots: list[Node?], obs: list[WeakObs?], slot: int, id: int) {",
            "    roots[slot] = make_node(id, obs)",
            "}",
            "",
            "fn step_store_copy(roots: list[Node?], u: int, v: int, use_b: bool) {",
            "    let eu = roots[u]",
            "    let ev = roots[v]",
            "    if eu != none {",
            "        if use_b { eu.b = ev } else { eu.a = ev }",
            "    }",
            "}",
            "",
            "fn step_store_move(roots: list[Node?], dst: int, src: int, use_b: bool) {",
            "    let eu = roots[dst]",
            "    let moved = roots[src]",
            "    roots[src] = none",
            "    if eu != none {",
            "        if use_b { eu.b = moved } else { eu.a = moved }",
            "    }",
            "}",
            "",
            "fn step_clear_edge(roots: list[Node?], u: int, use_b: bool) {",
            "    let eu = roots[u]",
            "    if eu != none {",
            "        if use_b { eu.b = none } else { eu.a = none }",
            "    }",
            "}",
            "",
            "fn step_set_weak(roots: list[Node?], u: int, v: int) {",
            "    let eu = roots[u]",
            "    let ev = roots[v]",
            "    if eu != none { eu.w = ev }",
            "}",
            "",
            "fn step_append_kid(roots: list[Node?], u: int, v: int) {",
            "    let eu = roots[u]",
            "    let ev = roots[v]",
            "    if eu != none && ev != none {",
            "        append(eu.kids, ev)",
            "        if len(eu.kids) > 4 { eu.kids[0] = none }",
            "    }",
            "}",
            "",
            "fn step_clear_kid(roots: list[Node?], u: int, idx: int) {",
            "    let eu = roots[u]",
            "    if eu != none && len(eu.kids) > 0 {",
            "        let k = idx % len(eu.kids)",
            "        eu.kids[k] = none",
            "    }",
            "}",
            "",
            "fn step_self_loop(roots: list[Node?], obs: list[WeakObs?], slot: int, id: int, keep: bool) {",
            "    let x = make_node(id, obs)",
            "    x.a = x",
            "    x.w = x",
            "    if keep { roots[slot] = x }",
            "}",
            "",
            "fn step_borrowed_rc1(roots: list[Node?], obs: list[WeakObs?], slot: int, id1: int, id2: int, keep: bool, self_alias: bool) {",
            "    if self_alias {",
            "        let h = Holder(make_node(id1, obs))",
            "        let p = h.slot",
            "        if p != none {",
            "            wire_borrowed(p, p)",
            "            if keep { roots[slot] = p }",
            "        }",
            "        h.slot = none",
            "    } else {",
            "        let ha = Holder(make_node(id1, obs))",
            "        let hb = Holder(make_node(id2, obs))",
            "        let pa = ha.slot",
            "        let pb = hb.slot",
            "        if pa != none && pb != none {",
            "            wire_borrowed(pa, pb)",
            "            wire_borrowed(pb, pa)",
            "            if keep { roots[slot] = pa }",
            "        }",
            "        ha.slot = none",
            "        hb.slot = none",
            "    }",
            "}",
            "",
            "fn step_weak_upgrade(obs: list[WeakObs?], roots: list[Node?], obs_idx: int, slot: int, keep: bool) {",
            "    if len(obs) == 0 { return }",
            "    let entry = obs[obs_idx % len(obs)]",
            "    if entry != none {",
            "        let strong = entry.target",
            "        if strong != none {",
            "            if strong.id != entry.expected_id { giveup \"weak target id corrupted\" }",
            "            if keep { roots[slot] = strong }",
            "        }",
            "    }",
            "}",
            "",
            "fn step_2node_selfloop(roots: list[Node?], obs: list[WeakObs?], sa: int, sb: int, base_id: int) {",
            "    let a = make_node(base_id, obs)",
            "    let b = make_node(base_id + 1, obs)",
            "    a.a = b",
            "    b.a = a",
            "    b.b = b",
            "    roots[sa] = a",
            "    roots[sb] = b",
            "}",
            "",
            "fn step_4node_asym(roots: list[Node?], obs: list[WeakObs?], s0: int, s1: int, s2: int, s3: int, base_id: int) {",
            "    let a = make_node(base_id, obs)",
            "    let b = make_node(base_id + 1, obs)",
            "    let c = make_node(base_id + 2, obs)",
            "    let d = make_node(base_id + 3, obs)",
            "    a.a = b",
            "    b.a = c",
            "    c.a = d",
            "    d.a = c",
            "    d.b = a",
            "    roots[s0] = a",
            "    roots[s1] = b",
            "    roots[s2] = c",
            "    roots[s3] = d",
            "}",
            "",
            "fn step_figure8_build(roots: list[Node?], obs: list[WeakObs?], sl: int, sr: int, base_id: int, root_right: bool) {",
            "    let a = make_node(base_id, obs)",
            "    let b = make_node(base_id + 1, obs)",
            "    let c = make_node(base_id + 2, obs)",
            "    let d = make_node(base_id + 3, obs)",
            "    let e = make_node(base_id + 4, obs)",
            "    a.a = b",
            "    b.a = c",
            "    c.a = a",
            "    d.a = e",
            "    e.a = d",
            "    b.b = d",
            "    d.b = b",
            "    roots[sl] = a",
            "    if root_right { roots[sr] = d }",
            "}",
            "",
            "fn step_figure8_sever(roots: list[Node?], sl: int, sr: int, drop_left_first: bool) {",
            "    let lr = roots[sl]",
            "    if lr != none {",
            "        let fb = lr.a",
            "        if fb != none {",
            "            let fd = fb.b",
            "            if fd != none { fd.b = none }",
            "            fb.b = none",
            "        }",
            "    }",
            "    if drop_left_first { roots[sl] = none } else { roots[sr] = none }",
            "}",
            "",
            "fn step_container_cycle(roots: list[Node?], obs: list[WeakObs?], u: int, v: int, base_id: int) {",
            "    let dl: list = [none; 2]",
            "    let tracked = make_node(base_id, obs)",
            "    dl[0] = dl",
            "    dl[1] = tracked",
            "    let cyc_n = make_node(base_id + 1, obs)",
            "    let db = DynBagNode(base_id + 2)",
            "    let dyn_l: list = [none; 2]",
            "    dyn_l[0] = db",
            "    dyn_l[1] = cyc_n",
            "    db.bag = dyn_l",
            "    db.link = cyc_n",
            "    let nu = roots[u]",
            "    let nv = roots[v]",
            "    if nu != none && nv != none {",
            "        append(nu.kids, nv)",
            "        if len(nu.kids) > 3 { nu.kids[0] = none }",
            "    }",
            "}",
            "",
            "fn step_slab_reuse(roots: list[Node?], obs: list[WeakObs?], slot: int, base_id: int, count: int) {",
            "    for k in 0..count {",
            "        roots[slot] = make_node(base_id + k, obs)",
            "        roots[slot] = none",
            "    }",
            "}",
            "",
            "fn step_deep_chain(roots: list[Node?], obs: list[WeakObs?], slot: int, base_id: int, length: int, drop_now: bool) {",
            "    let head = make_node(base_id, obs)",
            "    let tail = head",
            "    for k in 1..length {",
            "        let nxt = Node(base_id + k)",
        ]
    )
    if emit_oracle_hooks:
        lines.append("        oracle_bind(nxt, base_id + k)")
    lines.extend(
        [
            "        tail.a = nxt",
            "        tail = nxt",
            "    }",
            "    if !drop_now { roots[slot] = head }",
            "}",
            "",
            "fn observe_all(obs: list[WeakObs?], stats: list[int]) {",
            "    let alive = 0",
            "    let dead = 0",
            "    let h = stats[0]",
            "    for i in 0..len(obs) {",
            "        let entry = obs[i]",
            "        if entry != none {",
            "            let strong = entry.target",
            "            if strong != none {",
            "                if strong.id != entry.expected_id { giveup \"corrupted node id\" }",
            "                let lf = strong.leaf",
            "                if lf == none || lf.tag != strong.id * 3 + 1 { giveup \"corrupted leaf tag\" }",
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
            "    let leaked = 0",
            "    for i in 0..len(obs) {",
            "        let entry = obs[i]",
            "        if entry != none {",
            "            let strong = entry.target",
            "            if strong != none { leaked += 1 }",
            "        }",
            "    }",
            "    if leaked != 0 { giveup \"unreclaimed live node after teardown\" }",
            "}",
            "",
            "fn run_oracle() {",
            f"    let roots: list[Node?] = [none; {trace.nodes}]",
            "    let obs: list[WeakObs?] = []",
            "    let stats: list[int] = [17, 0, 0]",
            "    let next_id = 1",
            "",
        ]
    )

    n = trace.nodes
    for idx, step in enumerate(trace.ops, start=1):
        op = step.op
        a = step.args
        if op == "alloc_slot":
            lines.append(f"    step_alloc_slot(roots, obs, {int(a['slot']) % n}, next_id)")
            lines.append("    next_id += 1")
        elif op == "store_copy":
            use_b = "true" if a["field"] == "b" else "false"
            lines.append(f"    step_store_copy(roots, {int(a['u']) % n}, {int(a['v']) % n}, {use_b})")
        elif op == "store_move":
            use_b = "true" if a["field"] == "b" else "false"
            lines.append(f"    step_store_move(roots, {int(a['dst']) % n}, {int(a['src']) % n}, {use_b})")
        elif op == "clear_edge":
            use_b = "true" if a["field"] == "b" else "false"
            lines.append(f"    step_clear_edge(roots, {int(a['u']) % n}, {use_b})")
        elif op == "set_weak":
            lines.append(f"    step_set_weak(roots, {int(a['u']) % n}, {int(a['v']) % n})")
        elif op == "drop_root":
            lines.append(f"    roots[{int(a['slot']) % n}] = none")
        elif op == "append_kid":
            lines.append(f"    step_append_kid(roots, {int(a['u']) % n}, {int(a['v']) % n})")
        elif op == "clear_kid":
            lines.append(f"    step_clear_kid(roots, {int(a['u']) % n}, {int(a['idx'])})")
        elif op == "self_loop":
            keep = "true" if a.get("keep", False) else "false"
            lines.append(f"    step_self_loop(roots, obs, {int(a['slot']) % n}, next_id, {keep})")
            lines.append("    next_id += 1")
        elif op == "borrowed_rc1":
            keep = "true" if a.get("keep", False) else "false"
            sa = "true" if a.get("self_alias", False) else "false"
            lines.append(f"    step_borrowed_rc1(roots, obs, {int(a['slot']) % n}, next_id, next_id + 1, {keep}, {sa})")
            lines.append("    next_id += 2")
        elif op == "weak_upgrade":
            keep = "true" if a.get("keep", False) else "false"
            lines.append(f"    step_weak_upgrade(obs, roots, {int(a['obs_idx'])}, {int(a['slot']) % n}, {keep})")
        elif op == "build_2node_selfloop":
            sa = int(a["slot_a"]) % n
            sb = int(a["slot_b"]) % n
            if sa == sb:
                sb = (sa + 1) % n
            lines.append(f"    step_2node_selfloop(roots, obs, {sa}, {sb}, next_id)")
            lines.append("    next_id += 2")
        elif op == "build_4node_asym":
            base = int(a["slot_a"]) % n
            slots = [(base + k) % n for k in range(4)]
            if len(set(slots)) < 4:
                slots = [k % n for k in range(4)]
            lines.append(f"    step_4node_asym(roots, obs, {slots[0]}, {slots[1]}, {slots[2]}, {slots[3]}, next_id)")
            lines.append("    next_id += 4")
        elif op == "build_figure8":
            sl = int(a["slot_l"]) % n
            sr = int(a["slot_r"]) % n
            if sl == sr:
                sr = (sl + 1) % n
            rr = "true" if a.get("root_right", False) else "false"
            lines.append(f"    step_figure8_build(roots, obs, {sl}, {sr}, next_id, {rr})")
            lines.append("    next_id += 5")
        elif op == "sever_figure8":
            sl = int(a["slot_l"]) % n
            sr = int(a["slot_r"]) % n
            if sl == sr:
                sr = (sl + 1) % n
            dl = "true" if a.get("drop_left_first", False) else "false"
            lines.append(f"    step_figure8_sever(roots, {sl}, {sr}, {dl})")
        elif op == "container_cycle":
            lines.append(f"    step_container_cycle(roots, obs, {int(a['u']) % n}, {int(a['v']) % n}, next_id)")
            lines.append("    next_id += 3")
        elif op == "slab_reuse_burst":
            cnt = int(a.get("count", 8))
            lines.append(f"    step_slab_reuse(roots, obs, {int(a['slot']) % n}, next_id, {cnt})")
            lines.append(f"    next_id += {cnt}")
        elif op == "deep_chain":
            ln = max(1, int(a.get("length", 64)))
            dn = "true" if a.get("drop_immediately", False) else "false"
            lines.append(f"    step_deep_chain(roots, obs, {int(a['slot']) % n}, next_id, {ln}, {dn})")
            lines.append(f"    next_id += {ln}")
        elif op == "gc_collect":
            lines.append(f"    let _gc_{idx} = gc_collect()")
            lines.append("    observe_all(obs, stats)")
        else:
            raise ValueError(f"Unsupported op for Talqor emission: {op}")

        if emit_oracle_hooks:
            lines.append(f"    oracle_snapshot({idx})")

    lines.extend(
        [
            "",
            f"    for i in 0..{n} {{ roots[i] = none }}",
            "    let _gc_end = gc_collect()",
            "    verify_zero_live_weak(obs)",
            "    observe_all(obs, stats)",
            "    for i in 0..len(obs) { obs[i] = none }",
            f'    print("ORACLE_CHECK", {trace.seed}, "{trace.profile}", stats[0], stats[1], stats[2], "verified=true")',
            "}",
            "",
            "run_oracle()",
        ]
    )
    if emit_oracle_hooks:
        lines.append(f"oracle_snapshot({len(trace.ops) + 1})")
    lines.append("")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Live Talqor Execution + Snapshot Verification
# ---------------------------------------------------------------------------

def verify_oracle_log(
    trace: Trace,
    log_path: Path,
    *,
    is_sscc: bool,
    check_fvs_dag: bool,
    check_bound_edges: bool = True,
    check_strict_rc: bool = False,
) -> Optional[OracleFailure]:
    """Fail-closed replay and verification of a TALQOR_SSCC_ORACLE_LOG JSONL file."""
    end_step = len(trace.ops) + 1
    if not log_path.exists():
        return OracleFailure(
            "missing_oracle_log",
            0,
            "oracle_log",
            f"TALQOR_SSCC_ORACLE_LOG file was not created: {log_path}",
        )
    raw_lines = [ln for ln in log_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    if not raw_lines:
        return OracleFailure(
            "missing_oracle_log",
            0,
            "oracle_log",
            f"TALQOR_SSCC_ORACLE_LOG file is empty: {log_path}",
        )
    snapshots: List[Dict[str, Any]] = []
    for line_no, ln in enumerate(raw_lines, start=1):
        try:
            snap = json.loads(ln)
        except json.JSONDecodeError as exc:
            return OracleFailure(
                "invalid_oracle_log",
                0,
                "oracle_log",
                f"Malformed JSONL on line {line_no} of {log_path}: {exc}",
            )
        if not isinstance(snap, dict):
            return OracleFailure(
                "invalid_oracle_log",
                0,
                "oracle_log",
                f"Expected JSON object on line {line_no} of {log_path}",
            )
        snapshots.append(snap)

    by_step: Dict[int, List[Dict[str, Any]]] = {}
    for snap in snapshots:
        step_id = int(snap.get("step_id", 0))
        if step_id < 0 or step_id > end_step:
            return OracleFailure(
                "unexpected_step_id",
                step_id,
                str(snap.get("event", "step")),
                f"Snapshot step_id={step_id} outside valid range 0..={end_step}",
            )
        by_step.setdefault(step_id, []).append(snap)

    for req_step in range(1, end_step + 1):
        if not any(str(s.get("event", "step")) == "step" for s in by_step.get(req_step, ())):
            return OracleFailure(
                "missing_oracle_snapshot",
                req_step,
                "oracle_log",
                f"Missing explicit 'step' snapshot for step_id={req_step} (expected 1..={end_step})",
            )

    shadow = ShadowHeap(trace.nodes)
    verifier = SnapshotVerifier(
        is_sscc=is_sscc,
        check_fvs_dag=check_fvs_dag,
        check_bound_edges=check_bound_edges,
        check_strict_rc=check_strict_rc,
        check_reachability=True,
        use_user_ids=True,
    )

    def verify_structural_snapshot(snap: Mapping[str, Any]) -> Optional[OracleFailure]:
        # Automatic/internal GC enter/exit emitted before the enclosing step finishes.
        # Check structural invariants (FVS DAG, header bijection, S_new & S_old disjoint,
        # rc >= deg^-_heap, monotonic alloc_epoch) without assuming step finished.
        struct_v = SnapshotVerifier(
            is_sscc=is_sscc,
            check_fvs_dag=check_fvs_dag,
            check_bound_edges=False,
            check_strict_rc=False,
            check_reachability=False,
            use_user_ids=True,
        )
        struct_v.seen_epochs = verifier.seen_epochs
        raw_check = dict(snap)
        raw_check["nodes"] = [
            {**n, "oid": None} for n in snap.get("nodes", [])
        ]
        raw_check["event"] = "minor_gc_enter"
        return struct_v.verify_snapshot(shadow, raw_check)

    # Verify any automatic GC snapshots logged at step_id == 0 (during op 1).
    for snap in by_step.get(0, ()):
        fail = verify_structural_snapshot(snap)
        if fail is not None:
            return fail

    for idx, step in enumerate(trace.ops, start=1):
        ev = shadow.apply_op(step)
        for snap in by_step.get(idx, ()):
            snap_ev = str(snap.get("event", "step"))
            if snap_ev == "step":
                # Explicit `oracle_snapshot(idx)` right after `step`: promote event for major GC checks.
                checked = dict(snap)
                if ev == "major_gc_exit":
                    checked["event"] = "major_gc_exit"
                elif ev == "minor_gc_exit":
                    checked["event"] = "minor_gc_exit"
                fail = verifier.verify_snapshot(shadow, checked)
                if fail is not None:
                    return fail
            else:
                fail = verify_structural_snapshot(snap)
                if fail is not None:
                    return fail

    shadow.teardown()
    for snap in by_step.get(end_step, ()):
        snap_ev = str(snap.get("event", "step"))
        if snap_ev == "step":
            checked = dict(snap)
            checked["event"] = "teardown"
            fail = verifier.verify_snapshot(shadow, checked)
            if fail is not None:
                return fail
        else:
            fail = verify_structural_snapshot(snap)
            if fail is not None:
                return fail
    return None


def _import_awfy_helpers() -> Tuple[Any, Any]:
    """Import `run_awfy` and `check_counters` without requiring optional `tiktoken`."""
    if "run_awfy" in sys.modules and "check_counters" in sys.modules:
        return sys.modules["run_awfy"], sys.modules["check_counters"]
    import types

    injected_tokens = False
    if "tokens" not in sys.modules:
        try:
            import tiktoken  # noqa: F401
        except ModuleNotFoundError:
            stub = types.ModuleType("tokens")
            stub.compute_token_report = None  # type: ignore[attr-defined]
            stub.geomean = None  # type: ignore[attr-defined]
            stub.render_markdown_table = None  # type: ignore[attr-defined]
            sys.modules["tokens"] = stub
            injected_tokens = True
    try:
        import run_awfy
        import check_counters
    finally:
        if injected_tokens and "tokens" in sys.modules:
            del sys.modules["tokens"]
    return run_awfy, check_counters


def _execute_live_trace(
    trace: Trace,
    *,
    talqor_bin: Path,
    backend: str,
    config_name: str,
    msvc_llvm_env: Mapping[str, str],
    build_dir: Path,
    extra_flags: Sequence[str],
    enable_oracle_hooks: bool,
    max_static_residual: int,
    timeout_sec: float,
    verify_full_rescan: bool = False,
) -> Optional[OracleFailure]:
    run_awfy, check_counters = _import_awfy_helpers()
    parse_counters_output = check_counters.parse_counters_output
    summarize_counters = check_counters.summarize_counters
    run_checked = run_awfy.run_checked

    build_dir.mkdir(parents=True, exist_ok=True)
    stem = build_dir / f"oracle_{trace.seed}_{trace.canonical_hash()}_{backend}_{config_name}"
    src_path = stem.with_suffix(".tq")
    exe_suffix = ".exe" if platform.system() == "Windows" else ""
    exe_path = stem.with_suffix(exe_suffix)
    log_path = stem.with_suffix(".oracle.jsonl")
    if log_path.exists():
        log_path.unlink()

    src_path.write_text(
        emit_talqor_program(trace, emit_oracle_hooks=enable_oracle_hooks),
        encoding="utf-8",
        newline="\n",
    )

    build_cmd = [
        str(talqor_bin),
        "build",
        str(src_path),
        "-O2",
        f"--backend={backend}",
        "--runtime-counters-json",
    ]
    if backend == "llvm":
        build_cmd.append("--llvm-opt=O2")
    build_cmd.extend(COLLECTOR_CONFIGS[config_name])
    build_cmd.extend(extra_flags)
    build_cmd.extend(["-o", str(stem)])

    try:
        run_checked(build_cmd, cwd=build_dir, env=dict(msvc_llvm_env), timeout_sec=180.0, label=f"Build {stem.name}")
    except Exception as exc:
        return OracleFailure("crash", 0, "build", str(exc))

    run_env = dict(msvc_llvm_env)
    if enable_oracle_hooks:
        run_env["TALQOR_SSCC_ORACLE_LOG"] = str(log_path)
    if verify_full_rescan:
        run_env["TALQOR_SSCC_VERIFY_FULL_RESCAN"] = "1"

    try:
        stdout, stderr, _ = run_checked([str(exe_path)], cwd=build_dir, env=run_env, timeout_sec=timeout_sec, label=f"Run {stem.name}")
    except Exception as exc:
        return OracleFailure("crash", 0, "run", str(exc))

    if not any(ORACLE_CHECK_RE.match(ln.strip()) for ln in stdout.splitlines()):
        return OracleFailure("crash", 0, "stdout", f"Missing ORACLE_CHECK line:\n{stdout}")

    try:
        raw_cnt = parse_counters_output("RESULT verified=true\n", stderr, f"Counters {stem.name}")
        cnt_sum = summarize_counters(raw_cnt)
    except Exception as exc:
        return OracleFailure("crash", 0, "counters", str(exc))

    is_sscc = config_name.startswith("sscc")
    if is_sscc and int(cnt_sum["purple_enqueued"]) != 0:
        return OracleFailure(
            "purple_nonzero",
            len(trace.ops) + 1,
            "teardown",
            f"SSCC purple_enqueued={cnt_sum['purple_enqueued']} != 0",
        )
    residual = int(cnt_sum["static_residual"])
    if residual < 0 or residual > max_static_residual:
        return OracleFailure(
            "major_leak",
            len(trace.ops) + 1,
            "teardown",
            f"static_residual={residual} outside [0, {max_static_residual}]",
            {"static_residual": residual},
        )

    if enable_oracle_hooks:
        return verify_oracle_log(
            trace,
            log_path,
            is_sscc=is_sscc,
            check_fvs_dag=(config_name in FVS_DAG_CONFIGS),
            check_bound_edges=True,
            check_strict_rc=False,
        )
    return None


def canonical_effective_collector_flags(
    config_name: str, extra_flags: Sequence[str] = ()
) -> Tuple[Tuple[str, ...], Tuple[str, ...], Optional[str]]:
    """Return `(raw_flags, effective_collector_flags, override_note)`.

    Preserves deterministic flag ordering, deduplicates repeated flags, and
    collapses `--sscc-compress-fvs` when `--sscc-compress-scc` is active
    (matching `crates/talqor/src/runtime_sscc.rs:804`).
    """
    raw_flags: List[str] = list(COLLECTOR_CONFIGS[config_name])
    for fl in extra_flags:
        if fl not in raw_flags:
            raw_flags.append(fl)

    # Canonicalize collector-semantic flags only (order-stable).
    eff: List[str] = list(raw_flags)
    override_note: Optional[str] = None
    if "--sscc-compress-scc" in eff and "--sscc-compress-fvs" in eff:
        eff = [fl for fl in eff if fl != "--sscc-compress-fvs"]
        override_note = COMPRESS_SCC_OVERRIDE_NOTE
    return tuple(raw_flags), tuple(eff), override_note


def build_unique_checks_manifest(
    raw_records: Sequence[Mapping[str, Any]],
) -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
    """Deduplicate raw oracle records by `(kind, case_or_seed_profile, backend, effective_collector_flags)`.

    Returns `(unique_checks_manifest, duplicate_records)`.
    """
    by_key: Dict[Tuple[str, str, str, Tuple[str, ...]], Dict[str, Any]] = {}
    unique_manifest: List[Dict[str, Any]] = []
    duplicates: List[Dict[str, Any]] = []

    for rec in raw_records:
        kind = str(rec["kind"])
        case_key = str(rec["case_or_seed_profile"])
        backend = str(rec["backend"])
        eff_flags = tuple(str(f) for f in rec["effective_collector_flags"])
        dedup_key = (kind, case_key, backend, eff_flags)
        if dedup_key not in by_key:
            entry = {
                "check_id": str(rec["check_id"]),
                "dedup_key": [kind, case_key, backend, list(eff_flags)],
                "kind": kind,
                "case_or_seed_profile": case_key,
                "backend": backend,
                "config_label": str(rec["config_label"]),
                "raw_flags": list(rec["raw_flags"]),
                "effective_collector_flags": list(eff_flags),
                "check_fvs_dag": bool(rec.get("check_fvs_dag", False)),
                "verify_full_rescan": bool(rec.get("verify_full_rescan", False)),
                "status": str(rec["status"]),
                "purple_enqueued": rec.get("purple_enqueued"),
                "static_residual": rec.get("static_residual"),
                "failure": rec.get("failure"),
                "duplicates_collapsed": 0,
            }
            by_key[dedup_key] = entry
            unique_manifest.append(entry)
        else:
            canon = by_key[dedup_key]
            canon["duplicates_collapsed"] = int(canon["duplicates_collapsed"]) + 1
            duplicates.append(
                {
                    "check_id": str(rec["check_id"]),
                    "duplicate_of": canon["check_id"],
                    "dedup_key": [kind, case_key, backend, list(eff_flags)],
                    "kind": kind,
                    "case_or_seed_profile": case_key,
                    "backend": backend,
                    "config_label": str(rec["config_label"]),
                    "raw_flags": list(rec["raw_flags"]),
                    "effective_collector_flags": list(eff_flags),
                    "reason": rec.get("override_note") or "identical_effective_collector_flags",
                    "raw_status": str(rec["status"]),
                }
            )
    return unique_manifest, duplicates


# ---------------------------------------------------------------------------
# Counterexample Builders & Exhaustive Representative Regression Suite
# ---------------------------------------------------------------------------

def make_4node_asym_trace(seed: int = 4001) -> Trace:
    return Trace(
        seed=seed,
        profile="multi_cycle_split",
        nodes=4,
        ops=[
            TraceOp("build_4node_asym", {"slot_a": 0}),
            TraceOp("gc_collect", {"kind": "major"}),
            TraceOp("clear_edge", {"u": 3, "field": "b"}),  # Delete D -> A
            TraceOp("gc_collect", {"kind": "major"}),
        ],
        meta={"counterexample": "4node_asymmetric_split"},
    )


def make_2node_selfloop_trace(seed: int = 2001) -> Trace:
    return Trace(
        seed=seed,
        profile="multi_cycle_split",
        nodes=4,
        ops=[
            TraceOp("build_2node_selfloop", {"slot_a": 0, "slot_b": 1}),
            TraceOp("gc_collect", {"kind": "major"}),
            TraceOp("clear_edge", {"u": 1, "field": "a"}),  # Delete B -> A (B -> B stays)
            TraceOp("gc_collect", {"kind": "major"}),
        ],
        meta={"counterexample": "2node_selfloop"},
    )


def run_exhaustive_model_regressions() -> Tuple[bool, List[str]]:
    """Exhaustively test every valid representative choice on both counterexamples."""
    notes: List[str] = []
    ok = True

    # 1. 4-node asymmetric split (A->B->C<->D, D->A), nodes get IDs 1..4 (with leaf IDs interleaved).
    t4 = make_4node_asym_trace()
    probe4 = ShadowHeap(4)
    probe4.apply_op(t4.ops[0])
    ids4 = [probe4.root_slots[s] for s in range(4)]
    assert all(x is not None for x in ids4)
    buggy_leaked_4: List[int] = []
    for rep_idx in range(4):
        order = [ids4[rep_idx]] + [ids4[j] for j in range(4) if j != rep_idx]
        f_bug = _simulated_sscc_collect_snapshots(t4, mode="compress_buggy", forced_rep_order=order)
        f_fb = _simulated_sscc_collect_snapshots(t4, mode="compress_fallback", forced_rep_order=order)
        f_base = _simulated_sscc_collect_snapshots(t4, mode="base_sscc", forced_rep_order=order)
        if f_bug is not None and f_bug.kind == "major_leak":
            buggy_leaked_4.append(rep_idx)
        if f_fb is not None or f_base is not None:
            ok = False
            notes.append(f"4-node rep_idx={rep_idx} unexpected fail: fb={f_fb} base={f_base}")
    if set(buggy_leaked_4) != {0, 1}:
        ok = False
        notes.append(f"Expected buggy 4-node leaks for reps {{0,1}} (A,B), got {buggy_leaked_4}")
    else:
        notes.append("4-node split exhaustive reps {A,B,C,D}: buggy leaked {A,B}, fallback=0, base=0")

    # 2. 2-node self-loop (A->B, B->A, B->B).
    t2 = make_2node_selfloop_trace()
    probe2 = ShadowHeap(4)
    probe2.apply_op(t2.ops[0])
    ids2 = [probe2.root_slots[0], probe2.root_slots[1]]
    assert all(x is not None for x in ids2)
    buggy_leaked_2: List[int] = []
    for rep_idx in range(2):
        order = [ids2[rep_idx], ids2[1 - rep_idx]]
        f_bug = _simulated_sscc_collect_snapshots(t2, mode="compress_buggy", forced_rep_order=order)
        f_fb = _simulated_sscc_collect_snapshots(t2, mode="compress_fallback", forced_rep_order=order)
        f_base = _simulated_sscc_collect_snapshots(t2, mode="base_sscc", forced_rep_order=order)
        if f_bug is not None and f_bug.kind == "major_leak":
            buggy_leaked_2.append(rep_idx)
        if f_fb is not None or f_base is not None:
            ok = False
            notes.append(f"2-node rep_idx={rep_idx} unexpected fail: fb={f_fb} base={f_base}")
    if buggy_leaked_2 != [0]:
        ok = False
        notes.append(f"Expected buggy 2-node leak for rep {{0}} (A), got {buggy_leaked_2}")
    else:
        notes.append("2-node self-loop exhaustive reps {A,B}: buggy leaked {A}, fallback=0, base=0")

    return ok, notes


# ---------------------------------------------------------------------------
# Self-Test Suite (zero talqor binary required)
# ---------------------------------------------------------------------------

def run_self_test() -> int:
    # 1. Iterative DAG checker on 5,000-node deep chain + self-loop + 2-node cycle.
    n = 5000
    chain_adj = {i: [i + 1] for i in range(n - 1)}
    ok, cyc = is_dag(range(n), chain_adj)
    assert ok and cyc is None, f"Deep chain should be DAG: {cyc}"
    chain_adj[n - 1] = [n - 1]
    ok, cyc = is_dag(range(n), chain_adj)
    assert (not ok) and cyc == [n - 1, n - 1], f"Self-loop not caught: {cyc}"
    ok, cyc = is_dag(range(n), chain_adj, excluded={n - 1})
    assert ok and cyc is None, "Excluding self-loop vertex must restore DAG"
    ok, cyc = is_dag([0, 1], {0: [1], 1: [0]})
    assert (not ok) and cyc is not None and cyc[0] == cyc[-1] and len(cyc) == 3

    # 2. All 10 profiles pass ShadowHeap RC accounting + Base SSCC simulated oracle + emitter checks.
    for p_idx, prof in enumerate(PROFILES):
        tr = generate_trace(3000 + p_idx, profile=prof, nodes=8, ops=36)
        fail = _simulated_sscc_collect_snapshots(tr, mode="base_sscc")
        assert fail is None, f"Profile {prof} failed base_sscc sim: {fail}"
        src_plain = emit_talqor_program(tr, emit_oracle_hooks=False)
        src_hooked = emit_talqor_program(tr, emit_oracle_hooks=True)
        assert src_plain == emit_talqor_program(tr, emit_oracle_hooks=False), f"Non-deterministic emit for {prof}"
        assert "\r" not in src_plain and "\r" not in src_hooked
        assert "oracle_snapshot(" not in src_plain and "oracle_bind(" not in src_plain
        assert "oracle_snapshot(" in src_hooked and "oracle_bind(" in src_hooked
        assert "ORACLE_CHECK" in src_plain and "verify_zero_live_weak" in src_plain

    # 3. Direct StoreMove self-move / overwrite-source accounting test.
    sh = ShadowHeap(4)
    a = sh.alloc_node()
    b = sh.alloc_node()
    sh.set_root_slot(0, a, move=True)
    sh.set_root_slot(1, b, move=True)
    sh.store_copy(a, "a", b)
    sh.store_move(0, "a", 1)  # move b into a.a (same target already stored!)
    sh.check_accounting_invariant()
    assert sh.root_slots[1] is None and sh.expected_rc(b) == 1
    sh.store_move(0, "b", 0)  # self-move a into a.b (drops root 0!)
    sh.check_accounting_invariant()
    assert sh.root_slots[0] is None and sh.expected_rc(a) == 1
    assert set(sh.collect_garbage_major()) >= {a, b}

    # 4. Fault-injection checks verifying ALL 7 SnapshotVerifier failure classes.
    small_tr = generate_trace(777, profile="self_loop", nodes=4, ops=6)
    expected_faults = (
        "premature_free",
        "major_leak",
        "fvs_violation",
        "rc_mismatch",
        "weak_mismatch",
        "header_bit_mismatch",
        "epoch_reuse",
    )
    for fk in expected_faults:
        got = _simulated_sscc_collect_snapshots(small_tr, mode="base_sscc", inject_fault=fk)
        assert got is not None and got.kind == fk, f"Expected fault {fk}, got {got}"

    # Verify S_new & S_old overlap is caught explicitly.
    v_ov = SnapshotVerifier(is_sscc=True, check_fvs_dag=True)
    ov_fail = v_ov.verify_snapshot(
        ShadowHeap(2),
        {
            "seq": 1,
            "event": "step",
            "step_id": 1,
            "nodes": [],
            "s_new": [[TAG_OBJECT, 0x100]],
            "s_old": [[TAG_OBJECT, 0x100]],
        },
    )
    assert ov_fail is not None and ov_fail.kind == "header_bit_mismatch"

    # Regression test (Defect 1): all reachable bound nodes vanish (`nodes: []`) must trigger `premature_free`.
    sh_pf = ShadowHeap(2)
    sh_pf.apply_op(TraceOp("alloc_slot", {"slot": 0}))
    empty_snap = {"seq": 1, "event": "step", "step_id": 1, "nodes": [], "s_new": [], "s_old": []}
    v_pf = SnapshotVerifier(is_sscc=True, check_fvs_dag=True, check_reachability=True)
    pf_fail = v_pf.verify_snapshot(sh_pf, empty_snap)
    assert pf_fail is not None and pf_fail.kind == "premature_free", f"Expected premature_free on empty nodes, got {pf_fail}"
    v_struct = SnapshotVerifier(is_sscc=True, check_fvs_dag=True, check_reachability=False)
    assert v_struct.verify_snapshot(sh_pf, empty_snap) is None, "check_reachability=False should skip reachability"

    # Regression test (Defect 4): gc_collect(kind="minor") runs Major GC in ShadowHeap (matches talqor_gc_collect).
    sh_mgc = ShadowHeap(2)
    sh_mgc.apply_op(TraceOp("self_loop", {"slot": 0, "keep": False}))
    assert sh_mgc.apply_op(TraceOp("gc_collect", {"kind": "minor"})) == "major_gc_exit"
    assert not sh_mgc.reachable_node_ids()
    assert all(not obj.alive for obj in sh_mgc.objs.values() if obj.kind == "Node"), "gc_collect(minor) must reclaim unreachable cycle"
    assert sh_mgc.weak_upgrade(0) is None, "gc_collect(minor) must expire weak observer on freed cycle"

    # Regression tests (Defects 2 & 5): missing/empty/truncated logs, step_id==0 struct checks, and invalid step_id.
    import tempfile
    with tempfile.TemporaryDirectory() as tmp_d:
        tmp = Path(tmp_d)
        tiny_tr = Trace(seed=901, profile="self_loop", nodes=4, ops=[TraceOp("alloc_slot", {"slot": 0})])
        missing_p = tmp / "missing.jsonl"
        f_miss = verify_oracle_log(tiny_tr, missing_p, is_sscc=True, check_fvs_dag=True)
        assert f_miss is not None and f_miss.kind == "missing_oracle_log", f"Expected missing_oracle_log, got {f_miss}"
        empty_p = tmp / "empty.jsonl"
        empty_p.write_text("", encoding="utf-8", newline="\n")
        f_emp = verify_oracle_log(tiny_tr, empty_p, is_sscc=True, check_fvs_dag=True)
        assert f_emp is not None and f_emp.kind == "missing_oracle_log", f"Expected missing_oracle_log on empty log, got {f_emp}"
        # Truncated log missing step 2.
        trunc_p = tmp / "trunc.jsonl"
        step1_ok = {"seq": 1, "event": "step", "step_id": 1, "nodes": [{"tag": TAG_OBJECT, "ptr": 0x100, "epoch": 1, "oid": 1, "cycle_capable": True, "rc": 1, "in_new": False, "in_old": False, "hdr_buf": False, "hdr_old": False, "edges": []}], "s_new": [], "s_old": []}
        trunc_p.write_text(json.dumps(step1_ok) + "\n", encoding="utf-8", newline="\n")
        f_trunc = verify_oracle_log(tiny_tr, trunc_p, is_sscc=True, check_fvs_dag=True)
        assert f_trunc is not None and f_trunc.kind == "missing_oracle_snapshot", f"Expected missing_oracle_snapshot, got {f_trunc}"
        # Unexpected step_id > len(ops)+1.
        bad_step_p = tmp / "bad_step.jsonl"
        step2_ok = {"seq": 2, "event": "step", "step_id": 2, "nodes": [], "s_new": [], "s_old": []}
        bad_step_snap = {"seq": 3, "event": "step", "step_id": 3, "nodes": [], "s_new": [], "s_old": []}
        bad_step_p.write_text(
            "\n".join(json.dumps(x) for x in (step1_ok, step2_ok, bad_step_snap)) + "\n",
            encoding="utf-8",
            newline="\n",
        )
        f_bad_s = verify_oracle_log(tiny_tr, bad_step_p, is_sscc=True, check_fvs_dag=True)
        assert f_bad_s is not None and f_bad_s.kind == "unexpected_step_id", f"Expected unexpected_step_id, got {f_bad_s}"
        # Defect 5: step_id == 0 automatic GC snapshot with FVS violation must be caught!
        step0_bad = {
            "seq": 0,
            "event": "major_gc_enter",
            "step_id": 0,
            "nodes": [{"tag": TAG_OBJECT, "ptr": 0x200, "epoch": 1, "oid": None, "cycle_capable": True, "rc": 1, "in_new": False, "in_old": False, "hdr_buf": False, "hdr_old": False, "edges": [[TAG_OBJECT, 0x200]]}],
            "s_new": [],
            "s_old": [],
        }
        s0_p = tmp / "step0_bad.jsonl"
        s0_p.write_text(
            "\n".join(json.dumps(x) for x in (step0_bad, step1_ok, step2_ok)) + "\n",
            encoding="utf-8",
            newline="\n",
        )
        f_s0 = verify_oracle_log(tiny_tr, s0_p, is_sscc=True, check_fvs_dag=True)
        assert f_s0 is not None and f_s0.kind == "fvs_violation", f"Expected fvs_violation on step_id=0, got {f_s0}"
        # Valid step_id=0 snapshot + step 1 + step 2 passes.
        step0_ok = {
            "seq": 0,
            "event": "major_gc_enter",
            "step_id": 0,
            "nodes": [{"tag": TAG_OBJECT, "ptr": 0x200, "epoch": 1, "oid": None, "cycle_capable": True, "rc": 1, "in_new": True, "in_old": False, "hdr_buf": True, "hdr_old": False, "edges": [[TAG_OBJECT, 0x200]]}],
            "s_new": [[TAG_OBJECT, 0x200]],
            "s_old": [],
        }
        s0_ok_p = tmp / "step0_ok.jsonl"
        s0_ok_p.write_text(
            "\n".join(json.dumps(x) for x in (step0_ok, step1_ok, step2_ok)) + "\n",
            encoding="utf-8",
            newline="\n",
        )
        assert verify_oracle_log(tiny_tr, s0_ok_p, is_sscc=True, check_fvs_dag=True) is None

    # 5. Exhaustive representative checks on 4-node asymmetric split & 2-node self-loop.
    reg_ok, reg_notes = run_exhaustive_model_regressions()
    assert reg_ok, f"Model regressions failed: {reg_notes}"

    # 6. `ddmin` delta-shrinking tests on noisy 4-node split and 2-node self-loop traces.
    rng = random.Random(2026)
    noise_before = [TraceOp("alloc_slot", {"slot": rng.randrange(4)}) for _ in range(16)]
    noise_mid = [TraceOp("set_weak", {"u": rng.randrange(4), "v": rng.randrange(4)}) for _ in range(12)]
    noise_after = [TraceOp("drop_root", {"slot": rng.randrange(4)}) for _ in range(12)]

    # 4-node split embedded in 40 noise ops.
    t4_base = make_4node_asym_trace()
    t4_noisy = Trace(
        seed=4002,
        profile="multi_cycle_split",
        nodes=4,
        ops=noise_before + t4_base.ops[:2] + noise_mid + t4_base.ops[2:] + noise_after,
    )
    # Deterministic runner forcing the first allocated Node in any candidate as sole rep.
    def buggy_runner_first_rep(cand: Trace) -> Optional[OracleFailure]:
        return _simulated_sscc_collect_snapshots(cand, mode="compress_buggy")

    f4_init = buggy_runner_first_rep(t4_noisy)
    assert f4_init is not None and f4_init.kind == "major_leak", f"Expected initial 4-node leak, got {f4_init}"
    t4_min, f4_min, e4 = shrink_trace(t4_noisy, buggy_runner_first_rep, target_kind="major_leak")
    assert f4_min is not None and f4_min.kind == "major_leak"
    assert len(t4_min.ops) <= 4, f"Expected 4-node trace shrunk <= 4 ops, got {len(t4_min.ops)}: {t4_min.ops}"

    # 2-node self-loop embedded in 40 noise ops.
    t2_base = make_2node_selfloop_trace()
    t2_noisy = Trace(
        seed=2002,
        profile="multi_cycle_split",
        nodes=4,
        ops=noise_before + t2_base.ops[:2] + noise_mid + t2_base.ops[2:] + noise_after,
    )
    f2_init = buggy_runner_first_rep(t2_noisy)
    assert f2_init is not None and f2_init.kind == "major_leak", f"Expected initial 2-node leak, got {f2_init}"
    t2_min, f2_min, e2 = shrink_trace(t2_noisy, buggy_runner_first_rep, target_kind="major_leak")
    assert f2_min is not None and f2_min.kind == "major_leak"
    assert len(t2_min.ops) <= 4, f"Expected 2-node trace shrunk <= 4 ops, got {len(t2_min.ops)}: {t2_min.ops}"
    # Verify JSON round-trip preserves exact canonical hash.
    rt_json = json.loads(json.dumps(t2_min.to_dict()))
    assert Trace.from_dict(rt_json).canonical_hash() == t2_min.canonical_hash()

    # 7. Deduplicated 92-unique manifest accounting test (80 fuzz + 16 raw -> 12 unique regressions).
    synth_raw: List[Dict[str, Any]] = []
    for off in range(10):
        s = 5000 + off
        p = PROFILES[off % len(PROFILES)]
        for be in ("llvm", "cranelift"):
            for cfg in ("br_fixed", "br_adaptive", "sscc", "sscc_fvs"):
                raw_f, eff_f, note = canonical_effective_collector_flags(cfg, ())
                synth_raw.append(
                    {
                        "check_id": f"fuzz:{s}:{p}:{be}:{cfg}",
                        "kind": "fuzz",
                        "case_or_seed_profile": f"seed={s},profile={p}",
                        "backend": be,
                        "config_label": cfg,
                        "raw_flags": list(raw_f),
                        "effective_collector_flags": list(eff_f),
                        "override_note": note,
                        "check_fvs_dag": cfg in FVS_DAG_CONFIGS,
                        "verify_full_rescan": True,
                        "status": "PASS",
                    }
                )
    for case in ("4node_asym_split", "2node_selfloop"):
        for be in ("llvm", "cranelift"):
            for cfg, xflags, label in (
                ("sscc", (), "sscc"),
                ("sscc_comp", (), "sscc_comp"),
                ("sscc", ("--sscc-compress-fvs",), "sscc+fvs"),
                ("sscc_comp", ("--sscc-compress-fvs",), "sscc_comp+fvs"),
            ):
                raw_f, eff_f, note = canonical_effective_collector_flags(cfg, xflags)
                synth_raw.append(
                    {
                        "check_id": f"reg:{case}:{be}:{label}",
                        "kind": "regression",
                        "case_or_seed_profile": case,
                        "backend": be,
                        "config_label": label,
                        "raw_flags": list(raw_f),
                        "effective_collector_flags": list(eff_f),
                        "override_note": note,
                        "check_fvs_dag": (cfg in FVS_DAG_CONFIGS),
                        "verify_full_rescan": True,
                        "status": "PASS",
                    }
                )
    u_man, dups = build_unique_checks_manifest(synth_raw)
    assert len(synth_raw) == 96, f"Expected 96 raw synthetic records, got {len(synth_raw)}"
    assert len(u_man) == 92, f"Expected 92 unique synthetic records, got {len(u_man)}"
    assert len(dups) == 4, f"Expected 4 duplicate synthetic records, got {len(dups)}"
    assert sum(1 for r in u_man if r["kind"] == "fuzz") == 80
    assert sum(1 for r in u_man if r["kind"] == "regression") == 12
    assert all("compress_scc_overrides_compress_fvs" in d["reason"] for d in dups)

    print(
        f"[shadow_oracle] SELF_TEST_OK "
        f"(profiles={len(PROFILES)}, faults={len(expected_faults)}, "
        f"manifest_dedup=96->92 [80 fuzz + 12 unique reg, 4 collapsed], "
        f"shrink_4node={len(t4_noisy.ops)}->{len(t4_min.ops)} ops [{e4} evals], "
        f"shrink_2node={len(t2_noisy.ops)}->{len(t2_min.ops)} ops [{e2} evals])"
    )
    for note in reg_notes:
        print(f"  - {note}")
    return 0


def _replay_shadow_only(trace: Trace) -> ShadowHeap:
    sh = ShadowHeap(trace.nodes)
    for op in trace.ops:
        sh.apply_op(op)
    return sh


# ---------------------------------------------------------------------------
# CLI Entry Point
# ---------------------------------------------------------------------------

def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Independent Python Shadow Graph Oracle & delta-shrinking harness for Talqor v1.8."
    )
    parser.add_argument("--self-test", action="store_true", help="Run pure-Python oracle & shrinker self-tests.")
    parser.add_argument("--regression-suite", action="store_true", help="Run 4-node split & 2-node self-loop regressions.")
    parser.add_argument(
        "--full-92-suite",
        action="store_true",
        help=(
            "Run the complete 92-unique (96 raw) live Shadow Oracle suite: "
            "80 fuzz checks (10 paired seed/profile x 2 backends x 4 configs incl. sscc_fvs) "
            "+ 16 raw regression runs (12 unique + 4 sscc_comp+fvs duplicates collapsed)."
        ),
    )
    parser.add_argument("--no-binary", action="store_true", help="Run --regression-suite on the Python model only.")
    parser.add_argument("--replay", default="", help="Deterministically replay a saved Trace JSON file.")
    parser.add_argument("--sim-mode", choices=("", "base_sscc", "compress_buggy", "compress_fallback"), default="")
    parser.add_argument("--seeds", type=int, default=10)
    parser.add_argument("--seed-start", type=int, default=5000)
    parser.add_argument("--profile", choices=("all", *PROFILES), default="all")
    parser.add_argument("--nodes", type=int, default=12)
    parser.add_argument("--ops", type=int, default=48)
    parser.add_argument("--backends", default="llvm,cranelift")
    parser.add_argument("--configs", default="br_adaptive,sscc")
    parser.add_argument("--oracle-hooks", action="store_true", help="Emit oracle_bind/oracle_snapshot & read TALQOR_SSCC_ORACLE_LOG.")
    parser.add_argument(
        "--verify-full-rescan",
        action="store_true",
        help="Set TALQOR_SSCC_VERIFY_FULL_RESCAN=1 for live oracle binaries.",
    )
    parser.add_argument("--json-out", default="", help="Optional output path for structured JSON manifest.")
    parser.add_argument("--shrink", action="store_true", default=True, help="Shrink failing traces via ddmin (default: on).")
    parser.add_argument("--no-shrink", dest="shrink", action="store_false")
    parser.add_argument("--max-shrink-evals", type=int, default=80)
    parser.add_argument("--max-static-residual", type=int, default=8)
    parser.add_argument("--talqor-bin", default="")
    parser.add_argument("--talqor-extra-flags", default="")
    parser.add_argument("--vcvars", default="")
    parser.add_argument("--timeout", type=float, default=120.0)
    parser.add_argument("--fail-dir", default=str(DEFAULT_FAIL_DIR))
    parser.add_argument("--build-dir", default=str(DEFAULT_BUILD_DIR))
    return parser.parse_args()


def _save_failure_artifact(fail_dir: Path, trace: Trace, fail: OracleFailure, *, label: str) -> Tuple[Path, Path]:
    fail_dir.mkdir(parents=True, exist_ok=True)
    stem = f"{label}_seed{trace.seed}_{fail.kind}"
    json_path = fail_dir / f"{stem}.json"
    tq_path = fail_dir / f"{stem}.tq"
    payload = {"failure": str(fail), "failure_kind": fail.kind, "trace": trace.to_dict()}
    json_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    tq_path.write_text(emit_talqor_program(trace, emit_oracle_hooks=False), encoding="utf-8", newline="\n")
    return json_path, tq_path


def _load_live_env(args: argparse.Namespace) -> Tuple[Path, Dict[str, str], List[str]]:
    run_awfy, _ = _import_awfy_helpers()
    DEFAULT_LLVM_BIN_DIR = run_awfy.DEFAULT_LLVM_BIN_DIR
    DEFAULT_TALQOR_BIN = run_awfy.DEFAULT_TALQOR_BIN
    DEFAULT_VCVARS = run_awfy.DEFAULT_VCVARS
    FALLBACK_FROZEN_TALQOR_BIN = run_awfy.FALLBACK_FROZEN_TALQOR_BIN
    load_msvc_llvm_env = run_awfy.load_msvc_llvm_env
    resolve_binary = run_awfy.resolve_binary

    vcvars = Path(args.vcvars) if args.vcvars else DEFAULT_VCVARS
    env = load_msvc_llvm_env(vcvars, DEFAULT_LLVM_BIN_DIR)
    bin_path = resolve_binary(args.talqor_bin, DEFAULT_TALQOR_BIN, "talqor", fallbacks=(FALLBACK_FROZEN_TALQOR_BIN,))
    extra = shlex.split(args.talqor_extra_flags) if args.talqor_extra_flags.strip() else []
    return bin_path, env, extra


def _run_live_regressions(
    *,
    talqor_bin: Path,
    env: Mapping[str, str],
    build_dir: Path,
    reg_backends: Sequence[str],
    base_extra: Sequence[str],
    passes: Sequence[Tuple[str, Tuple[str, ...]]],
    max_static_residual: int,
    timeout_sec: float,
    verify_full_rescan: bool,
) -> Tuple[List[Dict[str, Any]], int]:
    from check_counters import parse_counters_output, summarize_counters
    from run_awfy import run_checked

    build_dir.mkdir(parents=True, exist_ok=True)
    exe_suffix = ".exe" if platform.system() == "Windows" else ""
    archived = [
        ("4node_asym_split", ARCHIVED_FAILURES_DIR / "compress_scc_4node_asymmetric_split.tq"),
        ("2node_selfloop", ARCHIVED_FAILURES_DIR / "compress_scc_2node_selfloop.tq"),
    ]
    records: List[Dict[str, Any]] = []
    failed = 0
    for pass_label, pass_flags in passes:
        merged_extra = list(base_extra) + [fl for fl in pass_flags if fl not in base_extra]
        for label, tq_path in archived:
            if not tq_path.exists():
                print(f"[regression:live] SKIP missing archived file: {tq_path}")
                failed += 1
                continue
            for be in reg_backends:
                for cfg in ("sscc", "sscc_comp"):
                    cfg_tag = f"{cfg}_{pass_label}" if pass_label else cfg
                    stem = build_dir / f"reg_{label}_{be}_{cfg_tag}"
                    exe = stem.with_suffix(exe_suffix)
                    raw_f, eff_f, note = canonical_effective_collector_flags(cfg, merged_extra)
                    cmd = [
                        str(talqor_bin),
                        "build",
                        str(tq_path),
                        "-O2",
                        f"--backend={be}",
                        "--runtime-counters-json",
                    ]
                    if be == "llvm":
                        cmd.append("--llvm-opt=O2")
                    cmd.extend(raw_f)
                    cmd.extend(["-o", str(stem)])
                    run_env = dict(env)
                    if verify_full_rescan:
                        run_env["TALQOR_SSCC_VERIFY_FULL_RESCAN"] = "1"
                    failure_msg: Optional[str] = None
                    residual: Optional[int] = None
                    purple: Optional[int] = None
                    status = "FAIL"
                    try:
                        run_checked(cmd, cwd=build_dir, env=dict(env), timeout_sec=180.0, label=f"Build {stem.name}")
                        _, stderr, _ = run_checked(
                            [str(exe)], cwd=build_dir, env=run_env, timeout_sec=timeout_sec, label=f"Run {stem.name}"
                        )
                        cnt = summarize_counters(parse_counters_output("RESULT verified=true\n", stderr, stem.name))
                        residual = int(cnt["static_residual"])
                        purple = int(cnt["purple_enqueued"])
                        status = "PASS" if (0 <= residual <= max_static_residual and purple == 0) else "FAIL"
                        if status == "FAIL":
                            failure_msg = f"residual={residual}, purple={purple}"
                    except Exception as exc:
                        failure_msg = str(exc)
                    print(
                        f"[regression:live] {label} [{be}:{cfg_tag}] -> {status} "
                        f"(residual={residual}, purple={purple})"
                    )
                    if status == "FAIL":
                        failed += 1
                    records.append(
                        {
                            "check_id": f"reg:{label}:{be}:{cfg_tag}",
                            "kind": "regression",
                            "case_or_seed_profile": label,
                            "backend": be,
                            "config_label": cfg_tag,
                            "raw_flags": list(raw_f),
                            "effective_collector_flags": list(eff_f),
                            "override_note": note,
                            "check_fvs_dag": False,
                            "verify_full_rescan": verify_full_rescan,
                            "status": status,
                            "residual": residual,
                            "static_residual": residual,
                            "purple_enqueued": purple,
                            "failure": failure_msg,
                        }
                    )
    return records, failed


def _write_oracle_json_manifest(
    json_out: Path,
    *,
    mode: str,
    raw_records: Sequence[Mapping[str, Any]],
    model_notes: Sequence[str],
    model_ok: bool,
    talqor_bin: Optional[Path],
    verify_full_rescan: bool,
    oracle_hooks: bool,
    seed_start: int,
    seeds: int,
    backends: Sequence[str],
    configs: Sequence[str],
) -> Dict[str, Any]:
    from datetime import datetime, timezone

    unique_manifest, duplicates = build_unique_checks_manifest(raw_records)
    raw_failed = sum(1 for r in raw_records if r["status"] != "PASS")
    unique_failed = sum(1 for r in unique_manifest if r["status"] != "PASS")
    fuzz_unique = sum(1 for r in unique_manifest if r["kind"] == "fuzz")
    reg_unique = sum(1 for r in unique_manifest if r["kind"] == "regression")
    reg_raw = sum(1 for r in raw_records if r["kind"] == "regression")
    fvs_dag_checked = sum(1 for r in unique_manifest if r["check_fvs_dag"])
    all_passed = bool(model_ok and raw_failed == 0 and unique_failed == 0)
    summary = (
        f"raw={len(raw_records)} unique={len(unique_manifest)} "
        f"(fuzz={fuzz_unique}, regression_unique={reg_unique}/{reg_raw} raw, "
        f"duplicates_collapsed={len(duplicates)}), "
        f"fvs_dag_checked={fvs_dag_checked}, verify_full_rescan={verify_full_rescan}, "
        f"failed={raw_failed}"
    )
    payload: Dict[str, Any] = {
        "schema_version": 2,
        "generated_utc": datetime.now(timezone.utc).isoformat().replace("+00:00", "Z"),
        "mode": mode,
        "command": list(sys.argv),
        "talqor_bin": str(talqor_bin) if talqor_bin else None,
        "oracle_hooks": oracle_hooks,
        "verify_full_rescan": verify_full_rescan,
        "check_fvs_dag": (fvs_dag_checked > 0),
        "seed_start": seed_start,
        "seeds": seeds,
        "backends": list(backends),
        "configs": list(configs),
        "model_regressions_ok": model_ok,
        "model_regressions": list(model_notes),
        "raw_total": len(raw_records),
        "raw_failed": raw_failed,
        "unique_checks_count": len(unique_manifest),
        "unique_fuzz_count": fuzz_unique,
        "unique_regression_count": reg_unique,
        "raw_regression_count": reg_raw,
        "duplicates_collapsed_count": len(duplicates),
        "fvs_dag_checked_count": fvs_dag_checked,
        "failed": raw_failed,
        "all_passed": all_passed,
        "summary": summary,
        "dedup_key_schema": ["kind", "case_or_seed_profile", "backend", "effective_collector_flags"],
        "duplicates_collapsed": duplicates,
        "unique_checks_manifest": unique_manifest,
        "raw_checks": list(raw_records),
    }
    json_out.parent.mkdir(parents=True, exist_ok=True)
    json_out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"[oracle] Wrote manifest: {json_out} ({summary})")
    return payload


def main() -> int:
    args = parse_args()
    if args.self_test:
        return run_self_test()

    verify_full_rescan = bool(args.verify_full_rescan or os.environ.get("TALQOR_SSCC_VERIFY_FULL_RESCAN") == "1")

    if args.replay:
        raw = json.loads(Path(args.replay).read_text(encoding="utf-8"))
        trace = Trace.from_dict(raw["trace"] if "trace" in raw else raw)
        if args.sim_mode:
            res = _simulated_sscc_collect_snapshots(trace, mode=args.sim_mode)
            if res is None:
                print(f"[replay] PASS sim={args.sim_mode} trace={args.replay}")
                return 0
            print(f"[replay] FAIL sim={args.sim_mode}: {res}", file=sys.stderr)
            return 1
        talqor_bin, env, extra = _load_live_env(args)
        backend = [b.strip() for b in args.backends.split(",") if b.strip()][0]
        cfg = [c.strip() for c in args.configs.split(",") if c.strip()][0]
        res = _execute_live_trace(
            trace,
            talqor_bin=talqor_bin,
            backend=backend,
            config_name=cfg,
            msvc_llvm_env=env,
            build_dir=Path(args.build_dir),
            extra_flags=extra,
            enable_oracle_hooks=args.oracle_hooks,
            max_static_residual=args.max_static_residual,
            timeout_sec=args.timeout,
            verify_full_rescan=verify_full_rescan,
        )
        if res is None:
            print(f"[replay] PASS {backend}:{cfg} trace={args.replay}")
            return 0
        print(f"[replay] FAIL {backend}:{cfg}: {res}", file=sys.stderr)
        return 1

    if args.regression_suite and not args.full_92_suite:
        ok, notes = run_exhaustive_model_regressions()
        for note in notes:
            print(f"[regression:model] {note}")
        if not ok:
            return 1
        if args.no_binary:
            print("[regression] MODEL_ONLY_OK")
            return 0
        talqor_bin, env, extra = _load_live_env(args)
        reg_backends = [b.strip() for b in args.backends.split(",") if b.strip()]
        reg_records, failed = _run_live_regressions(
            talqor_bin=talqor_bin,
            env=env,
            build_dir=Path(args.build_dir),
            reg_backends=reg_backends,
            base_extra=extra,
            passes=(("", ()),),
            max_static_residual=args.max_static_residual,
            timeout_sec=args.timeout,
            verify_full_rescan=verify_full_rescan,
        )
        if args.json_out:
            _write_oracle_json_manifest(
                Path(args.json_out),
                mode="regression_suite",
                raw_records=reg_records,
                model_notes=notes,
                model_ok=ok,
                talqor_bin=talqor_bin,
                verify_full_rescan=verify_full_rescan,
                oracle_hooks=False,
                seed_start=args.seed_start,
                seeds=0,
                backends=reg_backends,
                configs=("sscc", "sscc_comp"),
            )
        return 1 if failed else 0

    # Live oracle fuzzing mode (or combined `--full-92-suite`).
    talqor_bin, env, extra = _load_live_env(args)
    if args.full_92_suite:
        backends = ["llvm", "cranelift"]
        configs = ["br_fixed", "br_adaptive", "sscc", "sscc_fvs"]
        seeds = 10
        seed_start = 5000
        profile = "all"
        enable_hooks = True
        verify_full_rescan = True
    else:
        backends = [b.strip() for b in args.backends.split(",") if b.strip()]
        configs = [c.strip() for c in args.configs.split(",") if c.strip()]
        seeds = args.seeds
        seed_start = args.seed_start
        profile = args.profile
        enable_hooks = bool(args.oracle_hooks)

    fail_dir = Path(args.fail_dir)
    build_dir = Path(args.build_dir)
    failures = 0
    raw_records: List[Dict[str, Any]] = []
    model_ok = True
    model_notes: List[str] = []

    if args.full_92_suite:
        model_ok, model_notes = run_exhaustive_model_regressions()
        for note in model_notes:
            print(f"[regression:model] {note}")
        if not model_ok:
            failures += 1

    for off in range(seeds):
        seed = seed_start + off
        prof = PROFILES[off % len(PROFILES)] if profile == "all" else profile
        trace = generate_trace(seed, profile=prof, nodes=args.nodes, ops=args.ops)
        for be in backends:
            for cfg in configs:
                raw_f, eff_f, note = canonical_effective_collector_flags(cfg, extra)

                def runner(cand: Trace) -> Optional[OracleFailure]:
                    return _execute_live_trace(
                        cand,
                        talqor_bin=talqor_bin,
                        backend=be,
                        config_name=cfg,
                        msvc_llvm_env=env,
                        build_dir=build_dir,
                        extra_flags=extra,
                        enable_oracle_hooks=enable_hooks,
                        max_static_residual=args.max_static_residual,
                        timeout_sec=args.timeout,
                        verify_full_rescan=verify_full_rescan,
                    )

                fail = runner(trace)
                check_fvs_dag = bool(enable_hooks and cfg in FVS_DAG_CONFIGS)
                if fail is not None:
                    failures += 1
                    print(f"[FAIL] seed={seed} profile={prof} [{be}:{cfg}] {fail}", file=sys.stderr)
                    if args.shrink:
                        min_tr, min_fail, evals = shrink_trace(
                            trace, runner, target_kind=fail.kind, max_evals=args.max_shrink_evals
                        )
                        jp, tp = _save_failure_artifact(
                            fail_dir, min_tr, min_fail or fail, label=f"min_{be}_{cfg}"
                        )
                        print(f"  -> shrunk {len(trace.ops)} -> {len(min_tr.ops)} ops ({evals} evals): {jp}, {tp}", file=sys.stderr)
                    else:
                        _save_failure_artifact(fail_dir, trace, fail, label=f"raw_{be}_{cfg}")
                    raw_records.append(
                        {
                            "check_id": f"fuzz:{seed}:{prof}:{be}:{cfg}",
                            "kind": "fuzz",
                            "case_or_seed_profile": f"seed={seed},profile={prof}",
                            "backend": be,
                            "config_label": cfg,
                            "raw_flags": list(raw_f),
                            "effective_collector_flags": list(eff_f),
                            "override_note": note,
                            "check_fvs_dag": check_fvs_dag,
                            "verify_full_rescan": verify_full_rescan,
                            "status": "FAIL",
                            "purple_enqueued": None,
                            "static_residual": None,
                            "failure": str(fail),
                        }
                    )
                else:
                    print(f"[oracle] seed={seed} profile={prof:18s} [{be}:{cfg}] PASS")
                    raw_records.append(
                        {
                            "check_id": f"fuzz:{seed}:{prof}:{be}:{cfg}",
                            "kind": "fuzz",
                            "case_or_seed_profile": f"seed={seed},profile={prof}",
                            "backend": be,
                            "config_label": cfg,
                            "raw_flags": list(raw_f),
                            "effective_collector_flags": list(eff_f),
                            "override_note": note,
                            "check_fvs_dag": check_fvs_dag,
                            "verify_full_rescan": verify_full_rescan,
                            "status": "PASS",
                            "purple_enqueued": 0 if cfg.startswith("sscc") else None,
                            "static_residual": None,
                            "failure": None,
                        }
                    )

    if args.full_92_suite:
        # Pass 1: base sscc + sscc_comp (8 unique). Pass 2: + --sscc-compress-fvs (4 new unique + 4 sscc_comp overrides).
        reg_records, reg_failed = _run_live_regressions(
            talqor_bin=talqor_bin,
            env=env,
            build_dir=build_dir,
            reg_backends=backends,
            base_extra=extra,
            passes=(("base", ()), ("fvs", ("--sscc-compress-fvs",))),
            max_static_residual=args.max_static_residual,
            timeout_sec=args.timeout,
            verify_full_rescan=verify_full_rescan,
        )
        raw_records.extend(reg_records)
        failures += reg_failed

    if args.json_out:
        _write_oracle_json_manifest(
            Path(args.json_out),
            mode=("full_92_suite" if args.full_92_suite else "fuzz"),
            raw_records=raw_records,
            model_notes=model_notes,
            model_ok=model_ok,
            talqor_bin=talqor_bin,
            verify_full_rescan=verify_full_rescan,
            oracle_hooks=enable_hooks,
            seed_start=seed_start,
            seeds=seeds,
            backends=backends,
            configs=configs,
        )

    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
