#!/usr/bin/env python3
"""Declarative registry for the Talqor Phase 3C/3D large-scale & adversarial
cycle-collector benchmark suite (`bench/scale/`).

Separates large-scale graph/tree/adversarial workloads from `bench/awfy/` so
AWFY core token counts (`4,408` o200k_base) remain strictly untouched.
"""
from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Dict, Tuple


SCALE_DIR = Path(__file__).resolve().parent


@dataclass(frozen=True)
class ScaleBenchmarkSpec:
    name: str
    slug: str
    category: str  # "acyclic" | "cyclic" | "adversarial"
    default_ns: Tuple[int, ...]
    quick_ns: Tuple[int, ...]
    default_extra: int
    default_samples: int = 5
    default_warmup: int = 1
    description: str = ""


SCALE_BENCHMARKS: Tuple[ScaleBenchmarkSpec, ...] = (
    ScaleBenchmarkSpec(
        name="AcyclicBTree",
        slug="acyclic_btree",
        category="acyclic",
        default_ns=(4095, 8191, 16383, 32767, 65535, 262143),
        quick_ns=(4095, 16383, 65535),
        default_extra=4,
        description=(
            "Kill-Switch #2 extension: balanced mutable TreeNode binary tree "
            "with iterative explicit-stack read-only sum traversals."
        ),
    ),
    ScaleBenchmarkSpec(
        name="AcyclicLList",
        slug="acyclic_llist",
        category="acyclic",
        default_ns=(1000, 10000, 100000, 500000, 1000000),
        quick_ns=(1000, 10000, 100000),
        default_extra=4,
        description=(
            "Mutable singly-linked ListNode chain with iterative traversal, "
            "in-place pointer reversal, and stack-safe iterative unlink."
        ),
    ),
    ScaleBenchmarkSpec(
        name="AcyclicRBTree",
        slug="acyclic_rbtree",
        category="acyclic",
        default_ns=(1000, 10000, 50000, 200000, 500000),
        quick_ns=(1000, 10000, 50000),
        default_extra=2,
        description=(
            "Mutable Red-Black Tree with pointer-mutating rotations and "
            "read-only lookups (mix of proved fresh inserts and shared rotations)."
        ),
    ),
    ScaleBenchmarkSpec(
        name="CyclicMixedGraph",
        slug="cyclic_mixed_graph",
        category="cyclic",
        default_ns=(1000, 10000, 50000, 200000),
        quick_ns=(1000, 10000, 50000),
        default_extra=5,
        description=(
            "Persistent live cyclic clusters interleaved with short-lived dead "
            "cycles and acyclic scratch trees (stresses S_new/S_old survival)."
        ),
    ),
    ScaleBenchmarkSpec(
        name="CyclicFigure8Split",
        slug="cyclic_figure8_split",
        category="cyclic",
        default_ns=(1000, 10000, 50000, 100000),
        quick_ns=(1000, 10000),
        default_extra=3,
        description=(
            "Guardrail C adversarial topology: figure-8 bridge deletions and "
            "bridged cycle chains dropped in staggered waves after minor GC."
        ),
    ),
    ScaleBenchmarkSpec(
        name="AdversarialStoreHeavy",
        slug="adversarial_store_heavy",
        category="adversarial",
        default_ns=(1000, 10000, 50000, 100000),
        quick_ns=(1000, 10000),
        default_extra=100,
        description=(
            "Worst-case store-heavy pointer churn on escaped same-SCC nodes "
            "(extra = mutation percentage rho in 0..100; maps SSCC vs br-adaptive crossover)."
        ),
    ),
)

# Canonical same-compiler cycle-collector configurations (ADR 0014 §5.3).
SCALE_CONFIGS: Dict[str, Tuple[str, ...]] = {
    "br_fixed": ("--cycle-collector=br-fixed",),
    "br_adaptive": ("--cycle-collector=br-adaptive",),
    "sscc_raw": ("--cycle-collector=sscc", "--no-sscc-elision"),
    "sscc": ("--cycle-collector=sscc",),
    "sscc_comp": ("--cycle-collector=sscc", "--sscc-compress-scc"),
}


def source_path(lang: str, slug: str) -> Path:
    if lang == "talqor":
        return SCALE_DIR / "talqor" / f"{slug}.tq"
    if lang == "cpp":
        return SCALE_DIR / "cpp" / f"{slug}.cpp"
    raise ValueError(f"Unsupported scale benchmark language: {lang}")


def is_implemented(spec: ScaleBenchmarkSpec, lang: str = "talqor") -> bool:
    return source_path(lang, spec.slug).is_file()


def select_scale_suite(
    only: str = "", *, implemented_only: bool = True
) -> Tuple[ScaleBenchmarkSpec, ...]:
    pool = (
        tuple(s for s in SCALE_BENCHMARKS if is_implemented(s))
        if implemented_only
        else SCALE_BENCHMARKS
    )
    if not only:
        return pool

    wanted = {item.strip().lower() for item in only.split(",") if item.strip()}
    selected = tuple(
        s for s in SCALE_BENCHMARKS
        if s.slug in wanted or s.name.lower() in wanted
    )
    found = {s.slug for s in selected} | {s.name.lower() for s in selected}
    missing = sorted(wanted - found)
    if missing:
        raise ValueError(f"Unknown scale benchmark(s): {', '.join(missing)}")
    if implemented_only:
        unimpl = [s.name for s in selected if not is_implemented(s)]
        if unimpl:
            raise ValueError(
                f"Requested scale benchmark(s) not yet implemented: {', '.join(unimpl)}"
            )
    return selected
