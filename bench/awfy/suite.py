#!/usr/bin/env python3
"""Declarative registry of the official Are We Fast Yet? (AWFY, 14/14) suite.

Covers all 9 microbenchmarks active in Phase 0-3 and seamlessly plugs in the
5 macrobenchmarks (Json, Havlak, CD, Richards, DeltaBlue) as they unlock in
Phase 4.
"""
from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Tuple


AWFY_DIR = Path(__file__).resolve().parent
HARNESS_MARKER = "=== AWFY HARNESS ==="


@dataclass(frozen=True)
class BenchmarkSpec:
    name: str
    slug: str
    tier: str  # "micro" (9) or "macro" (5)
    inner_param: int
    default_batch: int
    checksum_kind: str  # "int" | "float" | "bool"
    expected_checksum: object
    float_tol: float = 0.0
    phase_unlock: int = 0
    note: str = ""


MICROBENCHMARKS: Tuple[BenchmarkSpec, ...] = (
    BenchmarkSpec(
        name="Mandelbrot",
        slug="mandelbrot",
        tier="micro",
        inner_param=500,
        default_batch=1,
        checksum_kind="int",
        expected_checksum=191,
    ),
    BenchmarkSpec(
        name="NBody",
        slug="nbody",
        tier="micro",
        inner_param=100000,
        default_batch=1,
        checksum_kind="float",
        expected_checksum=-0.16907985939165887,
        float_tol=1e-12,
        note="Talqor v1.7 enumerates 5-body pairs due to pre-Phase-1 Vector[i]=val & List[i] Float64 erasure",
    ),
    BenchmarkSpec(
        name="Sieve",
        slug="sieve",
        tier="micro",
        inner_param=1,
        default_batch=500,
        checksum_kind="int",
        expected_checksum=669,
    ),
    BenchmarkSpec(
        name="Permute",
        slug="permute",
        tier="micro",
        inner_param=1,
        default_batch=100,
        checksum_kind="int",
        expected_checksum=8660,
    ),
    BenchmarkSpec(
        name="Queens",
        slug="queens",
        tier="micro",
        inner_param=1,
        default_batch=160,
        checksum_kind="bool",
        expected_checksum=True,
    ),
    BenchmarkSpec(
        name="Towers",
        slug="towers",
        tier="micro",
        inner_param=1,
        default_batch=50,
        checksum_kind="int",
        expected_checksum=8191,
    ),
    BenchmarkSpec(
        name="Bounce",
        slug="bounce",
        tier="micro",
        inner_param=1,
        default_batch=500,
        checksum_kind="int",
        expected_checksum=1331,
    ),
    BenchmarkSpec(
        name="List",
        slug="list",
        tier="micro",
        inner_param=1,
        default_batch=300,
        checksum_kind="int",
        expected_checksum=10,
    ),
    BenchmarkSpec(
        name="Storage",
        slug="storage",
        tier="micro",
        inner_param=1,
        default_batch=50,
        checksum_kind="int",
        expected_checksum=5461,
    ),
)

MACROBENCHMARKS: Tuple[BenchmarkSpec, ...] = (
    BenchmarkSpec(
        name="Json",
        slug="json",
        tier="macro",
        inner_param=1,
        default_batch=20,
        checksum_kind="int",
        expected_checksum=1,
        phase_unlock=4,
        note="Phase 4 Tier 1: String byte index/slice + enum/match",
    ),
    BenchmarkSpec(
        name="Havlak",
        slug="havlak",
        tier="macro",
        inner_param=1,
        default_batch=5,
        checksum_kind="bool",
        expected_checksum=True,
        phase_unlock=4,
        note="Phase 4 Tier 2: Nested list[list[T]] + object identity + weak/cycle GC",
    ),
    BenchmarkSpec(
        name="CD",
        slug="cd",
        tier="macro",
        inner_param=100,
        default_batch=2,
        checksum_kind="int",
        expected_checksum=4305,
        phase_unlock=4,
        note="Phase 4 Tier 2: Red-black tree + value-semantic struct Vector2D/3D",
    ),
    BenchmarkSpec(
        name="Richards",
        slug="richards",
        tier="macro",
        inner_param=1,
        default_batch=20,
        checksum_kind="bool",
        expected_checksum=True,
        phase_unlock=4,
        note="Phase 4 Tier 3: Typed Closure fields on classes",
    ),
    BenchmarkSpec(
        name="DeltaBlue",
        slug="deltablue",
        tier="macro",
        inner_param=1200,
        default_batch=5,
        checksum_kind="bool",
        expected_checksum=True,
        phase_unlock=4,
        note="Phase 4 Tier 4: Single inheritance + vtable virtual dispatch",
    ),
)

ALL_BENCHMARKS: Tuple[BenchmarkSpec, ...] = MICROBENCHMARKS + MACROBENCHMARKS


def source_path(lang: str, slug: str) -> Path:
    if lang == "cpp":
        return AWFY_DIR / "cpp" / f"{slug}.cpp"
    if lang == "python":
        return AWFY_DIR / "python" / f"{slug}.py"
    if lang == "talqor":
        return AWFY_DIR / "talqor" / f"{slug}.tq"
    raise ValueError(f"Unknown language: {lang}")


def is_implemented(spec: BenchmarkSpec, langs: Tuple[str, ...] = ("cpp", "python", "talqor")) -> bool:
    return all(source_path(lang, spec.slug).is_file() for lang in langs)


def select_suite(tier: str = "micro", only: str = "") -> Tuple[BenchmarkSpec, ...]:
    if tier == "micro":
        pool = MICROBENCHMARKS
    elif tier == "macro":
        pool = MACROBENCHMARKS
    elif tier == "all":
        pool = tuple(b for b in ALL_BENCHMARKS if b.tier == "micro" or is_implemented(b))
    elif tier == "all14":
        pool = ALL_BENCHMARKS
    else:
        raise ValueError(f"Unknown suite tier '{tier}' (expected micro|macro|all|all14)")

    if not only:
        return pool

    wanted = {item.strip().lower() for item in only.split(",") if item.strip()}
    selected = tuple(
        spec for spec in ALL_BENCHMARKS
        if spec.slug in wanted or spec.name.lower() in wanted
    )
    found = {spec.slug for spec in selected} | {spec.name.lower() for spec in selected}
    missing = sorted(wanted - found)
    if missing:
        raise ValueError(f"Unknown benchmark(s): {', '.join(missing)}")
    return selected
