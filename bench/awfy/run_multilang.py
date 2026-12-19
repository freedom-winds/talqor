#!/usr/bin/env python3
"""Standalone multi-language AWFY 14/14, ARC baseline, system-overhead, and
dual-tokenizer orchestrator (`bench/awfy/run_multilang.py`).

Covers:
  - C++17: `cpp_clang_o2`, `cpp_clang_o2_lto`, `cpp_gcc_o2` (upstream `cpp/`)
  - C++17 ARC: `cpp_arc` (`std::shared_ptr` + `std::weak_ptr`, Clang `-O2 -flto`)
  - Rust 1.94.1: `rust_o3` (idiomatic safe Rust)
  - Rust 1.94.1 ARC: `rust_arc` (single-threaded non-atomic `Rc<RefCell<T>>` + `Weak`)
  - Go 1.26.10: `go` (QPC timer on Windows)
  - C# .NET 8.0: `csharp_net8` (framework-dependent Release JIT)
  - Java Temurin JDK 8: `java8` (NEVER uses broken Oracle javapath shim)
  - JavaScript: `js_node` (Node v20 V8) & `js_bun` (Bun 1.4 JSC)
  - Dart 3.10.9: `dart_aot` (`dart compile exe`) / `dart_jit`
  - Python: `cpython` (CPython 3.10.6)
  - Talqor hooks: `talqor_llvm_o2`, `talqor_cranelift_o2` (auto-ready for 4C)

Builds ONLY into `bench/awfy/build_multilang/` (never touches `target/`).
Imports `win_proc`, `suite`, and `tokens` read-only without modifying them.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import platform
import re
import shutil
import statistics
import subprocess
import sys
import time
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Callable, Dict, List, Mapping, Optional, Sequence, Tuple

AWFY_DIR = Path(__file__).resolve().parent
if str(AWFY_DIR) not in sys.path:
    sys.path.insert(0, str(AWFY_DIR))

from suite import ALL_BENCHMARKS, HARNESS_MARKER, BenchmarkSpec, select_suite
try:
    from tokens import (
        geomean,
        strip_c_family_comments,
        strip_python_comments,
        truncate_at_harness,
    )
except ImportError:
    def geomean(values: Sequence[float]) -> float:
        vals = [v for v in values if v > 0.0]
        return math.exp(sum(math.log(v) for v in vals) / len(vals)) if vals else float("nan")

    def truncate_at_harness(raw: str) -> str:
        kept: List[str] = []
        for line in raw.splitlines():
            if HARNESS_MARKER in line:
                break
            kept.append(line)
        return "\n".join(kept)

    def strip_c_family_comments(code: str, *, allow_nested_block: bool = False) -> str:
        return code

    def strip_python_comments(code: str) -> str:
        return code
import win_proc

REPO_ROOT = AWFY_DIR.parent.parent
BUILD_ROOT = AWFY_DIR / "build_multilang"
RESULTS_DIR = AWFY_DIR / "results"

# Verified host toolchain paths (Windows x64)
DEFAULT_CLANG_BIN = Path(r"G:\Programs\LLVM\bin\clang++.exe")
DEFAULT_LLVM_BIN_DIR = Path(r"G:\Programs\LLVM\bin")
DEFAULT_GCC_BIN = REPO_ROOT / "target" / "tools" / "w64devkit" / "w64devkit" / "bin" / "g++.exe"
DEFAULT_VCVARS = Path(
    r"C:\Program Files\Microsoft Visual Studio\2022\Enterprise\VC\Auxiliary\Build\vcvars64.bat"
)
DEFAULT_RUSTC_BIN = Path.home() / ".cargo" / "bin" / "rustc.exe"
DEFAULT_GO_BIN = Path(r"F:\projects\tools\go\bin\go.exe")
DEFAULT_DOTNET_BIN = Path(r"C:\Program Files\dotnet\dotnet.exe")
DEFAULT_JDK8_DIR = Path(r"C:\Program Files\Android\jdk\jdk-8.0.302.8-hotspot\jdk8u302-b08\bin")
DEFAULT_NODE_BIN = Path(r"C:\nvm\nodejs\node.exe")
DEFAULT_BUN_BIN = Path(r"F:\projects\tools\bun-windows-x64\bun.exe")
DEFAULT_DART_BIN = Path(r"G:\Programs\flutter_windows_3.38.10-stable\flutter\bin\dart.bat")
DEFAULT_PYTHON_BIN = Path(r"D:\Python\python3106\python.exe")
DEFAULT_TALQOR_BIN = REPO_ROOT / "target" / "release" / "talqor.exe"

SAMPLE_RE = re.compile(r"^SAMPLE_US=\s*([0-9eE+\-.]+)\s*$")
RESULT_RE = re.compile(r"^RESULT\s+(.*)$")

ALL_LANES: Tuple[str, ...] = (
    "cpp_clang_o2",
    "cpp_clang_o2_lto",
    "cpp_gcc_o2",
    "cpp_arc",
    "rust_o3",
    "rust_arc",
    "go",
    "csharp_net8",
    "java8",
    "js_node",
    "js_bun",
    "dart_aot",
    "dart_jit",
    "cpython",
    "talqor_llvm_o2",
    "talqor_cranelift_o2",
)

EXTERNAL_DEFAULT_LANES: Tuple[str, ...] = (
    "cpp_clang_o2",
    "cpp_clang_o2_lto",
    "cpp_gcc_o2",
    "cpp_arc",
    "rust_o3",
    "rust_arc",
    "go",
    "csharp_net8",
    "java8",
    "js_node",
    "js_bun",
    "dart_aot",
    "cpython",
)

LANE_META: Dict[str, Dict[str, str]] = {
    "cpp_clang_o2": {"label": "C++17 Clang 18 -O2", "paradigm": "AOT Manual", "artifact_kind": "standalone_exe", "lang_key": "cpp"},
    "cpp_clang_o2_lto": {"label": "C++17 Clang 18 -O2 -flto", "paradigm": "AOT Manual", "artifact_kind": "standalone_exe", "lang_key": "cpp"},
    "cpp_gcc_o2": {"label": "C++17 GCC 16 -O2", "paradigm": "AOT Manual", "artifact_kind": "standalone_exe", "lang_key": "cpp"},
    "cpp_arc": {"label": "C++17 ARC (shared_ptr+weak)", "paradigm": "AOT ARC (atomic)", "artifact_kind": "standalone_exe", "lang_key": "cpp_arc"},
    "rust_o3": {"label": "Rust 1.94 -O3 (safe)", "paradigm": "AOT Ownership", "artifact_kind": "standalone_exe", "lang_key": "rust"},
    "rust_arc": {"label": "Rust 1.94 ARC (Rc<RefCell>+Weak)", "paradigm": "AOT ARC (non-atomic)", "artifact_kind": "standalone_exe", "lang_key": "rust_arc"},
    "go": {"label": "Go 1.26.10", "paradigm": "AOT Tracing GC", "artifact_kind": "standalone_exe", "lang_key": "go"},
    "csharp_net8": {"label": "C# .NET 8.0 JIT", "paradigm": "Managed JIT + GC", "artifact_kind": "framework_dll", "lang_key": "csharp"},
    "java8": {"label": "Java Temurin JDK 8", "paradigm": "Managed JIT + GC", "artifact_kind": "jvm_classes", "lang_key": "java"},
    "js_node": {"label": "JS Node v20 (V8)", "paradigm": "Dynamic JIT + GC", "artifact_kind": "script", "lang_key": "js"},
    "js_bun": {"label": "JS Bun 1.4 (JSC)", "paradigm": "Dynamic JIT + GC", "artifact_kind": "script", "lang_key": "js"},
    "dart_aot": {"label": "Dart 3.10.9 AOT", "paradigm": "AOT Tracing GC", "artifact_kind": "standalone_exe", "lang_key": "dart"},
    "dart_jit": {"label": "Dart 3.10.9 JIT", "paradigm": "JIT Tracing GC", "artifact_kind": "script", "lang_key": "dart"},
    "cpython": {"label": "CPython 3.10.6", "paradigm": "Interpreter + RC/GC", "artifact_kind": "script", "lang_key": "python"},
    "talqor_llvm_o2": {"label": "Talqor LLVM -O2 (SSCC)", "paradigm": "AOT ARC + SSCC", "artifact_kind": "standalone_exe", "lang_key": "talqor"},
    "talqor_cranelift_o2": {"label": "Talqor Cranelift -O2", "paradigm": "AOT ARC + SSCC", "artifact_kind": "standalone_exe", "lang_key": "talqor"},
}

LANE_BUILD_DIR: Dict[str, str] = {
    "cpp_clang_o2": "cpp_clang_o2",
    "cpp_clang_o2_lto": "cpp_clang_o2_lto",
    "cpp_gcc_o2": "cpp_gcc_o2",
    "cpp_arc": "cpp_arc",
    "rust_o3": "rust",
    "rust_arc": "rust_arc",
    "go": "go",
    "csharp_net8": "csharp",
    "java8": "java",
    "js_node": "js_node",
    "js_bun": "js_bun",
    "dart_aot": "dart",
    "dart_jit": "dart_jit",
    "cpython": "cpython",
    "talqor_llvm_o2": "talqor_llvm_o2",
    "talqor_cranelift_o2": "talqor_cranelift_o2",
}

JAVA_CLASS_MAP: Dict[str, str] = {
    "idle": "Idle",
    "mandelbrot": "Mandelbrot",
    "nbody": "NBody",
    "sieve": "Sieve",
    "permute": "Permute",
    "queens": "Queens",
    "towers": "Towers",
    "bounce": "Bounce",
    "list": "ListBench",
    "storage": "Storage",
    "json": "Json",
    "havlak": "Havlak",
    "cd": "CD",
    "richards": "Richards",
    "deltablue": "DeltaBlue",
}

# Language source lookup & Json static-payload regexes for symmetric core token counting.
_JSON_PAYLOAD_PATTERNS: Dict[str, re.Pattern[str]] = {
    "python": re.compile(r"(_RAP_BENCHMARK_MINIFIED\s*=\s*)'((?:\\.|[^'\\])*)'"),
    "talqor": re.compile(r'(RAP_BENCHMARK_MINIFIED\s*=\s*)"((?:\\.|[^"\\])*)"'),
    "cpp": re.compile(r'(kRapBenchmarkMinified\s*=\s*)R"([^\s()\\]{0,16})\(([\s\S]*?)\)\2"'),
    "cpp_arc": re.compile(r'(kRapBenchmarkMinified\s*=\s*)R"([^\s()\\]{0,16})\(([\s\S]*?)\)\2"'),
    "rust": re.compile(r'(RAP_BENCHMARK_MINIFIED\s*:\s*&str\s*=\s*)r(#*)"([\s\S]*?)"\2'),
    "rust_arc": re.compile(r'(RAP_BENCHMARK_MINIFIED\s*:\s*&str\s*=\s*)r(#*)"([\s\S]*?)"\2'),
    "go": re.compile(r'(rapBenchmarkMinified\s*=\s*)`([\s\S]*?)`'),
    "csharp": re.compile(r'(RapBenchmarkMinified\s*=\s*)"""([\s\S]*?)"""'),
    "java": re.compile(r'(RAP_BENCHMARK_MINIFIED\s*=\s*)"((?:\\.|[^"\\])*)"'),
    "js": re.compile(r"(RAP_BENCHMARK_MINIFIED\s*=\s*)'((?:\\.|[^'\\])*)'"),
    "dart": re.compile(r"(rapBenchmarkMinified\s*=\s*)r'''([\s\S]*?)'''"),
}


@dataclass(frozen=True)
class BuildInfo:
    lane: str
    slug: str
    run_cmd_prefix: Tuple[str, ...]
    cwd: Path
    artifact_path: Optional[Path]
    binary_bytes: int
    cold_build_sec: float
    build_peak_job_mem_bytes: Optional[int]
    build_peak_rss_bytes: Optional[int]


def _resolve_existing(candidates: Sequence[Path], label: str) -> Optional[Path]:
    for c in candidates:
        if c.is_file():
            return c.resolve()
    return None


def _capture_msvc_llvm_env() -> Dict[str, str]:
    env = dict(os.environ)
    has_msvc_env = any(k.upper() == "LIB" and "MSVC" in env[k] for k in env)
    if platform.system() == "Windows" and not has_msvc_env and DEFAULT_VCVARS.is_file():
        proc = subprocess.run(
            f'call "{DEFAULT_VCVARS}" >nul && set',
            shell=True,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=180,
        )
        if proc.returncode == 0:
            captured: Dict[str, str] = {}
            for line in proc.stdout.splitlines():
                if "=" in line:
                    k, v = line.split("=", 1)
                    if k:
                        captured[k] = v
            if captured:
                env = captured
    if DEFAULT_LLVM_BIN_DIR.is_dir():
        pk = next((k for k in env if k.upper() == "PATH"), "PATH")
        env[pk] = f"{DEFAULT_LLVM_BIN_DIR}{os.pathsep}{env.get(pk, '')}"
    return env


def _gcc_env() -> Dict[str, str]:
    env = dict(os.environ)
    gcc_bin_dir = DEFAULT_GCC_BIN.parent
    if gcc_bin_dir.is_dir():
        pk = next((k for k in env if k.upper() == "PATH"), "PATH")
        env[pk] = f"{gcc_bin_dir}{os.pathsep}{env.get(pk, '')}"
    return env


def _query_version(cmd: Sequence[str], env: Optional[Mapping[str, str]] = None) -> str:
    try:
        proc = subprocess.run(
            list(cmd),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=dict(env) if env is not None else None,
            timeout=20,
        )
        for line in (proc.stdout + "\n" + proc.stderr).splitlines():
            if line.strip():
                return line.strip()
    except Exception as exc:
        return f"unavailable ({exc})"
    return "unknown"


def _find_cs_source(slug: str) -> Optional[Path]:
    base = AWFY_DIR / "csharp" / "Benchmarks"
    if not base.is_dir():
        base = AWFY_DIR / "csharp"
    for p in base.glob("*.cs"):
        if p.stem.lower() == slug.lower():
            return p
    return None


def _find_java_source(slug: str) -> Optional[Path]:
    cls = JAVA_CLASS_MAP.get(slug)
    src_dir = AWFY_DIR / "java" / "src" / "awfy"
    if cls and (src_dir / f"{cls}.java").is_file():
        return src_dir / f"{cls}.java"
    if (src_dir / f"{slug}.java").is_file():
        return src_dir / f"{slug}.java"
    for p in src_dir.glob("*.java") if src_dir.is_dir() else ():
        if p.stem.lower() in (slug.lower(), f"{slug}bench"):
            return p
    return None


def _source_path_for_lang(lang_key: str, slug: str) -> Optional[Path]:
    if lang_key == "cpp":
        p = AWFY_DIR / "cpp" / f"{slug}.cpp"
        return p if p.is_file() else None
    if lang_key == "cpp_arc":
        p = AWFY_DIR / "cpp_arc" / f"{slug}.cpp"
        return p if p.is_file() else None
    if lang_key == "rust":
        p = AWFY_DIR / "rust" / f"{slug}.rs"
        return p if p.is_file() else None
    if lang_key == "rust_arc":
        p = AWFY_DIR / "rust_arc" / f"{slug}.rs"
        return p if p.is_file() else None
    if lang_key == "go":
        p = AWFY_DIR / "go" / "cmd" / slug / "main.go"
        return p if p.is_file() else None
    if lang_key == "csharp":
        return _find_cs_source(slug)
    if lang_key == "java":
        return _find_java_source(slug)
    if lang_key == "js":
        p = AWFY_DIR / "js" / f"{slug}.js"
        return p if p.is_file() else None
    if lang_key == "dart":
        p = AWFY_DIR / "dart" / "bin" / f"{slug}.dart"
        return p if p.is_file() else None
    if lang_key == "python":
        p = AWFY_DIR / "python" / f"{slug}.py"
        return p if p.is_file() else None
    if lang_key == "talqor":
        p = AWFY_DIR / "talqor" / f"{slug}.tq"
        return p if p.is_file() else None
    return None


def _build_lane_targets(
    lane: str,
    slugs: Sequence[str],
    *,
    msvc_env: Dict[str, str],
    gcc_env: Dict[str, str],
    cold_build: bool,
    timeout_sec: float,
    talqor_extra_flags: Sequence[str],
) -> Tuple[Dict[str, BuildInfo], Optional[str]]:
    """Build or prepare all requested `slugs` for one lane.

    Returns `(slug_to_buildinfo, error_or_none)`.
    """
    infos: Dict[str, BuildInfo] = {}
    out_dir = BUILD_ROOT / LANE_BUILD_DIR.get(lane, lane)
    out_dir.mkdir(parents=True, exist_ok=True)

    # Batch-compiled languages (build once for the whole suite)
    if lane == "csharp_net8":
        if not DEFAULT_DOTNET_BIN.is_file():
            return {}, f"dotnet not found at {DEFAULT_DOTNET_BIN}"
        cs_dir = AWFY_DIR / "csharp"
        proj = cs_dir / "Awfy.csproj"
        if not proj.is_file():
            return {}, f"C# project not found at {proj}"
        exe = out_dir / "Awfy.exe"
        dll = out_dir / "Awfy.dll"
        elapsed = 0.0
        peak_job: Optional[int] = None
        peak_rss: Optional[int] = None
        if cold_build or (not exe.is_file() and not dll.is_file()):
            if cold_build:
                for item in out_dir.iterdir():
                    if item.is_file():
                        try:
                            item.unlink()
                        except OSError:
                            pass
            cmd = [str(DEFAULT_DOTNET_BIN), "build", str(proj), "-c", "Release", "--no-restore", "-m:1", "/nodeReuse:false", "-o", str(out_dir)]
            try:
                res = win_proc.run_process(cmd, cwd=cs_dir, env=os.environ, timeout_sec=timeout_sec, label="C# build", measure_job_rss=True)
            except RuntimeError:
                cmd_restore = [str(DEFAULT_DOTNET_BIN), "build", str(proj), "-c", "Release", "-m:1", "/nodeReuse:false", "-o", str(out_dir)]
                res = win_proc.run_process(cmd_restore, cwd=cs_dir, env=os.environ, timeout_sec=timeout_sec, label="C# build (restore)", measure_job_rss=True)
            elapsed = res.elapsed_sec
            peak_job = res.peak_job_mem_bytes
            peak_rss = res.peak_rss_bytes
        if exe.is_file():
            art = exe
            prefix_fn = lambda s: (str(exe), s)
        elif dll.is_file():
            art = dll
            prefix_fn = lambda s: (str(DEFAULT_DOTNET_BIN), str(dll), s)
        else:
            return {}, f"C# build output Awfy.exe/Awfy.dll missing in {out_dir}"
        size_b = dll.stat().st_size if dll.is_file() else art.stat().st_size
        for s in slugs:
            infos[s] = BuildInfo(
                lane=lane, slug=s, run_cmd_prefix=prefix_fn(s), cwd=cs_dir,
                artifact_path=art, binary_bytes=size_b,
                cold_build_sec=elapsed,
                build_peak_job_mem_bytes=peak_job,
                build_peak_rss_bytes=peak_rss,
            )
        return infos, None

    if lane == "java8":
        javac = DEFAULT_JDK8_DIR / "javac.exe"
        java = DEFAULT_JDK8_DIR / "java.exe"
        if not javac.is_file() or not java.is_file():
            return {}, f"Temurin JDK 8 not found at {DEFAULT_JDK8_DIR}"
        java_dir = AWFY_DIR / "java"
        src_files = sorted((java_dir / "src" / "awfy").glob("*.java"))
        if not src_files:
            return {}, f"No Java sources under {java_dir / 'src' / 'awfy'}"
        elapsed = 0.0
        peak_job = None
        peak_rss = None
        has_classes = (out_dir / "awfy" / "Json.class").is_file() and (out_dir / "awfy" / "Idle.class").is_file()
        if cold_build or not has_classes:
            if cold_build:
                shutil.rmtree(out_dir, ignore_errors=True)
                out_dir.mkdir(parents=True, exist_ok=True)
            cmd = [str(javac), "-encoding", "UTF-8", "-d", str(out_dir), *[str(p) for p in src_files]]
            res = win_proc.run_process(cmd, cwd=java_dir, env=os.environ, timeout_sec=timeout_sec, label="Java 8 build", measure_job_rss=True)
            elapsed = res.elapsed_sec
            peak_job = res.peak_job_mem_bytes
            peak_rss = res.peak_rss_bytes
        total_cls_bytes = sum(p.stat().st_size for p in out_dir.rglob("*.class"))
        for s in slugs:
            cls = JAVA_CLASS_MAP.get(s)
            if not cls or not (out_dir / "awfy" / f"{cls}.class").is_file():
                hits = [p.stem for p in (out_dir / "awfy").glob("*.class") if p.stem.lower() in (s.lower(), f"{s}bench")]
                if not hits:
                    return {}, f"Java class for '{s}' not found in {out_dir / 'awfy'}"
                cls = hits[0]
            cls_file = out_dir / "awfy" / f"{cls}.class"
            infos[s] = BuildInfo(
                lane=lane, slug=s,
                run_cmd_prefix=(str(java), "-cp", str(out_dir), f"awfy.{cls}"),
                cwd=java_dir, artifact_path=cls_file, binary_bytes=total_cls_bytes,
                cold_build_sec=elapsed,
                build_peak_job_mem_bytes=peak_job,
                build_peak_rss_bytes=peak_rss,
            )
        return infos, None

    # Per-benchmark build/interpret languages
    for s in slugs:
        if lane in ("cpp_clang_o2", "cpp_clang_o2_lto", "cpp_arc"):
            if not DEFAULT_CLANG_BIN.is_file():
                return {}, f"clang++ not found at {DEFAULT_CLANG_BIN}"
            src_dir = AWFY_DIR / ("cpp_arc" if lane == "cpp_arc" else "cpp")
            src = (AWFY_DIR / "cpp_arc" / "idle.cpp") if s == "idle" else (src_dir / f"{s}.cpp")
            if not src.is_file():
                return {}, f"Missing source: {src}"
            exe = out_dir / f"{s}.exe"
            elapsed, pj, pr = 0.0, None, None
            if cold_build or not exe.is_file():
                if cold_build and exe.is_file():
                    exe.unlink()
                flags = ["-O2", "-std=c++17"]
                if lane in ("cpp_clang_o2_lto", "cpp_arc"):
                    flags.extend(["-flto", "-fuse-ld=lld"])
                cmd = [str(DEFAULT_CLANG_BIN), *flags, f"-I{src_dir}", str(src), "-o", str(exe)]
                res = win_proc.run_process(cmd, cwd=src_dir, env=msvc_env, timeout_sec=timeout_sec, label=f"{lane} build {s}", measure_job_rss=True)
                elapsed, pj, pr = res.elapsed_sec, res.peak_job_mem_bytes, res.peak_rss_bytes
            infos[s] = BuildInfo(
                lane=lane, slug=s, run_cmd_prefix=(str(exe),), cwd=src_dir,
                artifact_path=exe, binary_bytes=exe.stat().st_size if exe.is_file() else 0,
                cold_build_sec=elapsed, build_peak_job_mem_bytes=pj, build_peak_rss_bytes=pr,
            )

        elif lane == "cpp_gcc_o2":
            if not DEFAULT_GCC_BIN.is_file():
                return {}, f"g++ not found at {DEFAULT_GCC_BIN}"
            src_dir = AWFY_DIR / "cpp"
            src = (AWFY_DIR / "cpp_arc" / "idle.cpp") if s == "idle" else (src_dir / f"{s}.cpp")
            if not src.is_file():
                return {}, f"Missing source: {src}"
            exe = out_dir / f"{s}.exe"
            elapsed, pj, pr = 0.0, None, None
            if cold_build or not exe.is_file():
                if cold_build and exe.is_file():
                    exe.unlink()
                cmd = [str(DEFAULT_GCC_BIN), "-O2", "-std=c++17", f"-I{src_dir}", str(src), "-o", str(exe)]
                res = win_proc.run_process(cmd, cwd=src_dir, env=gcc_env, timeout_sec=timeout_sec, label=f"{lane} build {s}", measure_job_rss=True)
                elapsed, pj, pr = res.elapsed_sec, res.peak_job_mem_bytes, res.peak_rss_bytes
            infos[s] = BuildInfo(
                lane=lane, slug=s, run_cmd_prefix=(str(exe),), cwd=src_dir,
                artifact_path=exe, binary_bytes=exe.stat().st_size if exe.is_file() else 0,
                cold_build_sec=elapsed, build_peak_job_mem_bytes=pj, build_peak_rss_bytes=pr,
            )

        elif lane in ("rust_o3", "rust_arc"):
            if not DEFAULT_RUSTC_BIN.is_file():
                return {}, f"rustc not found at {DEFAULT_RUSTC_BIN}"
            src_dir = AWFY_DIR / ("rust_arc" if lane == "rust_arc" else "rust")
            src = src_dir / f"{s}.rs"
            if not src.is_file():
                return {}, f"Missing source: {src}"
            exe = out_dir / f"{s}.exe"
            elapsed, pj, pr = 0.0, None, None
            if cold_build or not exe.is_file():
                if cold_build and exe.is_file():
                    exe.unlink()
                cmd = [str(DEFAULT_RUSTC_BIN), "--edition=2021", "-C", "opt-level=3", str(src), "-o", str(exe)]
                res = win_proc.run_process(cmd, cwd=src_dir, env=msvc_env, timeout_sec=timeout_sec, label=f"{lane} build {s}", measure_job_rss=True)
                elapsed, pj, pr = res.elapsed_sec, res.peak_job_mem_bytes, res.peak_rss_bytes
            infos[s] = BuildInfo(
                lane=lane, slug=s, run_cmd_prefix=(str(exe),), cwd=src_dir,
                artifact_path=exe, binary_bytes=exe.stat().st_size if exe.is_file() else 0,
                cold_build_sec=elapsed, build_peak_job_mem_bytes=pj, build_peak_rss_bytes=pr,
            )

        elif lane == "go":
            if not DEFAULT_GO_BIN.is_file():
                return {}, f"go not found at {DEFAULT_GO_BIN}"
            go_dir = AWFY_DIR / "go"
            pkg = f"./cmd/{s}"
            if not (go_dir / "cmd" / s / "main.go").is_file():
                return {}, f"Missing Go entrypoint: {go_dir / 'cmd' / s / 'main.go'}"
            exe = out_dir / f"{s}.exe"
            elapsed, pj, pr = 0.0, None, None
            if cold_build or not exe.is_file():
                if cold_build and exe.is_file():
                    exe.unlink()
                cmd = [str(DEFAULT_GO_BIN), "build", "-p", "1", "-o", str(exe), pkg]
                res = win_proc.run_process(cmd, cwd=go_dir, env=os.environ, timeout_sec=timeout_sec, label=f"go build {s}", measure_job_rss=True)
                elapsed, pj, pr = res.elapsed_sec, res.peak_job_mem_bytes, res.peak_rss_bytes
            infos[s] = BuildInfo(
                lane=lane, slug=s, run_cmd_prefix=(str(exe),), cwd=go_dir,
                artifact_path=exe, binary_bytes=exe.stat().st_size if exe.is_file() else 0,
                cold_build_sec=elapsed, build_peak_job_mem_bytes=pj, build_peak_rss_bytes=pr,
            )

        elif lane in ("js_node", "js_bun"):
            rt = DEFAULT_NODE_BIN if lane == "js_node" else DEFAULT_BUN_BIN
            if not rt.is_file():
                return {}, f"JS runtime not found at {rt}"
            js_dir = AWFY_DIR / "js"
            src = js_dir / f"{s}.js"
            if not src.is_file():
                return {}, f"Missing JS source: {src}"
            infos[s] = BuildInfo(
                lane=lane, slug=s, run_cmd_prefix=(str(rt), str(src)), cwd=js_dir,
                artifact_path=src, binary_bytes=src.stat().st_size,
                cold_build_sec=0.0, build_peak_job_mem_bytes=None, build_peak_rss_bytes=None,
            )

        elif lane == "dart_aot":
            if not DEFAULT_DART_BIN.is_file():
                return {}, f"dart not found at {DEFAULT_DART_BIN}"
            dart_dir = AWFY_DIR / "dart"
            src = dart_dir / "bin" / f"{s}.dart"
            if not src.is_file():
                return {}, f"Missing Dart source: {src}"
            exe = out_dir / f"{s}.exe"
            elapsed, pj, pr = 0.0, None, None
            if cold_build or not exe.is_file():
                if cold_build and exe.is_file():
                    exe.unlink()
                cmd = [str(DEFAULT_DART_BIN), "compile", "exe", str(src), "-o", str(exe)]
                res = win_proc.run_process(cmd, cwd=dart_dir, env=os.environ, timeout_sec=timeout_sec, label=f"dart_aot build {s}", measure_job_rss=True)
                elapsed, pj, pr = res.elapsed_sec, res.peak_job_mem_bytes, res.peak_rss_bytes
            infos[s] = BuildInfo(
                lane=lane, slug=s, run_cmd_prefix=(str(exe),), cwd=dart_dir,
                artifact_path=exe, binary_bytes=exe.stat().st_size if exe.is_file() else 0,
                cold_build_sec=elapsed, build_peak_job_mem_bytes=pj, build_peak_rss_bytes=pr,
            )

        elif lane == "dart_jit":
            if not DEFAULT_DART_BIN.is_file():
                return {}, f"dart not found at {DEFAULT_DART_BIN}"
            dart_dir = AWFY_DIR / "dart"
            src = dart_dir / "bin" / f"{s}.dart"
            if not src.is_file():
                return {}, f"Missing Dart source: {src}"
            infos[s] = BuildInfo(
                lane=lane, slug=s, run_cmd_prefix=(str(DEFAULT_DART_BIN), str(src)), cwd=dart_dir,
                artifact_path=src, binary_bytes=src.stat().st_size,
                cold_build_sec=0.0, build_peak_job_mem_bytes=None, build_peak_rss_bytes=None,
            )

        elif lane == "cpython":
            if not DEFAULT_PYTHON_BIN.is_file():
                return {}, f"CPython not found at {DEFAULT_PYTHON_BIN}"
            py_dir = AWFY_DIR / "python"
            if s == "idle":
                infos[s] = BuildInfo(
                    lane=lane, slug=s,
                    run_cmd_prefix=(str(DEFAULT_PYTHON_BIN), "-c", "print('IDLE_OK')"),
                    cwd=py_dir, artifact_path=None, binary_bytes=0,
                    cold_build_sec=0.0, build_peak_job_mem_bytes=None, build_peak_rss_bytes=None,
                )
            else:
                src = py_dir / f"{s}.py"
                infos[s] = BuildInfo(
                    lane=lane, slug=s, run_cmd_prefix=(str(DEFAULT_PYTHON_BIN), str(src)),
                    cwd=py_dir, artifact_path=src, binary_bytes=src.stat().st_size,
                    cold_build_sec=0.0, build_peak_job_mem_bytes=None, build_peak_rss_bytes=None,
                )

        elif lane in ("talqor_llvm_o2", "talqor_cranelift_o2"):
            if not DEFAULT_TALQOR_BIN.is_file():
                return {}, f"Talqor binary not found at {DEFAULT_TALQOR_BIN}"
            tq_dir = AWFY_DIR / "talqor"
            if s == "idle":
                idle_tq = out_dir / "idle.tq"
                idle_tq.write_text('print("IDLE_OK")\n', encoding="utf-8", newline="\n")
                src = idle_tq
            else:
                src = tq_dir / f"{s}.tq"
            if not src.is_file():
                return {}, f"Missing Talqor source: {src}"
            stem = out_dir / s
            exe = out_dir / f"{s}.exe"
            elapsed, pj, pr = 0.0, None, None
            if cold_build or not exe.is_file():
                if cold_build and exe.is_file():
                    exe.unlink()
                backend = "llvm" if lane == "talqor_llvm_o2" else "cranelift"
                cmd = [str(DEFAULT_TALQOR_BIN), "build", str(src), "-O2", f"--backend={backend}", *talqor_extra_flags, "-o", str(stem)]
                if backend == "llvm":
                    cmd.insert(5, "--llvm-opt=O2")
                try:
                    res = win_proc.run_process(cmd, cwd=tq_dir, env=msvc_env, timeout_sec=timeout_sec, label=f"{lane} build {s}", measure_job_rss=True)
                except RuntimeError as exc:
                    return {}, f"{lane} build failed on '{s}' (expected before 4A-4C merge): {exc}"
                elapsed, pj, pr = res.elapsed_sec, res.peak_job_mem_bytes, res.peak_rss_bytes
            infos[s] = BuildInfo(
                lane=lane, slug=s, run_cmd_prefix=(str(exe),), cwd=tq_dir,
                artifact_path=exe, binary_bytes=exe.stat().st_size if exe.is_file() else 0,
                cold_build_sec=elapsed, build_peak_job_mem_bytes=pj, build_peak_rss_bytes=pr,
            )
        else:
            return {}, f"Unknown lane: {lane}"

    return infos, None


def _parse_samples(
    stdout: str,
    expected: int,
    label: str,
    *,
    expected_inner: Optional[int] = None,
) -> List[float]:
    samples: List[float] = []
    verified = False
    reported_inner: Optional[str] = None
    for raw in stdout.splitlines():
        line = raw.strip()
        m_s = SAMPLE_RE.match(line)
        if m_s:
            samples.append(float(m_s.group(1)))
            continue
        m_r = RESULT_RE.match(line)
        if m_r:
            parts = m_r.group(1).split()
            fields = dict(kv.split("=", 1) for kv in parts if "=" in kv)
            reported_inner = fields.get("inner")
            if reported_inner is None and len(parts) >= 3 and "=" not in parts[2]:
                reported_inner = parts[2]
            if fields.get("verified") == "true":
                verified = True
    if not verified:
        raise RuntimeError(f"{label} did not report verified=true:\n{stdout}")
    if expected_inner is not None and reported_inner != str(expected_inner):
        raise RuntimeError(
            f"{label} reported inner={reported_inner!r}, expected {expected_inner!r}:\n{stdout}"
        )
    if len(samples) != expected:
        raise RuntimeError(f"{label} emitted {len(samples)} samples, expected {expected}:\n{stdout}")
    return samples


def _runtime_env_for_lane(lane: str, msvc_env: Dict[str, str], gcc_env: Dict[str, str]) -> Dict[str, str]:
    if lane == "cpp_gcc_o2":
        return gcc_env
    if lane == "cpython":
        env = dict(os.environ)
        env["PYTHONPATH"] = str(AWFY_DIR / "python")
        return env
    if lane in ("cpp_clang_o2", "cpp_clang_o2_lto", "cpp_arc", "talqor_llvm_o2", "talqor_cranelift_o2"):
        return msvc_env
    return dict(os.environ)


def _strip_comments_for_lang(lang_key: str, code: str) -> str:
    body = truncate_at_harness(code)
    if lang_key == "python":
        return strip_python_comments(body)
    if lang_key in ("talqor", "rust", "rust_arc"):
        return strip_c_family_comments(body, allow_nested_block=True)
    return strip_c_family_comments(body, allow_nested_block=False)


def _unescape_basic(s: str) -> str:
    out: List[str] = []
    i = 0
    simple = {"n": "\n", "r": "\r", "t": "\t", "b": "\b", "f": "\f", '"': '"', "'": "'", "\\": "\\", "/": "/"}
    while i < len(s):
        if s[i] == "\\" and i + 1 < len(s) and s[i + 1] in simple:
            out.append(simple[s[i + 1]])
            i += 2
        else:
            out.append(s[i])
            i += 1
    return "".join(out)


def _strip_json_payload(lang_key: str, text: str) -> Tuple[str, int, str]:
    pat = _JSON_PAYLOAD_PATTERNS.get(lang_key)
    if pat is None:
        return text, 0, ""
    m = pat.search(text)
    if m is None:
        return text, 0, ""
    if lang_key in ("cpp", "cpp_arc", "rust", "rust_arc"):
        raw_body = m.group(3)
        decoded = raw_body
    elif lang_key in ("python", "java", "js", "talqor"):
        raw_body = m.group(2)
        decoded = _unescape_basic(raw_body)
    else:
        raw_body = m.group(2)
        decoded = raw_body
    payload_bytes = decoded.encode("utf-8")
    stripped = text[: m.start()] + m.group(1) + '""' + text[m.end() :]
    return stripped, len(payload_bytes), hashlib.sha256(payload_bytes).hexdigest()


def compute_multilang_tokens(
    specs: Sequence[BenchmarkSpec],
    lang_keys: Sequence[str],
) -> Dict[str, object]:
    """Compute dual-tokenizer (o200k_base & cl100k_base) core & raw tokens.

    Explicitly marked as an auxiliary metric only (never a primary research claim).
    """
    try:
        import tiktoken
    except ImportError as exc:
        return {"available": False, "error": f"tiktoken unavailable: {exc}"}

    enc_o200k = tiktoken.get_encoding("o200k_base")
    enc_cl100k = tiktoken.get_encoding("cl100k_base")

    unique_langs: List[str] = []
    for lk in lang_keys:
        if lk not in unique_langs:
            unique_langs.append(lk)

    totals: Dict[str, Dict[str, int]] = {
        lk: {"core_o200k": 0, "core_cl100k": 0, "raw_o200k": 0, "raw_cl100k": 0, "core_loc": 0}
        for lk in unique_langs
    }
    json_details: Dict[str, Dict[str, object]] = {}
    per_bench: List[Dict[str, object]] = []

    for spec in specs:
        entry: Dict[str, Dict[str, object]] = {}
        for lk in unique_langs:
            path = _source_path_for_lang(lk, spec.slug)
            if path is None:
                continue
            raw_text = path.read_text(encoding="utf-8")
            uncommented = _strip_comments_for_lang(lk, raw_text)
            raw_clean = "\n".join(line.rstrip() for line in uncommented.splitlines() if line.strip())
            stripped_text, payload_bytes, payload_sha = _strip_json_payload(lk, uncommented) if spec.slug == "json" else (uncommented, 0, "")
            core_clean = "\n".join(line.rstrip() for line in stripped_text.splitlines() if line.strip())
            c_o = len(enc_o200k.encode(core_clean))
            c_c = len(enc_cl100k.encode(core_clean))
            r_o = len(enc_o200k.encode(raw_clean))
            r_c = len(enc_cl100k.encode(raw_clean))
            loc = len(core_clean.splitlines()) if core_clean else 0
            totals[lk]["core_o200k"] += c_o
            totals[lk]["core_cl100k"] += c_c
            totals[lk]["raw_o200k"] += r_o
            totals[lk]["raw_cl100k"] += r_c
            totals[lk]["core_loc"] += loc
            item: Dict[str, object] = {
                "file": str(path.relative_to(AWFY_DIR)).replace("\\", "/"),
                "core_o200k": c_o,
                "core_cl100k": c_c,
                "raw_o200k": r_o,
                "raw_cl100k": r_c,
                "core_loc": loc,
            }
            if spec.slug == "json":
                item["payload_bytes"] = payload_bytes
                item["payload_sha256"] = payload_sha
                json_details[lk] = item
            entry[lk] = item
        per_bench.append({"benchmark": spec.name, "slug": spec.slug, "tier": spec.tier, "languages": entry})

    cpp_core = max(1, totals.get("cpp", {}).get("core_o200k", 0))
    cpp_raw = max(1, totals.get("cpp", {}).get("raw_o200k", 0))
    for lk, t in totals.items():
        if "cpp" in totals:
            t["core_o200k_vs_cpp"] = round(t["core_o200k"] / cpp_core, 4)
            t["raw_o200k_vs_cpp"] = round(t["raw_o200k"] / cpp_raw, 4)

    return {
        "available": True,
        "token_metric_role": "auxiliary",
        "disclaimer": (
            "Cross-language token ranking is an auxiliary conciseness metric only; "
            "not a primary academic claim of the SSCC paper. Both core (stripping the "
            "25,820 B Json fixture symmetrically) and raw counts are reported."
        ),
        "tokenizers": ["o200k_base", "cl100k_base"],
        "totals": totals,
        "json_dual_accounting": json_details,
        "benchmarks": per_bench,
    }


def _resolve_profiles(profile_arg: str, max_sibling_util: float) -> List[win_proc.CpuSelection]:
    if sys.platform != "win32" or profile_arg == "none":
        return [win_proc.select_core_for_profile("none", max_sibling_util_pct=max_sibling_util)]
    if profile_arg == "both":
        return [
            win_proc.select_core_for_profile("p_core", max_sibling_util_pct=max_sibling_util),
            win_proc.select_core_for_profile("e_core", max_sibling_util_pct=max_sibling_util),
        ]
    return [win_proc.select_core_for_profile(profile_arg, max_sibling_util_pct=max_sibling_util)]


def _render_markdown(report: Dict[str, object]) -> str:
    lines: List[str] = [
        "# Multi-Language AWFY 14/14, Same-Paradigm ARC & System Overhead Report",
        "",
        f"- **Generated (UTC)**: `{report['generated_utc']}`",
        f"- **Suite**: `{report['suite']}` ({report['benchmark_count']} benchmarks)",
        f"- **Mode**: `{'verify-only' if report['verify_only'] else 'timed'}`",
        "",
        "## 1. Active Runtimes & Verification Status",
        "",
        "| Lane | Label | Paradigm | Artifact Kind | Verified | Status / Note |",
        "|---|---|---|---|---|---|",
    ]
    for lane, st in report["lanes"].items():
        meta = LANE_META[lane]
        note = st.get("error") or f"{st.get('verified_count', 0)}/{report['benchmark_count']} OK"
        lines.append(
            f"| `{lane}` | {meta['label']} | {meta['paradigm']} | `{meta['artifact_kind']}` | "
            f"{'YES' if st['verified_all'] else 'NO'} | {note} |"
        )

    for prof_name, prof_data in report.get("profiles", {}).items():
        cpu = prof_data["cpu_selection"]
        lines.extend([
            "",
            f"## 2. Execution Time — Profile `{prof_name}` (CPU={cpu.get('cpu_index')}, "
            f"mask={cpu.get('mask_hex')}, sib_util={cpu.get('sibling_util_pct')}%, "
            f"sib_idle_ok={cpu.get('sibling_idle_ok')})",
            "",
        ])
        active_lanes = list(prof_data["active_lanes"])
        header = "| Benchmark | " + " | ".join(f"`{l}` (us)" for l in active_lanes) + " |"
        sep = "|---|" + "|".join("---:" for _ in active_lanes) + "|"
        lines.extend([header, sep])
        for row in prof_data["rows"]:
            vals = [f"{row['medians_us'][l]:,.1f}" if l in row["medians_us"] else "—" for l in active_lanes]
            lines.append(f"| {row['benchmark']} | " + " | ".join(vals) + " |")
        gm_clang = prof_data.get("geomean_vs_cpp_clang_o2", {})
        gm_py = prof_data.get("geomean_speedup_vs_cpython", {})
        if gm_clang:
            vals = [f"**{gm_clang[l]:.2f}x**" if l in gm_clang else "—" for l in active_lanes]
            lines.append("| **Geomean vs Clang -O2** | " + " | ".join(vals) + " |")
        if gm_py:
            vals = [f"{gm_py[l]:.1f}x" if l in gm_py else "—" for l in active_lanes]
            lines.append("| **Speedup vs CPython** | " + " | ".join(vals) + " |")

    overhead = report.get("system_overhead", {})
    if overhead:
        lines.extend([
            "",
            "## 3. System Overhead & Build Cost",
            "",
            "| Lane | Artifact Kind | Idle / Bundle Size (KB)* | Per-Bench Median (KB) | Idle RSS (MB) | `Storage ×60` Peak RSS (MB) | `Sieve ×1` Cold Start (ms) | Cold Build (s) | Build Peak Job Mem (MB) |",
            "|---|---|---:|---:|---:|---:|---:|---:|---:|",
        ])
        for lane, oh in overhead.items():
            bin_kb = f"{oh['binary_bytes'] / 1024.0:,.1f}" if oh.get("binary_bytes") else "n/a"
            med_kb = f"{oh['median_bench_binary_bytes'] / 1024.0:,.1f}" if oh.get("median_bench_binary_bytes") else "n/a"
            idle_mb = f"{oh['idle_peak_rss_bytes'] / (1024*1024):.2f}" if oh.get("idle_peak_rss_bytes") else "n/a"
            stor_mb = f"{oh['storage60_peak_rss_bytes'] / (1024*1024):.2f}" if oh.get("storage60_peak_rss_bytes") else "n/a"
            sieve_ms = f"{oh['sieve1_cold_ms']:.1f}" if oh.get("sieve1_cold_ms") is not None else "n/a"
            bld_s = f"{oh['cold_build_sec_total']:.2f}" if oh.get("cold_build_sec_total") else "0.00"
            bld_mb = f"{oh['max_build_peak_job_mem_bytes'] / (1024*1024):.1f}" if oh.get("max_build_peak_job_mem_bytes") else "n/a"
            lines.append(
                f"| `{lane}` | `{LANE_META[lane]['artifact_kind']}` | {bin_kb} | {med_kb} | {idle_mb} | {stor_mb} | {sieve_ms} | {bld_s} | {bld_mb} |"
            )
        lines.append(
            "\n*\\* `Idle / Bundle Size`: `idle.exe` / `idle.js` for standalone & script lanes, "
            "vs combined all-14 bundle (`Awfy.dll` / all `*.class`) for `csharp_net8` & `java8`. "
            "`Per-Bench Median` reports the median single-benchmark artifact size across the suite.*"
        )

    tokens = report.get("tokens", {})
    if tokens.get("available"):
        lines.extend([
            "",
            "## 4. Dual `Json` & Suite Token Accounting *(Auxiliary Metric Only)*",
            "",
            f"> **Note**: {tokens['disclaimer']}",
            "",
            "| Language | Core `o200k` | Core `cl100k` | Raw `o200k` | Raw `cl100k` | Core LOC | Core vs C++ | Raw vs C++ | `Json` Payload (B) |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
        ])
        for lk, t in tokens["totals"].items():
            jd = tokens["json_dual_accounting"].get(lk, {})
            pb = f"{jd['payload_bytes']:,}" if jd.get("payload_bytes") else "—"
            cv = f"{t['core_o200k_vs_cpp']:.3f}x" if "core_o200k_vs_cpp" in t else "—"
            rv = f"{t['raw_o200k_vs_cpp']:.3f}x" if "raw_o200k_vs_cpp" in t else "—"
            lines.append(
                f"| `{lk}` | {t['core_o200k']:,} | {t['core_cl100k']:,} | "
                f"{t['raw_o200k']:,} | {t['raw_cl100k']:,} | {t['core_loc']:,} | {cv} | {rv} | {pb} |"
            )
    return "\n".join(lines) + "\n"


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Multi-language AWFY 14/14 + ARC + overhead runner.")
    p.add_argument("--suite", default="all14", choices=("micro", "macro", "all", "all14"))
    p.add_argument("--benchmarks", default="")
    p.add_argument("--lanes", default=",".join(EXTERNAL_DEFAULT_LANES))
    p.add_argument("--include-talqor", action="store_true", help="Append talqor_llvm_o2 and talqor_cranelift_o2 hooks.")
    p.add_argument("--samples", type=int, default=5)
    p.add_argument("--python-samples", type=int, default=3)
    p.add_argument("--warmup", type=int, default=1)
    p.add_argument("--rounds", type=int, default=1)
    p.add_argument("--batch-scale", type=float, default=1.0)
    p.add_argument("--timeout", type=float, default=300.0)
    p.add_argument("--core-profile", choices=("p_core", "e_core", "both", "none"), default="p_core")
    p.add_argument("--max-sibling-util", type=float, default=5.0)
    p.add_argument("--verify-only", action="store_true", help="Fast 14/14 checksum parity check (samples=1, warmup=0, batch=1).")
    p.add_argument("--warm-build", action="store_true")
    p.add_argument("--skip-overhead", action="store_true")
    p.add_argument("--skip-tokens", action="store_true")
    p.add_argument("--talqor-extra-flags", default="")
    p.add_argument("--json-out", default=str(RESULTS_DIR / "multilang_latest.json"))
    p.add_argument("--md-out", default=str(RESULTS_DIR / "multilang_latest.md"))
    return p.parse_args()


def main() -> int:
    args = parse_args()
    specs = select_suite(args.suite, args.benchmarks)
    lanes = [x.strip() for x in args.lanes.split(",") if x.strip()]
    if args.include_talqor:
        for tq_lane in ("talqor_llvm_o2", "talqor_cranelift_o2"):
            if tq_lane not in lanes:
                lanes.append(tq_lane)
    for lane in lanes:
        if lane not in ALL_LANES:
            raise ValueError(f"Unknown lane '{lane}'. Valid: {', '.join(ALL_LANES)}")

    msvc_env = _capture_msvc_llvm_env()
    gcc_env = _gcc_env()
    tq_flags = tuple(args.talqor_extra_flags.split()) if args.talqor_extra_flags.strip() else ()
    slugs = [s.slug for s in specs]
    build_slugs = (["idle"] if (not args.skip_overhead) else []) + slugs
    # Deduplicate preserving order
    build_slugs = list(dict.fromkeys(build_slugs))

    lane_status: Dict[str, Dict[str, object]] = {}
    built: Dict[str, Dict[str, BuildInfo]] = {}

    for lane in lanes:
        print(f"[build] {lane} ({len(build_slugs)} targets)...")
        infos, err = _build_lane_targets(
            lane, build_slugs, msvc_env=msvc_env, gcc_env=gcc_env,
            cold_build=not args.warm_build, timeout_sec=args.timeout,
            talqor_extra_flags=tq_flags,
        )
        if err is not None:
            print(f"  [skip/fail] {lane}: {err}")
            lane_status[lane] = {"verified_all": False, "verified_count": 0, "error": err}
            continue
        built[lane] = infos
        lane_status[lane] = {"verified_all": False, "verified_count": 0, "error": None}

    profiles_out: Dict[str, Dict[str, object]] = {}
    active_lanes = [l for l in lanes if l in built]

    if args.verify_only:
        print("\n[verify] Checking checksum parity (samples=1, warmup=0, batch=1)...")
        for lane in active_lanes:
            env = _runtime_env_for_lane(lane, msvc_env, gcc_env)
            ok_cnt = 0
            errs: List[str] = []
            for spec in specs:
                info = built[lane][spec.slug]
                cmd = [*info.run_cmd_prefix, "1", "0", "1", str(spec.inner_param)]
                try:
                    res = win_proc.run_process(cmd, cwd=info.cwd, env=env, timeout_sec=args.timeout, label=f"verify {lane}/{spec.slug}")
                    _parse_samples(res.stdout, 1, f"{lane}/{spec.slug}", expected_inner=spec.inner_param)
                    ok_cnt += 1
                except Exception as exc:
                    errs.append(f"{spec.slug}: {exc}")
            lane_status[lane]["verified_count"] = ok_cnt
            lane_status[lane]["verified_all"] = (ok_cnt == len(specs))
            if errs:
                lane_status[lane]["error"] = "; ".join(errs[:2])
            print(f"  [{'PASS' if ok_cnt == len(specs) else 'FAIL'}] {lane}: {ok_cnt}/{len(specs)}")
    else:
        selections = _resolve_profiles(args.core_profile, args.max_sibling_util)
        for sel in selections:
            print(f"\n[bench] Profile={sel.profile} CPU={sel.cpu_index} mask={sel.mask_hex} sib_idle_ok={sel.sibling_idle_ok}")
            rows: List[Dict[str, object]] = []
            verified_per_lane: Dict[str, int] = {l: 0 for l in active_lanes}
            for b_idx, spec in enumerate(specs):
                batch = max(1, int(round(spec.default_batch * args.batch_scale)))
                collected: Dict[str, List[float]] = {l: [] for l in active_lanes}
                for rnd in range(args.rounds):
                    # Cyclic rotation to cancel drift/thermal order bias.
                    rot = (b_idx + rnd) % max(1, len(active_lanes))
                    order = active_lanes[rot:] + active_lanes[:rot]
                    for lane in order:
                        n_samp = args.python_samples if lane == "cpython" else args.samples
                        info = built[lane][spec.slug]
                        env = _runtime_env_for_lane(lane, msvc_env, gcc_env)
                        cmd = [*info.run_cmd_prefix, str(n_samp), str(args.warmup), str(batch), str(spec.inner_param)]
                        try:
                            res = win_proc.run_process(
                                cmd, cwd=info.cwd, env=env, timeout_sec=args.timeout,
                                label=f"{sel.profile}/{lane}/{spec.slug}",
                                cpu_affinity_mask=sel.mask,
                            )
                            samps = _parse_samples(res.stdout, n_samp, f"{lane}/{spec.slug}", expected_inner=spec.inner_param)
                            collected[lane].extend(samps)
                        except Exception as exc:
                            print(f"  [FAIL] {lane}/{spec.slug}: {exc}")
                            lane_status[lane]["error"] = str(exc)[:200]
                medians: Dict[str, float] = {}
                for lane in active_lanes:
                    if collected[lane]:
                        medians[lane] = round(float(statistics.median(collected[lane])), 4)
                        verified_per_lane[lane] += 1
                rows.append({"benchmark": spec.name, "slug": spec.slug, "tier": spec.tier, "medians_us": medians})
            for lane in active_lanes:
                lane_status[lane]["verified_count"] = verified_per_lane[lane]
                lane_status[lane]["verified_all"] = (verified_per_lane[lane] == len(specs))

            gm_clang: Dict[str, float] = {}
            gm_py: Dict[str, float] = {}
            for lane in active_lanes:
                rc = [r["medians_us"][lane] / r["medians_us"]["cpp_clang_o2"] for r in rows if lane in r["medians_us"] and "cpp_clang_o2" in r["medians_us"] and r["medians_us"]["cpp_clang_o2"] > 0]
                rp = [r["medians_us"]["cpython"] / r["medians_us"][lane] for r in rows if lane in r["medians_us"] and "cpython" in r["medians_us"] and r["medians_us"][lane] > 0]
                if rc:
                    gm_clang[lane] = round(geomean(rc), 4)
                if rp:
                    gm_py[lane] = round(geomean(rp), 4)

            profiles_out[sel.profile] = {
                "cpu_selection": sel.to_dict(),
                "active_lanes": active_lanes,
                "rows": rows,
                "geomean_vs_cpp_clang_o2": gm_clang,
                "geomean_speedup_vs_cpython": gm_py,
            }

    overhead_out: Dict[str, Dict[str, object]] = {}
    if not args.skip_overhead:
        print("\n[overhead] Measuring binary size, idle RSS, Storage x60 RSS, Sieve x1 cold start...")
        for lane in active_lanes:
            env = _runtime_env_for_lane(lane, msvc_env, gcc_env)
            idle_rss: Optional[int] = None
            stor60_rss: Optional[int] = None
            sieve1_ms: Optional[float] = None
            if "idle" in built[lane]:
                info_idle = built[lane]["idle"]
                try:
                    res = win_proc.run_process(list(info_idle.run_cmd_prefix), cwd=info_idle.cwd, env=env, timeout_sec=60.0, label=f"idle {lane}")
                    if "IDLE_OK" in res.stdout:
                        idle_rss = res.peak_rss_bytes
                except Exception as exc:
                    print(f"  [warn] idle RSS {lane}: {exc}")
            if "storage" in built[lane]:
                info_st = built[lane]["storage"]
                try:
                    res = win_proc.run_process([*info_st.run_cmd_prefix, "1", "0", "60", "1"], cwd=info_st.cwd, env=env, timeout_sec=120.0, label=f"storage60 {lane}")
                    stor60_rss = res.peak_rss_bytes
                except Exception as exc:
                    print(f"  [warn] storage x60 RSS {lane}: {exc}")
            if "sieve" in built[lane]:
                info_sv = built[lane]["sieve"]
                try:
                    res = win_proc.run_process([*info_sv.run_cmd_prefix, "1", "0", "1", "1"], cwd=info_sv.cwd, env=env, timeout_sec=60.0, label=f"sieve1 {lane}")
                    sieve1_ms = round(res.elapsed_sec * 1000.0, 2)
                except Exception as exc:
                    print(f"  [warn] sieve x1 {lane}: {exc}")

            infos_list = list(built[lane].values())
            bench_sizes = [i.binary_bytes for k, i in built[lane].items() if k != "idle" and i.binary_bytes > 0]
            med_bench_bytes = int(round(float(statistics.median(bench_sizes)))) if (bench_sizes and lane not in ("csharp_net8", "java8")) else None
            bin_bytes = built[lane]["idle"].binary_bytes if "idle" in built[lane] else (infos_list[0].binary_bytes if infos_list else 0)
            bld_vals = [i.cold_build_sec for i in infos_list]
            # For batch-built languages (csharp/java), do not multiply identical build time by N.
            total_bld = bld_vals[0] if lane in ("csharp_net8", "java8") and bld_vals else sum(bld_vals)
            job_mems = [i.build_peak_job_mem_bytes for i in infos_list if i.build_peak_job_mem_bytes]
            overhead_out[lane] = {
                "artifact_kind": LANE_META[lane]["artifact_kind"],
                "binary_bytes": bin_bytes,
                "binary_bytes_scope": "all14_bundle" if lane in ("csharp_net8", "java8") else "idle_target",
                "median_bench_binary_bytes": med_bench_bytes,
                "idle_peak_rss_bytes": idle_rss,
                "storage60_peak_rss_bytes": stor60_rss,
                "sieve1_cold_ms": sieve1_ms,
                "cold_build_sec_total": round(total_bld, 3),
                "max_build_peak_job_mem_bytes": max(job_mems) if job_mems else None,
            }

    tokens_out: Dict[str, object] = {}
    if not args.skip_tokens:
        lang_keys = [LANE_META[l]["lang_key"] for l in lanes]
        tokens_out = compute_multilang_tokens(specs, lang_keys)

    report: Dict[str, object] = {
        "schema_version": 1,
        "generated_utc": datetime.now(timezone.utc).isoformat().replace("+00:00", "Z"),
        "suite": args.suite,
        "benchmark_count": len(specs),
        "verify_only": bool(args.verify_only),
        "platform": platform.platform(),
        "lanes": lane_status,
        "profiles": profiles_out,
        "system_overhead": overhead_out,
        "tokens": tokens_out,
    }

    md = _render_markdown(report)
    json_path = Path(args.json_out)
    md_path = Path(args.md_out)
    json_path.parent.mkdir(parents=True, exist_ok=True)
    md_path.parent.mkdir(parents=True, exist_ok=True)
    json_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    md_path.write_text(md, encoding="utf-8", newline="\n")
    print(f"\n[done] Wrote {json_path} and {md_path}")

    failed_lanes = [l for l, st in lane_status.items() if not st["verified_all"]]
    return 1 if failed_lanes else 0


if __name__ == "__main__":
    raise SystemExit(main())
