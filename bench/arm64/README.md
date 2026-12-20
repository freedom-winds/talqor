# Optional ARM64 Cross-Architecture Benchmark Package (`bench/arm64/`)

Plug-and-play standardized benchmark runner for optional ARM64 evaluation of
Talqor `v1.8.0` (e.g., AWS Graviton4, Ampere Altra, Linux ARM64 VMs, or Apple
Silicon Linux VMs). This package is **intentionally optional** and does **not**
block the primary Windows Raptor Lake (`i7-13700H`) + native Linux Sapphire
Rapids (`Xeon Platinum 8470Q`) dual-microarchitecture ECOOP evaluation.

## Scientific Integrity & Isolation Rules

- **Separate table only**: Every JSON/Markdown output emitted by
  `run_arm64_suite.py` sets `"standalone_arm64_cross_arch": true` and
  `"must_not_merge_with_x86_tables": true`. Never merge or rank ARM64 timings
  inside Windows 15-runtime AWFY tables or native Linux Xeon Nim ORC tables.
- **No silent defaults or zeroed cells**: Missing required timing keys raise
  immediately; every timing summary reports both geometric mean and median,
  CV%, and paired log-$t$ / 10,000-resample BCa 95% confidence intervals across
  `n = 30` (default) independent rotated OS processes.
- **Strict timing/counter separation**: Uninstrumented paired timing processes
  never pass `--runtime-counters-json`; diagnostic counters run in separate
  processes (`samples=1, warmup=0`), and mid-run collection costs are reported
  strictly separated from exit/shutdown cleanup costs.
- **Accurate Linux ARM64 peak RSS**: Compiles
  `bench/linux_nim_orc/measure_rss_exec.c` natively on ARM64 Linux (avoiding
  Python `os.wait4` parent-RSS inheritance floors) and asserts self-test
  `ru_maxrss_kb <= 2560 KB`.

## Required Toolchains (ARM64 Linux)

- `python3` >= 3.10 (stdlib only — no third-party pip packages required)
- `rustc` / `cargo` (stable, matching workspace)
- `clang-18` + `llvm-18-dev` (`libLLVM-18.so`, `llvm-config-18`)
- `gcc` (for compiling `measure_rss_exec.c`)
- Optional: `nim` 2.2.2 (only when running `--suite nim_orc`)

## Quick Pre-Flight & Self-Test (Works on Any Architecture)

```bash
# Pure-Python statistics, schema, and non-ARM64 clean-skip self-test:
python3 bench/arm64/run_arm64_suite.py --self-test

# Inspect resolved build/run matrix without executing binaries:
python3 bench/arm64/run_arm64_suite.py --dry-run --suite all --repeats 30
```

On non-ARM64 hosts (`x86_64`, `AMD64`), invoking `run_arm64_suite.py` without
`--self-test`, `--dry-run`, or `--allow-emulated` exits cleanly with status `0`
and prints `STATUS: SKIPPED_NOT_ARM64`.

## Running on Native ARM64 Hardware

```bash
# 1. Build Talqor release binary (with LLVM 18 backend)
cargo build --release -p talqor-cli --features llvm

# 2. Pin to a single quiet performance core (check `lscpu -e` for topology)
python3 bench/arm64/run_arm64_suite.py \
  --suite all \
  --repeats 30 \
  --warmup 1 \
  --core 0 \
  --talqor-bin target/release/talqor \
  --clang-bin clang++-18 \
  --out-json bench/arm64/results/arm64_latest.json \
  --out-md bench/arm64/results/arm64_latest.md
```

### Supported Suites (`--suite`)

| Suite | Repo Sources | Purpose on ARM64 |
| --- | --- | --- |
| `external` | `bench/real_app_external/*.{tq,cpp}` (all 8 apps) | Bit-identical C++17 `shared_ptr` vs `br-adaptive`/`sscc`/`sscc_fvs` parity + `n=30` paired CIs |
| `scale` | `bench/scale/talqor/*.tq` + `bench/real_app/ir_opt_engine.tq` | Schedule/budget sensitivity (`br-adaptive`, `sscc`, `sscc_fvs`, anti-inversion) |
| `calibration` | `bench/cost_model/calibration_micros/*.tq` | Optional ARM64 machine-constant re-calibration for out-of-sample Direction 1 validation |
| `nim_orc` | `bench/linux_nim_orc/` | Optional ARM64 Nim 2.2.2 ORC vs Talqor LLVM-18 same-paradigm comparison |
| `all` | `external` + `scale` + `calibration` (+ `nim_orc` if `nim` present) | Full standardized ARM64 transferability bundle |

## ARM64 Architectural Notes

- Talqor `v1.8.0` uses a single-threaded deterministic ownership & SSCC model;
  running on `aarch64` primarily validates LLVM 18 lowering/ABI alignment,
  non-atomic fast-path codegen, cache/branch-predictor sensitivity of store
  barriers vs non-zero `decref` checks, and Direction 1 cost-model portability
  across ISAs.
- On asymmetric big.LITTLE ARM64 SoCs (e.g., Cortex-X / Cortex-A7xx vs
  Cortex-A5xx), always pass `--core <perf_core>` and record the core class in
  the generated JSON `host` metadata.
