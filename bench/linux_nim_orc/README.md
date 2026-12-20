# Linux Nim ORC vs Talqor Cross-Platform Comparison

> **CRITICAL SCIENTIFIC INTEGRITY REDLINE (R12)**: Every measurement in `results/linux_nim_orc_latest.{json,md}` is collected on an anonymized **Native-Linux** host (`Intel(R) Xeon(R) Platinum 8470Q`, Ubuntu 22.04.5 LTS, kernel `5.15.0-78-generic`, strictly CPU-only, pinned to a verified `100.0%`-idle HT sibling pair via `taskset -c 206`). Results are reported strictly as a **standalone Linux cross-platform same-paradigm comparison table**. **NEVER merge or rank Linux timings alongside the Windows 15-runtime AWFY table.**

## Parity Guarantees

1. **Identical object-graph topology**: Strong cyclic `ref object` references in Nim (`--mm:orc -d:release --opt:speed`) vs strong `class` references in Talqor (`--cycle-collector=sscc` and `--cycle-collector=br-adaptive`).
2. **Primary Nim baseline without unchecked manual pragmas**: `nim_orc_clang` and `nim_orc_gcc` compile with **zero** `{.acyclic.}` annotations so automatic cycle tracking is honestly compared against Talqor's automatic compiler-checked SSCC.
3. **Optional manual-pragma comparison column**: `nim_orc_manual_acyclic` applies `{.acyclic.}` strictly to genuinely acyclic recursive types (`Storage`, `List`, `Towers`, `AcyclicBTree`, `AcyclicLList`, `AcyclicRBTree`, and the separate `ScratchNode` type in `CyclicMixedGraph`). Unlike Talqor's machine-checked `LowVerifier` barrier elision, `{.acyclic.}` is an unchecked programmer assertion that silently leaks if a cycle is introduced.
4. **Same-tier backend comparison**: `nim_orc_clang` uses Linux `clang-18 -O3` via Nim's C backend; `talqor_llvm_sscc` and `talqor_llvm_br_adaptive` use Linux LLVM 18 `-O2` (with non-Windows `libLLVM-18.so` support in `crates/talqor/build.rs`). Secondary column `nim_orc_gcc` uses system `gcc -O3`. (`talqor_clif_sscc` currently hits `R_X86_64_64` vs Ubuntu's default `-pie` linker mode and is therefore omitted from the default Linux lanes pending PIC support.)
5. **Explicit reclamation endpoint parity**: Every timed episode calls `GC_fullCollect()` in Nim ORC and `gc_collect()` in Talqor before stopping the monotonic clock so neither runtime defers cyclic garbage reclamation past the timer.
6. **Strict separation of timing and diagnostics**: Uninstrumented paired alternating processes (`n >= 10`, pinned via `taskset -c <core>`) are strictly separated from `--runtime-counters-json` and Nim C-codegen `nimDecRefIsLastCyclic` / `rememberCycle` audits.

## Workloads (12 balanced workloads, verified bit-identical checksums)

- **AWFY acyclic object graphs**: `Storage` (depth 7, checksum `5461`), `List` (tail(15,10,6), checksum `10`), `Towers` (13 disks, checksum `8191`)
- **AWFY cyclic object graphs**: `Havlak` (inner=1, 1605 loops / 5213 nodes), `Richards` (queue=23246, hold=9297, closures), `DeltaBlue` (inner=1200, single inheritance + virtual dispatch)
- **Scale acyclic recursive mutable structures**: `AcyclicBTree` (N=65535), `AcyclicLList` (N=100000), `AcyclicRBTree` (N=50000)
- **Scale cyclic mutable object graphs & adversarial churn**: `CyclicMixedGraph` (N=50000, S_new/S_old survival), `CyclicFigure8Split` (N=10000, bridge severing + staggered waves), `AdversarialStoreHeavy` (P=10000, rho=100%)

## Running Inside WSL2 Linux

```bash
python3 bench/linux_nim_orc/run_linux_nim_orc.py --verify-only
python3 bench/linux_nim_orc/run_linux_nim_orc.py --repeats 10 --core 4
```
