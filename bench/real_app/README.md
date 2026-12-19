# Milestone 4D(1): Beyond-AWFY Real Mutable Object-Graph Benchmark (`ir_opt_engine`)

A realistic, non-trivial **SSA Compiler IR Optimization & Incremental CFG/Dominator/GVN Rewriting Engine** designed to stress ARC, weak references, and cycle collection on multi-SCC cyclic mutable object graphs substantially larger than the AWFY macrobenchmarks.

## Files

- `ir_opt_engine.tq` — Talqor implementation (2,237 lines / 1,963 code lines; runs on `target/release/talqor.exe` `1.8.0-dev`: `class`, `struct`, `list[T]`, `weak`, `const`, `now_ns()`, `gc_collect()`, `from sys import arg_count, arg_at`).
  - Uses preallocated $O(1)$ integer DFS stacks in `compute_rpo_and_reachability` (zero per-pop heap allocations).
  - Isolates `build` + `optimize_initial_funcs` + incremental epochs inside `run_once_body()` and clears `module.globals` / `module.funcs` before returning to `run_once()` so Talqor's function-scoped ARC temporaries never pin Epoch-0 or carry dead cycles across `gc_collect()` / sample boundaries.
- `ir_opt_engine.cpp` — Bit-for-bit matching C++17 reference baseline (1,830 lines; `clang++ -O2 -std=c++17 -Wall -Wextra -Werror`, 0 warnings). Uses `std::shared_ptr` + `std::weak_ptr` with explicit cycle-breaking `teardown_func()` / `teardown_module()` on evicted functions and dropped modules (since C++ `std::shared_ptr` has no built-in cycle collector).
- `run_real_app.py` — Automated builder, runner (with optional `--pin-core p_core|e_core` via `bench/awfy/win_proc.py`), strict per-sample `STATS` determinism verifier, cross-lane bit-for-bit `CHECKSUM`/`STATS` parity checker (including `--with-counters` rows), and separate `--runtime-counters-json` collector surfacing Milestone 4.0d causal counters.

## Object-Graph Topology & Compiler Passes

- **Core classes (`IrModule`, `IrGlobal`, `IrFunc`, `BasicBlock`, `IrInst`, `LoopNode`, `Rng`, `StatsBox`)** and **value structs (`SourceSpan`, `CostMetrics`, `LoopStats`, `PassStats`)**:
  - Strong cyclic CFG edges: `BasicBlock.preds` <-> `BasicBlock.succs`, `phi_inputs`
  - Strong cyclic SSA chains: `IrInst.operands` <-> `IrInst.users`, `target_block` / `alt_block`
  - Strong cyclic interprocedural call-graph edges: `IrFunc.callees` <-> `IrFunc.callers` (2/3-function recursive SCC clusters)
  - Weak ownership/back-links: `idom`, `parent_block`, `parent_func`, `module_ref`, `loop_owner`, `parent_loop`, `owner_func`
- **8 analysis & optimization passes + incremental epoch rebuilds**:
  1. Iterative DFS RPO & reachability (marks unreachable cyclic dead islands `BB_DEAD`)
  2. Cooper-Harvey-Kennedy iterative dominator tree construction
  3. Natural loop-nest recognition & irreducible cross-edge detection
  4. Constant folding & algebraic simplification (`x + 0`, `x * 1`, `x ^ x`, `const op const`)
  5. RPO-ordered GVN with deterministic open-addressing integer hash table
  6. CFG jump-threading over trampoline blocks & critical-edge block splitting
  7. Loop-invariant code motion (LICM) into preheaders
  8. Worklist DCE & unreachable dead-block pruning
  9. Incremental module rebuild epochs retaining `survival_pct`% of functions (severing live-to-evicted cross-edges while leaving evicted cyclic subgraphs intact for Talqor's cycle collector) and rebuilding fresh functions back to `~N` nodes.

All integer arithmetic uses strict non-negative 30-bit/31-bit masking (`MASK30 = 0x3fffffff`, `MASK31 = 0x7fffffff`) and `bit_xor(a, b) = (a | b) - (a & b)` for explicit cross-language parity (avoiding `^`, which is exponentiation in Talqor).

## CLI Arguments

Both `ir_opt_engine.tq` and `ir_opt_engine.cpp` accept positional arguments:

```text
<exe> [samples=3] [warmup=1] [target_nodes=10000] [rho_write_pct=50] [survival_pct=50] [epochs=4]
```

Recommended parameter grid:
- Graph scale `N`: `10000`, `50000`, `200000`
- Pointer mutation density `rho`: `0`, `10`, `50`, `100`
- Epoch survival rate `sigma`: `10`, `50`, `90`

## Usage

```powershell
# 7-point parity + separate causal counter sweep with P-core pinning
python bench/real_app/run_real_app.py --quick --samples 1 --warmup 1 --pin-core p_core --with-counters

# Single point check
python bench/real_app/run_real_app.py --lanes cpp_clang_o2,talqor_llvm_br_adaptive,talqor_llvm_sscc --scales 10000 --rhos 50 --survivals 50 --epochs 4 --samples 1 --warmup 0 --with-counters
```

## Verified Baseline Artifacts (`results/real_app_latest.{json,md}`)

Generated `2026-12-19T21:33:25.331503+00:00` with `target/release/talqor.exe` `1.8.0-dev` (post-4.0e symmetric `GcNodeBuffer` + `GcSubgraphCsr` & post-4C ThinLTO release) and `clang++` 18.1.8 (`-O2 -std=c++17 -Wall -Wextra -Werror`), `--quick --samples 1 --warmup 1 --pin-core p_core --with-counters` (`cpu=1, mask=0x2`).

### Checksum & Timing Parity (Uninstrumented, `samples=1, warmup=1`)

All 4 lanes matched `CHECKSUM` and all 11 `STATS` columns identically (`parity_ok=True`):

| N | rho% | survival% | epochs | Checksum | C++17 `clang++ -O2` (ms) | Talqor Cranelift `br-fixed` (ms) | Talqor LLVM `br-adaptive` (ms) | Talqor LLVM `sscc` (ms) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10000 | 0 | 50 | 4 | `232008346` | 83.68 | 758.19 | 219.97 | 306.21 |
| 10000 | 10 | 50 | 4 | `792354131` | 68.11 | 677.16 | 153.53 | 275.22 |
| 10000 | 50 | 10 | 4 | `854272623` | 111.56 | 803.89 | 264.13 | 424.26 |
| 10000 | 50 | 50 | 4 | `246057175` | 105.04 | 721.54 | 192.83 | 268.99 |
| 10000 | 50 | 90 | 4 | `908372367` | 54.45 | 453.61 | 104.88 | 164.09 |
| 10000 | 100 | 50 | 4 | `974884623` | 89.68 | 776.58 | 341.63 | 506.60 |
| 50000 | 50 | 50 | 3 | `693420127` | 378.97 | 12893.67 | 1190.62 | 1859.59 |

Additional `N=200000, rho=50, survival=50, epochs=2, samples=1, warmup=0` parity check (outside `real_app_latest.json`):
- `cpp_clang_o2`: `CHECKSUM 441569241`, `STATS 197854 32917 11101 4137 9723 7972 4580 26701 87942 42702 2594`
- `talqor_llvm_br_adaptive`: `CHECKSUM 441569241`, exact same `STATS`

### Runtime & Causal Counters (`--runtime-counters-json`, separate binaries, `samples=1, warmup=0`)

Exact `allocation_count`, `arc_deallocations` (`allocation_count - 5` process-level entries), and `gc_cycles_reclaimed` match across all three Talqor collectors at every point; `sscc` maintains `purple_enqueued = 0` everywhere (and post-4.0e CSR cuts `tarjan_ms` by `9.2x–28.0x` vs pre-4.0e while lowering `N=50k` max pause below `br-adaptive`: `549.3 ms < 680.4 ms`, while honestly exposing multi-epoch `S_old` Major rescan overhead at `1.39x–1.79x` total wall-time vs `br-adaptive` and `6.93x` faster than `br-fixed`):

| N | rho% | survival% | Lane | arc_alloc | arc_dealloc | gc_collects | cycles_reclaimed | purple_enq | sscc_major | s_old_peak | total_nodes_visited | max_scan_nodes | tarjan_ms | gc_ms |
| ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10000 | 0 | 50 | `talqor_llvm_br_adaptive` | 137098 | 137093 | 5 | 108956 | 102744 | 0 | 0 | 373852 | 73632 | 0.00 | 131.2 |
| 10000 | 0 | 50 | `talqor_llvm_sscc` | 137098 | 137093 | 5 | 108956 | 0 | 4 | 40259 | 593600 | 90529 | 20.22 | 208.3 |
| 10000 | 50 | 50 | `talqor_llvm_br_adaptive` | 184886 | 184881 | 5 | 116240 | 125378 | 0 | 0 | 405246 | 95784 | 0.00 | 152.9 |
| 10000 | 50 | 50 | `talqor_llvm_sscc` | 184886 | 184881 | 6 | 116240 | 0 | 5 | 39420 | 684020 | 101516 | 25.28 | 220.6 |
| 50000 | 50 | 50 | `talqor_cranelift_br_fixed` | 758508 | 758503 | 158 | 482050 | 697518 | 0 | 0 | 49730682 | 282594 | 0.00 | 13615.1 |
| 50000 | 50 | 50 | `talqor_llvm_br_adaptive` | 758508 | 758503 | 6 | 482050 | 536974 | 0 | 0 | 1484028 | 478378 | 0.00 | 964.4 |
| 50000 | 50 | 50 | `talqor_llvm_sscc` | 758508 | 758503 | 8 | 482050 | 0 | 7 | 196501 | 4305496 | 380066 | 196.97 | 1656.5 |

Full 21-row counter and causal tables live in `results/real_app_latest.md`.

### Cross-Sample Reclamation Invariance (`N=10000, rho=50, survival=50, epochs=4, warmup=0`)

Verified direct `samples=1 -> samples=2` scaling (zero cross-sample root carryover):
- `talqor_llvm_sscc`: `gc_cycles_reclaimed` `116240 -> 232480` (2.000x), `gc_collects` `6 -> 12` (2.000x), `sscc_major_collects` `5 -> 10` (2.000x), `sscc_dyn_barriers_executed` `115055 -> 230110` (2.000x), `total_nodes_visited` `1118976 -> 2237952` (2.000x), `sscc_s_old_peak` `39420 -> 39420` (1.000x), `max_scan_nodes` `101516 -> 101516` (1.000x).
- `talqor_llvm_br_adaptive`: `gc_cycles_reclaimed` `116240 -> 232480` (2.000x), `arc_deallocations=369753/369758` at `s=2`, `max_scan_nodes` `95784 -> 99362`.

## Discovered Host Toolchains for Milestone 4D(2)

| Tool | Status | Path | Version |
| --- | --- | --- | --- |
| Clang / Clang++ | Installed | `G:\Programs\LLVM\bin\clang++.exe` | `18.1.8` (`x86_64-pc-windows-msvc`) |
| GCC / G++ | Installed | `F:\projects\talqor\target\tools\w64devkit\w64devkit\bin\g++.exe` | `16.2.0` |
| MSVC `cl.exe` | Installed | `C:\Program Files\Microsoft Visual Studio\2022\Enterprise\VC\Tools\MSVC\14.41.34120\bin\Hostx64\x64\cl.exe` | `19.41.34120` |
| Rust (`rustc`/`cargo`) | Installed | `~\.cargo\bin\rustc.exe` | `1.94.1` |
| Go (tools / PATH) | Installed | `F:\projects\tools\go\bin\go.exe` / `~\Local\Programs\Go\bin\go.exe` | `go1.26.10` / `go1.22.4` |
| .NET SDK | Installed | `C:\Program Files\dotnet\dotnet.exe` | `8.0.100`, `8.0.400` (runtimes `8.0.22`, `9.0.6`) |
| JDK (Temurin) | Installed | `C:\Program Files\Android\jdk\jdk-8.0.302.8-hotspot\jdk8u302-b08\bin\{java,javac}.exe` | `1.8.0_302-b08` |
| Oracle `javapath` | Broken shim | `C:\Program Files\Common Files\Oracle\Java\javapath\{java,javac}.exe` | Hangs / empty output |
| Node.js | Installed | `C:\nvm\nodejs\node.exe` | `v20.19.5` |
| Bun | Installed | `F:\projects\tools\bun-windows-x64\bun.exe` | `1.4.4` |
| Dart (Flutter SDK) | Installed | `G:\Programs\flutter_windows_3.38.10-stable\flutter\bin\dart.bat` | `3.10.9` |
| CPython | Installed | `D:\Python\python3106\python.exe` (also `3.11` via `py`, `3.9.6`, `3.7.2`, Miniforge `3.10.14`) | `3.10.6` |
| Talqor release | Installed | `F:\projects\talqor\target\release\talqor.exe` | `1.8.0-dev` |
| Nim / Swift / Codon / Zig / LuaJIT / PyPy / Koka / Lobster / Crystal / OCaml / GHC / Julia / V | Missing | Not found on `PATH`, `F:\projects\tools`, `G:\Programs`, `D:\`, or `C:\Program Files` | — |
