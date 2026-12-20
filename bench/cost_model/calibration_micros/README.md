# Zero-Data-Leakage Synthetic Microbenchmark Calibration Suite (`calibration_micros/`)

All 8 `.tq` kernels in this directory are **100% self-contained synthetic programs** authored solely to isolate individual Talqor `v1.8.0` runtime atomic costs on a given CPU microarchitecture (Windows Raptor Lake `i7-13700H`, Linux Sapphire Rapids `Xeon 8470Q`, or optional ARM64).

**ZERO real, external, AWFY, `bench/scale/`, or `ir_opt_engine` benchmark data are ever used in fitting.** `fit_constants.py` enforces this structurally by rejecting any input path outside `calibration_micros/`.

## Kernel-to-Constant Isolation Matrix

| Kernel | Isolated Constant(s) | Paired Lanes (Differential) | Exact Cancellation & Isolation Assertions |
| --- | --- | --- | --- |
| `cal_01_d_chk.tq` | $c_d^{\mathrm{chk}}$ (ns / nonzero decref) | `br-fixed` vs `sscc` | `rc: 2 -> 3 -> 2` on 256 pre-flagged purple nodes; 0 writes, 0 GCs; `c_d_chk = (T_BR - T_SSCC) / ops` |
| `cal_02_d_buf.tq` | $c_d^{\mathrm{buf}}$ (ns / `purple_enqueued`) | `br-fixed` vs `sscc` | Batches of `B = 2048 < 4096` fresh nodes (`rc: 2 -> 1 -> 0`); `gc_collects == 0`; `c_d_buf = (T_BR - T_SSCC) / ops - c_d_chk` |
| `cal_03_s_chk.tq` | $c_s^{\mathrm{chk}}$ (ns / inline barrier hit) | `sscc --no-sscc-elision` vs `sscc --sscc-elision=full` | Identical SSCC ARC ops (**zero** `c_d_chk` cross-term!); `CalBox` has `META_MAY_CYCLE=1`, `payload: CalLeaf?` is elided under `full` and inline-checked under `none`; assert `barriers_emitted(none) > barriers_emitted(full)` & `gc_collects == 0` |
| `cal_04_s_ins.tq` | $c_s^{\mathrm{ins}}$ (ns / `sscc_witnesses_inserted`) | `sscc --no-sscc-elision` vs `sscc --sscc-elision=full` | Batches of `B = 2048 < 4096` fresh `CalBox`es, 1 `DiffScc`-elidable store/box; `gc_collects == 0`; assert `sscc_witnesses_inserted(none) > 0` & `(full) == 0`; `c_s_ins = (T_none - T_full) / ops - c_s_chk` |
| `cal_05_scan_br.tq` | $c_{\mathrm{scan,BR}}$, $(c_{12}^V, c_{12}^E)$ | `br-fixed` across $N \in \{16\text{k}, 64\text{k}, 256\text{k}\}$, `deg` $\in \{1, 2, 4\}$ | Forward DAG flushed clean, then 1 closing back-edge → single live SCC, `gc_cycles_reclaimed == 0`, exact `W_scan = 2*k*(N+E)` |
| `cal_06_scan_sscc.tq` | $c_{\mathrm{scan,SSCC}}$, $c_{2b}$, $c_{\mathrm{fvs}}$ | `sscc` (and optional `--sscc-compress-fvs`) on identical graph | Pure `M_W = 1` per round; exact `W_scan = 3*k*(N+E)`; compare vs `cal_05` for $c_{2b}$ and vs `--sscc-compress-fvs` for $c_{\mathrm{fvs}}$ |
| `cal_07_maint.tq` | $c_{\mathrm{maint}}$ (ns / `M_W` transition) | Pure Base `sscc`: `dense=1` vs `dense=0` | Exact identical `(V, E)` scanned per round (no `compress-fvs` confound!); assert `s_old_peak == 1` (`dense=0`) vs `N` (`dense=1`); `c_maint = (T_dense - T_sparse) / (k*(N-1))` |
| `cal_08_gc_fixed.tq` | $c_{\mathrm{gc},0}$ (ns / collect round) | `br-fixed` & `sscc` across $k \in \{16, 64, 256, 1024\}$ | Tiny 2-node live cycle (`W_scan` constant = 8 BR / 12 SSCC per round); slope vs `k` yields fixed CSR dispatch cost + verifies `T_mid + T_exit` additivity |

## Execution Protocol (Run Once Per Microarchitecture in Phase 6D)

1. Compile each kernel with the **exact same** Talqor `v1.8.0` ThinLTO flags used for evaluation (`--backend=llvm` + collector/elision flags above), strictly separating uninstrumented timing binaries from `--runtime-counters-json` verification binaries.
2. Pin alternating paired processes (`n = 30` repeats on idle core, HT sibling idle verified on P-cores or non-HT E-core on Windows, physical isolated core on Linux Xeon 8470Q).
3. Emit raw `CAL_SAMPLE` JSON records into `calibration_micros/results_<platform>.json`.
4. **Before running any real/external blind-test prediction**, invoke:
   ```bash
   python fit_constants.py \
     --input calibration_micros/results_win_raptorlake.json \
     --output calibration_micros/calibrated_constants_win_raptorlake.json
   ```
   and record the output file's SHA-256 hash into the blind-test audit log.

## Safety Caveat for Kernel Verification (Wave 2 First Smoke Test)

Because Wave 1 forbids modifying or running builds against `f:\projects\talqor`, verify these 3 compiler facts on the first smoke compile in Wave 2 before launching the 30-repeat sweep:
1. In `cal_03_s_chk.tq` and `cal_04_s_ins.tq`: confirm `sscc_barriers_emitted(none) > sscc_barriers_emitted(full)` and `sscc_witnesses_inserted(none) == batches * 2048` (per sample+warmup). If the compiler drops barriers on non-cyclic RHS types even under `--no-sscc-elision`, add an alias edge `bx.self_ref = anchor` (with a separate `CalBox` `anchor`) or test against `br-fixed` subtracting calibrated `c_d_chk`/`c_d_buf`.
2. In `cal_01_d_chk.tq`: confirm via generated LLVM IR / assembly that LLVM did not fold away the transient `rc += 1; rc -= 1` pair inside `touch_readonly`. If folded, pass `pool[i & mask]` through a tiny non-inlined identity call or store `pool[idx]` into a volatile-like loop accumulator object.
3. In `cal_05_scan_br.tq`: ensure `seed_purple_and_collect` triggers `purple_enqueued == 1` per round (`total_nodes_visited == 2 * k * N`).
