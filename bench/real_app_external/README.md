# External Real Mutable Object-Graph Benchmarks (`bench/real_app_external/`)

Phase 5B Deliverable 3 — independent external-origin, fixed-input mutable cyclic object-graph applications.

## Provenance Separation (vs. AWFY 14 and In-House `ir_opt_engine`)

| Benchmark | Origin / Category | External Citation |
| --- | --- | --- |
| `bench/real_app/ir_opt_engine.tq` | **In-house application-scale** (written inside Talqor project) | N/A (internal SSA CFG/Dominator/GVN engine) |
| `bench/awfy/talqor/*.tq` | **AWFY 14** micro/macro suite | Marr, Daloze, & Mössenböck, DLS '16 |
| **`quad_edge_delaunay.{tq,cpp}`** | **External published algorithm** (computational geometry) | Guibas & Stolfi, *Primitives for the Manipulation of General Subdivisions and the Computation of Voronoi Diagrams*, ACM TOG 4(2):74–123, Apr 1985 (`DOI: 10.1145/282918.282923`); Devillers, *On Deletion in Delaunay Triangulations*, ACM SoCG '99, pp. 181–188, 1999 |
| **`jolden_health.{tq,cpp}`** | **External published benchmark** (discrete-event simulation) | Rogers, Carlisle, Reppy, & Hendren, *Supporting Dynamic Data Structures on Distributed-Memory Machines*, ACM TOPLAS 17(2):233–263, Mar 1995 (Olden `health`); Cahoon & McKinley, *Data Flow Analysis for Software Prefetching Linked Data Structures in Java*, PACT '01, pp. 280–291, 2001 (`DOI: 10.1109/PACT.2001.953309`, JOlden `Health`) |

## Why These Two Benchmarks Are Complementary

1. **`quad_edge_delaunay` (Authentic Unreachable Cyclic Garbage + Mixed Lifetimes)**
   - Every `make_edge()` creates the canonical Guibas–Stolfi **4-cycle** (`q0 -> q1 -> q2 -> q3 -> q0` along `rot`) plus primal self-loops (`q0.onext = q0`, `q2.onext = q2`) and dual 2-cycles (`q1 <-> q3`).
   - `delete_edge()` splices the edge out of its vertex rings without breaking its internal `rot` 4-cycle, producing **genuine unreachable cyclic garbage** on every site deletion (`delete_site` via Devillers' empty-circumcircle ear-clipping retriangulation) and on-edge split.
   - Long-lived anchor sites and surviving dynamic regions stay live in the mesh across epochs, creating authentic generational `S_old` survival pressure alongside continuous cyclic garbage churn.
   - Uses **exact 64-bit integer arithmetic** (`sites` in `[1, 2047]^2`, super-triangle `(-3000, -2000), (5048, -2000), (1024, 6048)`, max `|in_circle det| <= 12 * 8048^4 ≈ 5.04e16 << 2^63 - 1`) — zero floating-point rounding drift and bit-for-bit C++17 / Talqor parity.

2. **`jolden_health` (Published Hierarchical Simulation: Live Cycles + Short-Lived Patient Churn)**
   - Preserves the classic 4-ary `Village` tree (`back` cyclic parent links), `Hospital` circular doubly-linked sentinel queues (`waiting`, `assess`, `inside`, `up`), `personnel = 2^(level - 1)`, `assess_time = 3`, `inside_time = 10`, and the exact Park–Miller Lehmer Schrage PRNG (`IA=16807, IM=2147483647, IQ=127773, IR=2836`).
   - Adaptation disclosure: floating-point thresholds (`0.1`, `0.666`) are replaced by exact integer cutoffs (`floor(PM_IM / 10) = 214748364`, `floor(2 * PM_IM / 3) = 1431655764`) for bit-for-bit cross-language parity; child village seeds use deterministic `(seed * (i + 3) + label * 17 + i + 1) % PM_IM`.
   - Complementary stress profile: discharged `Patient` / `ListNode` entries unlink cleanly while the multi-level cyclic `Village`/`Hospital`/`ListNode` backbone remains live until episode end (`gc_collect()`), stressing long-lived cyclic survival (`S_old` pressure) and store-barrier throughput under continuous migration churn.

## Ownership-Model Parity Note (Talqor vs. C++17)

- Talqor implementations use **pure strong cyclic references** (`QuadEdge.{rot,onext}`, `Village.back`, `ListNode.{next,prev}`, `Patient.home_village`) with **automatic cycle collection** (`br-fixed`, `br-adaptive`, `sscc`, `sscc --sscc-compress-fvs`).
- C++17 reference implementations (`Clang -O2 -flto -std=c++17`) use `std::shared_ptr` symmetrically across all strong pointers and **explicitly perform manual cycle breaking** (`break_quad_edge_cycle()` / `teardown_mesh()` / `teardown_village()`) because `std::shared_ptr` cannot reclaim reference cycles automatically.

## Fixed Deterministic Parameter Grids

- **`quad_edge_delaunay`** (`initial_sites, batch_sites, survival_pct, epochs`, PRNG seed `19850401`):
  - `(600, 250, 10, 6)` — high churn (90% expiring sites deleted per epoch)
  - `(600, 250, 50, 6)` — balanced mixed lifetime
  - `(600, 250, 90, 6)` — high survival (large live cyclic mesh)
  - `(1500, 500, 50, 6)` — scaled mixed lifetime
- **`jolden_health`** (`max_level, max_time, seed`):
  - `(4, 400, 19950301)` — 85 villages, 400 timesteps
  - `(5, 300, 19950301)` — 341 villages, 300 timesteps
  - `(5, 600, 19950301)` — 341 villages, 600 timesteps

## Methodology & Running

- Timing runs execute **`n >= 10` independent OS processes per lane** in rotated alternating order on a pinned core (`bench/awfy/win_proc.py`), reporting geometric mean, median, paired log-ratio speedup, Student-t 95% CI, and 10,000-resample percentile bootstrap 95% CI.
- Diagnostic counters (`--runtime-counters-json`) and exact Delaunay circumcircle checks (`verify_flag=1`) run in **separate** binaries/processes and are **never** used to split uninstrumented wall-clock time.
- Reclamation parity gate verifies identical `(allocation_count, arc_deallocations, gc_cycles_reclaimed)` across all 4 collectors (`br-fixed`, `br-adaptive`, `sscc`, `sscc_fvs`), `purple_enqueued == 0` on all SSCC lanes, and a bounded constant process-exit root delta (`exit_delta`: `6` on `quad_edge`, `2` on `health`, matching in-house `ir_opt_engine`'s constant `5`, independent of `N` and `survival_pct`).

```powershell
cmd /c 'call "C:\Program Files\Microsoft Visual Studio\2022\Enterprise\VC\Auxiliary\Build\vcvars64.bat" >nul && set PATH=G:\Programs\LLVM\bin;%PATH% && D:\Python\python3106\python.exe bench\real_app_external\run_real_app_external.py --app both --repeats 10 --warmup 1 --pin-core e_core --with-counters'
```
