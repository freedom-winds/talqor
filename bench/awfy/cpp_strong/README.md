# Strong C++17 AWFY Baseline (`bench/awfy/cpp_strong/`)

This directory provides an **idiomatic, zero-overhead, algorithm-preserving**
C++17 baseline alongside the **100% untouched** official upstream AWFY C++17
sources in `bench/awfy/cpp/`.

> **Token Fairness Note:** `bench/awfy/tokens.py` reads strictly from
> `bench/awfy/cpp/`. Files in `cpp_strong/` are **never** counted in the
> official AWFY LLM token ratio baseline (`6,036` `o200k_base` C++ tokens).

## Transparency Table of Changes vs. Upstream `bench/awfy/cpp/`

All changes preserve the exact algorithm, loop bounds, PRNG (`som/random.h`),
floating-point operation order, and checksums.

| File | Upstream `cpp/` Issue | `cpp_strong/` Fix | Fairness Category |
|---|---|---|---|
| `harness_strong.h` | `virtual std::any benchmark()` & `virtual bool verify_result(std::any)` | Non-virtual template dispatch with typed return values | Idiomatic C++ harness |
| `mandelbrot.cpp` | `bool notDone` loop condition inside inner loop | `break` on escape (identical FP op order, checksum `191`) | Idiomatic C++ |
| `nbody.cpp` | `.at(i)` bounds checks + getter/setter methods | Direct `operator[]` + direct field access (checksum `-0.16907985939165887±1e-12`) | Idiomatic C++ |
| `sieve.cpp` | **5 KB `std::array<bool, 5000>` passed by value** | Pass `std::array<uint8_t, 5000>&` by reference; keeps exact `k = i + i` loop | Upstream bug fix (no algo change) |
| `permute.cpp` | **`new`/`delete std::array<int32_t, 6>` (24 B) per iter**, `v->at(i)`, member pointer | Local stack `std::array<int32_t, 6>` passed by ref, `operator[]`/`std::swap` | Upstream churn fix |
| `queens.cpp` | **40 `new[]`/`delete[]` calls per iter** (48 B total) via raw member pointers | Local stack `std::array<uint8_t, 8/16>` + `std::array<int32_t, 8>` passed by ref | Upstream churn fix |
| `bounce.cpp` | Default-init then assign loop + `std::any`/virtual harness | Direct `Ball(random)` initialization + static harness | Idiomatic C++ |
| `towers.cpp` | CRT `new`/`delete` per disk, `.at(pile)`, recursive destructor | General size-class freelist `SlabPool` (genuine per-node alloc + free pushback), `piles[pile]`, iterative unlink-free | General slab parity (no bump reset) |
| `list.cpp` | CRT `new`/`delete` per node, recursive `length()`, recursive destructor | General size-class freelist `SlabPool` (genuine per-node alloc + free pushback), iterative `length()` & iterative free | General slab parity (no bump reset) |
| `storage.cpp` | CRT `new[]`/`delete[]` per tree array (~5,461 allocs/iter) + recursive `delete[]` | General size-class freelist `SlabPool` (genuine per-array alloc + free pushback) with explicit child counts stored alongside each node | General slab parity (no bump reset) |

## Why `SlabPool` Instead of a Bump Arena?

A trivial bump-reset arena (`offset = 0` at end of iteration) skips per-object
deallocation and would give an unfair advantage on allocation-heavy benchmarks
(`Towers`, `List`, `Storage`). Instead, `slab_pool.h` implements a bounded
thread-local power/16-byte size-class freelist allocator (`16..256 B`, 64 KB
slab pages) that genuinely allocates every object from its size class and
genuinely pushes every freed object back onto its freelist — matching the
allocation model of Talqor's general-purpose thread-local slab allocator.
Upstream CRT `new`/`delete` remains separately benchmarked in `clang_o2` and
`clang_o2_lto`.
