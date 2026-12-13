# Are We Fast Yet? (AWFY) — Official Talqor v1.8 Automated Benchmark Suite

Reproducible cross-language **Performance × LLM Token Efficiency** evaluation suite comparing **Talqor** (LLVM `-O2` + ThinLTO and Cranelift `-O2`) against **C++17** (**GCC 16.2 `-O2`** & **Clang 18.1.8 `-O2`**) and **CPython 3.10.6** on the held-out standard [**Are We Fast Yet? (AWFY)**](https://github.com/smarr/are-we-fast-yet) benchmark suite.

## Directory Layout

```text
bench/awfy/
├─ suite.py           Declarative 14/14 AWFY registry (9 microbenchmarks + 5 Phase 4 macrobenchmarks)
├─ tokens.py          Dual-tokenizer (tiktoken o200k_base & cl100k_base) + stripped non-empty LOC analyzer
├─ plot_pareto.py     3-panel Pareto frontier, log speedup & core token chart generator
├─ run_awfy.py        One-command automated compiler/runtime runner & verifier
├─ cpp/               Official AWFY C++17 implementations (harness.h + som/random.h + 9 core .cpp files)
├─ python/            Official AWFY Python implementations (harness.py + som/random.py + 9 core .py files)
├─ talqor/            Faithful AWFY Talqor implementations (harness.tq + som/random.tq + 9 core .tq files)
└─ results/           Generated JSON/Markdown reports and Pareto PNG charts
```

## One-Command Reproduction

Use a Python 3.10+ interpreter with `tiktoken` and `matplotlib` installed (e.g., `bench/awfy/.venv/Scripts/python.exe`):

```powershell
# Run all 9 AWFY microbenchmarks across GCC -O2, Clang -O2, Talqor LLVM -O2 (+ThinLTO), Talqor Cranelift -O2, and CPython 3.10.6
.\bench\awfy\.venv\Scripts\python.exe bench\awfy\run_awfy.py

# Run against a specific Talqor compiler binary (e.g. frozen v1.7.0 release baseline)
.\bench\awfy\.venv\Scripts\python.exe bench\awfy\run_awfy.py `
  --talqor-bin "U:\backups\talqor1213\dist\talqor-v1.7.0-windows-x86_64-msvc\bin\talqor.exe"

# Analyze core LLM tokens (o200k_base & cl100k_base) and stripped LOC standalone
.\bench\awfy\.venv\Scripts\python.exe bench\awfy\tokens.py

# Re-render the 3-panel Pareto PNG chart from an existing JSON report
.\bench\awfy\.venv\Scripts\python.exe bench\awfy\plot_pareto.py `
  --input bench\awfy\results\latest.json `
  --output bench\awfy\results\pareto_latest.png
```

## Key `run_awfy.py` Flags

| Flag | Default | Description |
|---|---|---|
| `--suite {micro,macro,all,all14}` | `micro` | Run 9 microbenchmarks (`micro`), Phase 4 macrobenchmarks (`macro`), or all implemented (`all`). |
| `--benchmarks <csv>` | *(all in suite)* | Comma-separated filter (e.g. `mandelbrot,nbody,sieve`). |
| `--lanes <csv>` | `gcc_o2,clang_o2,talqor_llvm_o2,talqor_cranelift_o2,cpython` | Subset of compiler/runtime lanes to run. |
| `--samples <int>` | `9` | Measured in-process samples for native binaries (median reported). |
| `--python-samples <int>` | `5` | Measured in-process samples for CPython (median reported). |
| `--warmup <int>` | `1` | Warmup batches before timed measurement. |
| `--talqor-bin <path>` | `target\release\talqor.exe` | Talqor compiler binary (automatically loads VS 2022 `vcvars64.bat` + `G:\Programs\LLVM\bin`). |
| `--python-bin <path>` | `D:\Python\python3106\python.exe` | CPython 3.10.6 benchmark subject interpreter. |
| `--gcc-bin <path>` | `target\tools\w64devkit\w64devkit\bin\g++.exe` | GCC 16.2 `-O2 -std=c++17` compiler. |
| `--clang-bin <path>` | `G:\Programs\LLVM\bin\clang++.exe` | Clang 18.1.8 `-O2 -std=c++17` compiler. |
| `--no-lto` | `false` | Disable `--thinlto` on `talqor_llvm_o2`. |

## Mandatory Checksums & Token-Counting Fairness Rules

Every benchmark verifies its exact official AWFY checksum **in-process on every warmup and measured iteration** and exits non-zero immediately on mismatch:

1. **`Mandelbrot`** (`size = 500`, max 50 iters, bitwise XOR): `191`
2. **`NBody`** (`100000` steps, `dt = 0.01`, 5 bodies): `-0.16907985939165887` (`|err| < 1e-12`)
3. **`Sieve`** (`2..=5000`): `669`
4. **`Permute`** (`n = 6`): `8660`
5. **`Queens`** (`10` reps of 8-queens): `true` (`1`)
6. **`Towers`** (`13` disks): `8191`
7. **`Bounce`** (`100` balls × `50` steps, `Random(74755)`): `1331`
8. **`List`** (`tail(makeList(15), makeList(10), makeList(6)).length()`): `10`
9. **`Storage`** (`depth = 7`, `Random(74755)`): `5461`

**Core Token Counting (`tokens.py`)**:
- Excludes shared timing/CLI harnesses (`harness.{h,py,tq}` and per-file `=== AWFY HARNESS ===` entrypoint footers) and shared `som::Random` LCG (`som/random.{h,py,tq}`) identically across C++, Python, and Talqor.
- Strips all license headers, comments, and blank lines string-safely.
- Preserves `self.` intact in both Python and Talqor per the Talqor v1.8 `AI-Better` specification.
