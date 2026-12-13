# Talqor

[English Version](README.md)

Talqor 是一门使用 Rust 实现的原生编译型高级编程语言。

本仓库包含 Talqor 编译器、运行时、CLI、语言工具链（`fmt`、`doc`、`test`、`lsp` 与 `tree-sitter`）、11 个编译期内嵌标准库模块、可自托管的包仓库（Registry），以及 10 个第一方科学计算与机器学习原生包。当前活跃主线为 **Talqor v1.8（AI-Better）**，围绕高 Token 效率语法、作用域化静态类型 HIR，以及 Cranelift JIT/AOT 与 LLVM 18 AOT + ThinLTO 双原生后端构建。

## Talqor v1.8：AI-Better 设计理念

Talqor v1.8 致力于同时实现 **LLM Token 效率 × 原生编译性能 × 高一次写对率**，并在大幅精简语法噪音的同时保留显式结构边界与 100% 向下兼容性：

1. **LLM Token 效率（[ADR 0012](docs/adr/0012-ai-better-syntax-and-typed-hir.md)）**
   - **渐进式短语法**：支持 `fn`、`async fn`、`extern "C" fn`、`class`、`struct`、`enum` 与 `iter` 声明；上下文感知的单 Token 短类型名（`int`、`float`、`bool`、`str`、`list[T]`、`vec`、`dict`、`tuple`、`tensor` 与可空类型 `T?`）；免 `new` 构造调用（`Point(1.0, 2.0)`）；简洁字段声明（`x: float`、`gain = 1.0`）；半开整数区间循环（`for i in 0..n`）；列表重复填充表达式（`[val; n]`）；左值单次求值的复合赋值运算符（`+=`、`-=`、`*=`、`/=`、`%=`、`<<=`、`>>=`）；可选省略 `if` / `elif` / `else if` / `while` 外层条件括号；以及基于确定性换行消歧规则的可选行尾分号。
   - **局部、字段与返回值类型推断**：带初始化表达式的局部/模块变量、带默认值的类/结构体字段，以及简单非递归函数均可自动推断静态类型。
   - **显式结构边界与 100% 向后兼容**：强制保留 `{ }` 块结构（彻底消除缩进敏感损坏与悬空 `else` 歧义），在实例方法中强制保留显式 `self.<member>` 访问，并对所有 v1.0–v1.7 `.tq` 代码（`def func`、`def class`、`def structure`、`Number.int64`、`Dataset.list`、`for ... in range(...) run` 等）保持 **100% 向后兼容**。

2. **原生编译性能**
   - **双后端编译流水线**：
     `Source -> Lexer -> Parser -> AST -> Typed HIR -> MIR -> MidMIR / LowMIR -> Cranelift JIT/AOT & LLVM 18 AOT (+ ThinLTO)`。
   - **确定性内存管理与低开销原语**：采用单线程非原子自动引用计数（ARC，[ADR 0011](docs/adr/0011-owned-runtime-values.md)）与所有权感知运行时值表示、未装箱 64 位标量寄存器（`i64` / `f64`）、严格区分值语义 `struct` 与引用语义 `class`、零堆分配 `0..n` 标量计数循环，以及覆盖 `-O0` / `-O1` / `-O2` 的 40+ 个中端优化 Pass。

3. **高一次写对率与静态诊断**
   - **作用域化 Typed HIR**：纯词法作用域、线程安全的 HIR 降级器（彻底移除 `thread_local!` 全局旁路表），支持参数化同构列表 `list[T]`、具名类/结构体身份 `Class(Name)`、任意深度组合表达式静态传播（`a.b.c`、`a.f().g()`、`xs[i].x`）、显式可空类型 `T?` 与控制流敏感非空收窄（`if x != none`、`while cur != none`、卫语句提前返回）、显式 `(T)(expr)` 类型转换降级，以及表驱动标准库 intrinsic 校验。
   - **Fail-Fast 精确诊断**：未声明标识符、漏写 `self.`、参数数量或类型不匹配、可空性违规、`@private` 访问越权及 `const` 非法修改均携带精确源码字节区间 `Span`（行/列号）报错，并在进入 MIR 降级前立即终止编译，拒绝静默退化。

## 快速示例

地道 Talqor v1.8（`AI-Better`）代码示例：

```talqor
from math import sqrt

struct Vec2 {
    x: float
    y: float

    fn norm() -> float {
        return sqrt(self.x * self.x + self.y * self.y)
    }
}

class Trajectory {
    samples: list[float]
    gain = 1.0

    fn _init(n: int, gain: float) {
        self.samples = [0.0; n]
        self.gain = gain
    }

    fn populate(step: float) -> float {
        let total = 0.0
        let n = len(self.samples)
        for i in 0..n {
            let p = Vec2(float(i) * step, 1.0)
            let val = p.norm() * self.gain
            self.samples[i] = val
            if val > 1.0 {
                total += val
            }
        }
        return total
    }
}

let tr = Trajectory(1000, 1.25)
print(tr.populate(0.01))
```

> **向后兼容说明**：v1.0–v1.7 传统写法——包括 `def func`、`def class`、`def structure`、分类限定类型名（`Number.int64`、`Number.float64`、`Const.bool`、`Character.string`、`Dataset.list`）、`new Type(...)`、`for i in range(n) run { ... }`、带括号条件与显式 `;`——都会降级为完全相同的 HIR/MIR 结构，继续获得 100% 支持。

使用 Cranelift JIT 立即运行，或编译为优化后的原生可执行文件：

```powershell
# 使用 Cranelift JIT 快速迭代运行
cargo run -p talqor-cli -- run examples/hello.tq

# 使用 Cranelift 编译原生可执行文件（默认 -O2）
cargo run -p talqor-cli -- build examples/hello.tq -o hello

# 使用 LLVM 18 + ThinLTO 编译发布级原生可执行文件
cargo run -p talqor-cli --features llvm -- build examples/hello.tq --backend=llvm -O2 --thinlto -o hello_llvm
```

## 官方评测套件：Are We Fast Yet? (`bench/awfy/`)

Talqor v1.8 在 [`bench/awfy/`](bench/awfy/README.md) 下提供了自动化、可复现的跨语言 **原生性能 × LLM Token 效率** 评测套件，基于业界标准留出基准集 **Are We Fast Yet? (AWFY)** 构建。

- **参评编译器与运行时通道（Lanes）**：
  - **Talqor LLVM 18 AOT**：`talqor build --backend=llvm -O2 --thinlto`
  - **Talqor Cranelift AOT**：`talqor build --backend=cranelift -O2`
  - **C++17 原生基线**：GCC 16.2（`-O2 -std=c++17`）与 Clang 18.1（`-O2 -std=c++17`）
  - **Python 基线**：CPython 3.10
- **基准负载与校验机制**：9 项微基准（`Mandelbrot`、`NBody`、`Sieve`、`Permute`、`Queens`、`Towers`、`Bounce`、`List`、`Storage`），以及在 [`bench/awfy/suite.py`](bench/awfy/suite.py) 中预注册的 5 项 Phase 4 宏基准条目（`Json`、`Havlak`、`CD`、`Richards`、`DeltaBlue`）。每项基准在每次预热和正式计时迭代中均在进程内强校验官方 AWFY 校验和，不一致立即返回非零退出码。
- **公平的 LLM Token 统计（[`bench/awfy/tokens.py`](bench/awfy/tokens.py)）**：同时使用 `tiktoken` 的 `o200k_base` 与 `cl100k_base` 双分词器以及去空行/去注释净代码行数（LOC）度量核心算法源码，在 C++、Python 与 Talqor 间对称剔除共享计时框架与随机数模板，并按 v1.8 规范完整保留显式 `self.`。

一键复现命令（需安装 `tiktoken` 与 `matplotlib` 的 Python 3.10+ 环境，例如 `bench/awfy/.venv`）：

```powershell
# 1. 独立统计 C++、Python 与 Talqor 的核心算法 LLM Token（o200k_base & cl100k_base）及净 LOC
.\bench\awfy\.venv\Scripts\python.exe bench\awfy\tokens.py

# 2. 自动编译、强校验 Checksum、运行全部评测通道并生成 JSON/Markdown 报告与帕累托图
.\bench\awfy\.venv\Scripts\python.exe bench\awfy\run_awfy.py

# 3. 基于已有 JSON 结果重新绘制三联“性能 × Token 帕累托前沿”图表
.\bench\awfy\.venv\Scripts\python.exe bench\awfy\plot_pareto.py `
  --input bench\awfy\results\latest.json `
  --output bench\awfy\results\pareto_latest.png
```

有关 `--suite`、`--benchmarks`、`--lanes` 与自定义编译器路径参数的完整说明请参见 [`bench/awfy/README.md`](bench/awfy/README.md)；v1.2–v1.7 历史内部微基准套件保留在 [`bench/cross/README.md`](bench/cross/README.md)。

## 快速上手与 CLI 工作流

### 构建要求

基础要求：

- Rust 工具链（`rustc` 与 `cargo`）
- 可供 `rustc` 调用的宿主 C/C++ 编译与链接工具链（例如 Windows MSVC 下的 Visual Studio 2022 `vcvars64.bat`，或 Linux/macOS 下的 `cc`）

可选要求：

- **LLVM 18 + `clang`**：用于开启 LLVM AOT 后端（`--features llvm`）；首次使用 `--thinlto` 前可运行一次 [`crates/talqor-rt/build-thinlto.ps1`](crates/talqor-rt/build-thinlto.ps1) 预构建 ThinLTO 运行时静态库
- **Python 3.8+ 开发库**：用于开启嵌入式 CPython 互操作桥（`--features python`）
- **Python 3.10+（含 `tiktoken` 与 `matplotlib`）**：用于运行 [`bench/awfy/`](bench/awfy/README.md) 自动评测与出图
- **Node.js**：用于重新生成或测试 [`tools/tree-sitter-talqor`](tools/tree-sitter-talqor) 语法解析器

### 编译与执行模式

| 模式 | 命令 | 默认 MIR 优化级别 | 适用场景 |
|---|---|---|---|
| **Cranelift JIT** | `talqor run <file.tq>`（或简写 `talqor <file.tq>`） | `-O1` | 日常快速编辑-运行迭代与脚本执行 |
| **Cranelift AOT** | `talqor build <file.tq> --backend=cranelift -O2` | `-O2` | 无需 LLVM 依赖的快速独立原生二进制构建 |
| **LLVM 18 AOT** | `talqor build <file.tq> --backend=llvm -O2 --thinlto` | `-O2` | 发布级峰值 CPU 性能与跨运行时 ThinLTO 内联优化 |

`talqor build --backend=llvm` 还支持 `--llvm-opt=O2|O3`、`--cpu=generic|native`、`--fast-math`、`--lto`、`--thinlto` 以及 `--pgo-generate` / `--pgo-use` 等调优参数。

### 开发与工具链命令

```powershell
# 使用 JIT 运行程序（支持 -O0、-O1、-O2、--timings、--mir-stats）
cargo run -p talqor-cli -- run examples/hello.tq

# 启动交互式 JIT REPL
cargo run -p talqor-cli -- repl

# 使用 LLVM 18 + ThinLTO 构建发布级原生可执行文件
cargo run -p talqor-cli --features llvm -- build examples/hello.tq --backend=llvm -O2 --thinlto -o hello

# 运行 Talqor 约定测试集（覆盖正例测试与 *_fail.tq 诊断负例）
cargo run -p talqor-cli -- test

# 格式化 Talqor 源文件（或在 CI 中通过 --check 校验格式规范）
cargo run -p talqor-cli -- fmt --check examples/hello.tq

# 生成 Markdown API 文档（默认输出至 target/talqor-docs）
cargo run -p talqor-cli -- doc examples/hello.tq -o target/talqor-docs

# 通过 stdio 启动 Talqor 语言服务器（LSP）
cargo run -p talqor-cli -- lsp
```

此外，CLI 还提供 `talqor import`（将外部 ML/数据资产转换为 Talqor JSON 资产）与 `talqor translate`（将受限纯 Python 包子集转换为本地 Talqor 包脚手架）。

## 内嵌标准库与第一方包生态

### 内嵌标准库（11 个模块）

位于 [`stdlib/`](stdlib) 下的全部 11 个标准库模块在编译期直接嵌入编译器二进制，并由编译器 intrinsic 或原生运行时符号支撑：

- `math` — 数值常量与常用数学函数 intrinsic（`sqrt`、`sin`、`cos`、`tan`、`abs`、`floor`、`ceil`、`pow`、`log`、`exp` 等）
- `string` — 字符串查询、查找、裁剪、分割、拼接、替换与大小写转换
- `io` — 控制台与文件流读写辅助函数（含异步按行读取）
- `json` — 结构化 JSON 解析与序列化
- `sys` — 命令行参数读取、环境变量与进程退出控制
- `path` — 跨平台路径拼接、规范化、目录名、文件名与扩展名处理
- `fs` — 面向文本与 JSON 文件读写、目录管理及存在性检查的高层封装
- `time` — 宿主时钟时间戳（`now_ms`）与休眠辅助函数
- `hashlib` — 原生 `sha1` 与 `sha256` 哈希摘要计算
- `argparse` — 声明式命令行开关、选项与位置参数解析
- `brook` — 轻量级类 Flask 开发用 HTTP 微框架，支持静态 text / HTML / JSON 路由

### 第一方原生包（10 个包）

仓库在 [`packages/`](packages) 下内置了 10 个可安装的 Talqor 第一方原生包，全部由 Talqor 源码配合原生运行时/张量算子实现（并非封装或搬运 Python 源码）：

- **科学计算与数据分析**：
  - [`numpy`](packages/numpy) — 向量/数组构造、逐元素运算、归约聚合、点积、线性代数（`numpy.linalg`）与统计量（`numpy.stats`）
  - [`scipy`](packages/scipy) — 向量范数与空间距离/相似度度量（`scipy.spatial`）
  - [`pandas`](packages/pandas) — 数值序列（Series）处理、描述性统计（`pandas.stats`）与 JSON 序列读写（`pandas.io`）
- **张量与机器学习**：
  - [`tensor`](packages/tensor) — N 维张量创建、视图与形状变换、矩阵乘/卷积算子、激活函数、动态反向模式自动求导（Autograd）及设备/后端控制
  - [`nn`](packages/nn) — 神经网络层与容器（`Linear`、`Embedding`、`LayerNorm`、`RMSNorm`、`Dropout`、`Sequential`）及函数式激活（`relu`、`gelu`、`silu`、`softmax`）
  - [`optim`](packages/optim) — 参数优化器（`SGD`、`Momentum`、`Adam`、`AdamW`）
  - [`losses`](packages/losses) — 训练损失函数（`mse_loss`、`bce_loss`、`cross_entropy_loss`）
  - [`metrics`](packages/metrics) — 评估指标（`mse_value`、`binary_accuracy`）
  - [`data`](packages/data) — 数据集封装与小批量迭代加载器（`Batch`、`TensorDataset`、`DataLoader`）
  - [`random`](packages/random) — 带随机种子的张量初始化与随机失活辅助函数（`randn_tensor`、`dropout_tensor`）

### 包管理与自托管 Registry

Talqor 项目使用 `talqor.toml` 声明包元数据、依赖与 Registry 地址，通过 `talqor.lock` 锁定解析版本与 SHA-256 校验和，并将依赖解包至 `.talqor/packages/<name>/<version>/`。

支持的包管理与 Registry 命令：

- `talqor init [dir]`
- `talqor add <package> [version] [--registry ...]`
- `talqor install` / `talqor install <package> [version] [--registry ...]`
- `talqor uninstall <package>`
- `talqor search [query] [--registry ...]`
- `talqor publish [dir] [--registry ...]`
- `talqor registry serve [--root dir] [--addr host:port]`
- `talqor registry index [--url ...]`

本地项目工作流示例：

```powershell
talqor init demo
cd demo
talqor add numpy --registry http://127.0.0.1:9913
talqor add tensor --registry http://127.0.0.1:9913
talqor run src/main.tq
```

## 原生互操作

Talqor 提供两层职责明确的宿主互操作边界：

### C ABI（`extern "C"`）

Talqor 支持 `extern "C" fn` 外部函数导入（同时兼容传统 `extern "C" def func`；参见 [ADR 0001](docs/adr/0001-c-abi-extern-declarations.md)）。在 1.x 主线中，C ABI 刻意保持精简的“仅导入、标量优先”边界：

- 支持类型：`int`（`Int64`）、`float`（`Float64`）、`bool`（`Bool`）、`str`（`String`）与 `Void`
- `str` 跨边界时传递由 Talqor ARC 管理的 `TalqorString` 不透明堆指针，而非裸 `char*`
- 异常（`raise` / `giveup`）不得直接跨越 `extern "C"` 调用栈展开

### Python 嵌入桥（`--features python`）

启用 `--features python` 编译时，Talqor 可通过显式 `py_*` 内置函数嵌入并调用宿主 CPython（[ADR 0004](docs/adr/0004-python-embedding-strategy.md)）：

```talqor
let py_math = py_import("math")
let root = py_call(py_math, "sqrt", [81.0])
print(py_to_float(root))
```

该桥接层用于复用宿主 Python 生态库，而非对 Python 代码本身进行原生加速。

## 仓库目录结构

```text
crates/
  talqor/                 核心编译器库（lexer -> parser -> AST -> Typed HIR -> MIR/MidMIR/LowMIR -> Cranelift/LLVM）与内嵌运行时
  talqor-cli/             CLI 前端（run/build/repl/test/fmt/doc/lsp/import/translate）、包管理器与自托管 HTTP Registry
  talqor-rt/              供 AOT 可执行文件链接的静态运行时库（含 build-thinlto.ps1）
stdlib/                   11 个编译期内嵌标准库源码模块（.tq）
packages/                 10 个第一方 Talqor 原生科学计算与机器学习包
examples/                 示例程序、语言冒烟测试（test_*.tq）与静态诊断负例（*_fail.tq）
bench/
  awfy/                   官方 v1.8 Are We Fast Yet?（性能 x LLM Token）跨语言自动化基准套件
  cross/                  v1.2-v1.7 历史微基准与性能回归套件
tools/
  tree-sitter-talqor/     面向编辑器生态的 Tree-sitter 语法定义与高亮查询（已同步 v1.8 语法）
paper/                    学术论文与历史版本技术报告
docs/                     语言规范、v1.8 规划与交接文档、ADR 决策记录、架构说明及历史归档
```

## 文档导航

### v1.8（AI-Better）架构与规划

- [`docs/v18/README.md`](docs/v18/README.md) — v1.8 权威文档入口
- [`docs/v18/PROJECT_OVERVIEW.md`](docs/v18/PROJECT_OVERVIEW.md) — 工作区全景结构、编译流水线、运行时机制与本机工具链说明
- [`docs/v18/AI_BETTER_PLAN.md`](docs/v18/AI_BETTER_PLAN.md) — v1.8 北极星指标、锁定架构决策与 Phase 0–4 实施路线图
- [`docs/v18/CURRENT_STATE.md`](docs/v18/CURRENT_STATE.md) — 基线审计、测试清单与 AWFY 实测记录

### 语言规范

- [`docs/spec/grammar.md`](docs/spec/grammar.md) — 词法与 EBNF 表层语法权威规范（涵盖 v1.0–v1.8）
- [`docs/spec/semantics.md`](docs/spec/semantics.md) — 静态类型、所有权、类型推断与运行时冻结语义规范

### 架构决策记录（ADR 0001–0012）

- [`docs/adr/0001-c-abi-extern-declarations.md`](docs/adr/0001-c-abi-extern-declarations.md)
- [`docs/adr/0002-llvm-backend-strategy.md`](docs/adr/0002-llvm-backend-strategy.md)
- [`docs/adr/0003-async-await-model.md`](docs/adr/0003-async-await-model.md)
- [`docs/adr/0004-python-embedding-strategy.md`](docs/adr/0004-python-embedding-strategy.md)
- [`docs/adr/0005-ecosystem-package-registry-and-native-libraries.md`](docs/adr/0005-ecosystem-package-registry-and-native-libraries.md)
- [`docs/adr/0006-tensor-memory-model.md`](docs/adr/0006-tensor-memory-model.md)
- [`docs/adr/0007-backend-adapter-abi.md`](docs/adr/0007-backend-adapter-abi.md)
- [`docs/adr/0008-autograd-model.md`](docs/adr/0008-autograd-model.md)
- [`docs/adr/0009-device-abstraction.md`](docs/adr/0009-device-abstraction.md)
- [`docs/adr/0010-ecosystem-format-compatibility.md`](docs/adr/0010-ecosystem-format-compatibility.md)
- [`docs/adr/0011-owned-runtime-values.md`](docs/adr/0011-owned-runtime-values.md)
- [`docs/adr/0012-ai-better-syntax-and-typed-hir.md`](docs/adr/0012-ai-better-syntax-and-typed-hir.md)

### 架构设计、生态与 2.0 长期路线

- [`docs/tech/architecture.md`](docs/tech/architecture.md)
- [`docs/tech/v1-boundary.md`](docs/tech/v1-boundary.md)
- [`docs/tech/1.1-ecosystem.md`](docs/tech/1.1-ecosystem.md)
- [`docs/tech/2.0-long-term-goal.md`](docs/tech/2.0-long-term-goal.md)
- [`docs/tech/2.0-ai-roadmap.md`](docs/tech/2.0-ai-roadmap.md)
- [`docs/tech/2.0-execution-plan.md`](docs/tech/2.0-execution-plan.md)
- [`docs/archive/v1/README.md`](docs/archive/v1/README.md)

## 当前限制

- `talqor fmt` 基于 AST 输出规范化 v1.8 代码风格，因尚未实现保留注释的 trivia 格式化，当前遇到含注释文件会拒绝改写。
- `enum` 当前支持带整数判别值的无载荷（unit）变体；带载荷的标签联合变体（`Variant(T1, T2)`）与 `match` 已在 AST 中预留，计划于 v1.8 Phase 4 落地。
- 内置参数化容器静态类型当前覆盖 `list[T]`（及可空类型 `T?`）；用户自定义泛型函数/类型以及参数化 `dict[K, V]` / `tuple[...]` 留待后续阶段扩展。
- 1.x 的 `extern "C"` ABI 保持“仅导入、标量优先”边界，复杂 Talqor 堆容器尚不支持直接跨 C ABI 传递。
- `brook` 目前为面向本地开发的轻量微框架，提供预声明静态响应路由，尚未开放动态回调 Handler。
- `talqor lsp` 已支持诊断、文档符号、悬停提示、补全与跳转定义，但跨工作区重构能力仍较轻量。

## 许可证

MIT。
