# Talqor

[English version](README.md)

Talqor 是一门用 Rust 实现的原生编译高级语言。这个仓库已经包含编译器、运行时、CLI、编辑器工具链、内嵌标准库，以及 1.1 版本的第一层生态基础：宿主原生 built-in 模块、包管理器、自托管 registry，以及 Talqor 原生科学计算包。

## 当前范围

Talqor v1 的核心编译器能力已经在这个仓库内落地。

目前已经实现：

- 手写 Lexer、Parser、AST、HIR、MIR 管线
- Cranelift JIT 与 AOT 编译
- LLVM 原生目标文件后端
- 模块系统、内嵌 stdlib、类、结构体、闭包、迭代器、异常
- async/await lowering、任务调度器、timer 与基础 async I/O future
- C ABI 调用支持与嵌入式 CPython bridge
- `run`、`build`、`repl`、`test`、`fmt`、`doc`、`lsp` 等 CLI 命令
- Tree-sitter grammar 与可用的最小 LSP server
- 1.1 生态基础：
  - `json`、`argparse`、`fs`、`time`、`hashlib`、`brook` 等 built-in 模块
  - `talqor.toml` + `talqor.lock` 的项目依赖模型
  - `install`、`uninstall`、`search`、`publish`、`registry` 等包管理命令
  - Talqor 原生的 `numpy`、`scipy`、`pandas` 起步包

Talqor 依然是早期项目，API、运行时细节和工具链体验还会继续调整，但现在已经不是“概念原型”，而是有明确边界和生态方向的语言工程。

## 原生互操作与 Python

Talqor 现在有两套互操作层，它们解决的是不同问题。

### 当前的 C ABI

Talqor 支持 `extern "C"` 导入，但 v1/v1.1 的边界刻意保持很小：

- 只支持导入，不支持导出
- 只支持标量形态
- 当前支持的类型：`Int64`、`Float64`、`Bool`、`String`、`Void`

其中 `String` 传递的是 Talqor 管理的堆对象指针，不是裸 `char*`。Talqor 现在还没有把 list、dict、class、closure 这类复杂对象直接做成稳定的跨语言 ABI。

Talqor 的 built-in 原生模块本质上也走的是这条路：编译器把语言层函数 lowering 到宿主运行时里的原生符号，所以 `json`、`time`、`brook` 之类模块可以保持“像语言内建一样可用”，但底层仍是稳定的 native runtime 调用。

### 当前的 Python bridge

Talqor 可以通过显式 `py_*` builtin 嵌入并调用 CPython：

```talqor
let math = py_import("math");
let root = py_call(math, "sqrt", [81.0]);
print(py_to_float(root));
```

这是一层互操作能力，不是加速能力。Talqor 调 Python，本质上还是在 CPython 里执行 Python 代码，并不会自动把 NumPy、SciPy、Pandas 变快。

因此，本仓库里的 1.1 科学计算生态不是“包装 Python 包”，而是直接写 Talqor 原生包和原生 runtime kernel。

## Built-in 标准库

当前内嵌 stdlib 包括：

- `math`
- `string`
- `io`
- `json`
- `sys`
- `path`
- `fs`
- `time`
- `hashlib`
- `argparse`
- `brook`

其中几类典型模块：

- `json`：静态可推断的 object/array 解析与序列化
- `fs`：文本与 JSON 文件读写的便利封装
- `argparse`：轻量命令行参数解析
- `time`：宿主时钟与 sleep 能力
- `hashlib`：`sha1` / `sha256`
- `brook`：一个语法风格接近 Flask 的开发型微型 web 库

`brook` 目前支持的是“预声明静态响应”的 text / HTML / JSON route，还没有引入动态 handler callback；这部分要等 Talqor 先拥有稳定的宿主回调 ABI。

## 包生态

Talqor 1.1 在 embedded stdlib 之外增加了一层 installable package 生态。

### 项目文件

项目使用：

- `talqor.toml`：包元数据、依赖与 registry 配置
- `talqor.lock`：解析后的版本与校验和

安装后的包会落到：

```text
.talqor/
  packages/
    <name>/
      <version>/
```

### 包管理命令

CLI 现在支持：

- `talqor init [dir]`
- `talqor install`
- `talqor install <package> [version] [--registry ...]`
- `talqor add <package> [version] [--registry ...]`
- `talqor uninstall <package>`
- `talqor search [query] [--registry ...]`
- `talqor publish [dir] [--registry ...]`
- `talqor registry serve [--root dir] [--addr host:port]`
- `talqor registry index [--url ...]`

使用方式尽量靠近 `pip`，但仍然保持 Talqor 的项目上下文和 lockfile 模型：

```powershell
talqor init demo
cd demo
talqor install numpy --registry http://127.0.0.1:9913
talqor install scipy --registry http://127.0.0.1:9913
talqor run src\main.tq
```

### Registry 后端

当前 registry 后端是第一版可用实现：

- HTTP + JSON
- 支持自托管
- 磁盘落盘元数据与 artifact
- 适合本地团队和早期托管部署

它现在是“能用、能演进”的起点，不是最终的公共大规模包仓库设计。

## 科学计算包

仓库现在已经包含 Talqor 原生起步包，位于 [`packages/`](packages)：

- `numpy`
- `scipy`
- `pandas`

这些不是直接 vendoring Python 源码，而是 Talqor 包 + 原生 runtime kernel 的组合。

当前已经有的表面包括：

- `numpy`：数组构造、聚合、点积、缩放、方差
- `numpy.linalg`：范数、距离
- `numpy.stats`：均值、标准差、方差
- `scipy`：基础向量范数和距离
- `scipy.spatial`：余弦相似度、欧氏距离
- `pandas`：数值 series 风格 helper
- `pandas.stats`：轻量 `describe`
- `pandas.io`：JSON 序列读写

## 快速开始

使用默认 Cranelift JIT 运行示例：

```powershell
cargo run -p talqor-cli -- run examples\hello.tq
```

编译为本地可执行文件：

```powershell
cargo run -p talqor-cli -- build examples\hello.tq -o hello
```

运行 1.1 stdlib smoke：

```powershell
cargo run -p talqor-cli -- run examples\test_v11_stdlib.tq
```

运行 Talqor 测试集：

```powershell
cargo run -p talqor-cli -- test
```

生成 Markdown API 文档：

```powershell
cargo run -p talqor-cli -- doc examples\hello.tq
```

启动语言服务器：

```powershell
cargo run -p talqor-cli -- lsp
```

## 可选后端

### LLVM 后端

```powershell
cargo build -p talqor-cli --features llvm
cargo run -p talqor-cli --features llvm -- build examples\hello.tq --backend=llvm -o hello_llvm
```

### Python bridge

```powershell
cargo build -p talqor-cli --features python
cargo run -p talqor-cli --features python -- run examples\test_python.tq
```

也可以两者同时开启：

```powershell
cargo build -p talqor-cli --features "llvm python"
```

## 仓库结构

```text
crates/
  talqor/        编译器库：lexer -> parser -> AST -> HIR -> MIR -> codegen
  talqor-cli/    CLI、包管理器、registry client/server、工具链命令
  talqor-rt/     AOT 输出链接使用的运行时库
docs/            规范、ADR、架构与生态设计文档
examples/        Talqor 示例程序与 smoke fixture
packages/        Talqor 原生 installable package
stdlib/          内嵌 stdlib 源码模块
tools/           编辑器工具，包括 tree-sitter-talqor
bench/           基准与对比脚本
tests/           项目测试区
```

## 构建要求

基础要求：

- Rust toolchain 与 Cargo
- 可供 `rustc` 使用的 C/C++ 工具链

可选要求：

- LLVM 18，用于 `--features llvm`
- Python 3.8+ 与开发库，用于 `--features python`
- Node.js，用于重新生成或测试 `tools/tree-sitter-talqor`

## 当前限制

- `talqor fmt` 目前仍是 AST-based formatter，遇到带注释文件会拒绝重写，因为 comment-preserving trivia 还没实现。
- 当前 LSP 已可用，但项目级符号索引和 rename/reference 精度仍然偏轻量。
- 1.1 的 C ABI 仍然故意保持很窄，复杂 Talqor 堆对象还不能直接跨边界传递。
- 现在的 registry 是一版实用的起步实现，还不是最终公共仓库基础设施。
- `brook` 目前是开发型微框架，支持静态响应，不是完整 async web framework。

## 关键文档

- [`docs/tech/v1-boundary.md`](docs/tech/v1-boundary.md)
- [`docs/tech/1.1-ecosystem.md`](docs/tech/1.1-ecosystem.md)
- [`docs/tech/architecture.md`](docs/tech/architecture.md)
- [`docs/spec/grammar.md`](docs/spec/grammar.md)
- [`docs/spec/semantics.md`](docs/spec/semantics.md)
- [`docs/adr/0001-c-abi-extern-declarations.md`](docs/adr/0001-c-abi-extern-declarations.md)
- [`docs/adr/0002-llvm-backend-strategy.md`](docs/adr/0002-llvm-backend-strategy.md)
- [`docs/adr/0003-async-await-model.md`](docs/adr/0003-async-await-model.md)
- [`docs/adr/0004-python-embedding-strategy.md`](docs/adr/0004-python-embedding-strategy.md)
- [`docs/adr/0005-ecosystem-package-registry-and-native-libraries.md`](docs/adr/0005-ecosystem-package-registry-and-native-libraries.md)

## License

MIT。
