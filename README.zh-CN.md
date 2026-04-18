# Talqor

[English version](README.md)

Talqor 是一个用 Rust 实现的原生编译高级语言。当前仓库已经包含完整的 v1 编译流水线、Cranelift JIT/AOT、LLVM 后端、async 运行时、工具链命令，以及内嵌 CPython 的桥接能力。

## 当前状态

Talqor v1 核心能力已经在本仓库中落地。

目前已完成：

- 手写 Lexer、Parser、AST、HIR、MIR
- Cranelift JIT 与 AOT 编译
- LLVM 原生目标文件后端
- 模块系统、内嵌 stdlib、类、结构体、闭包、迭代器、异常系统
- async/await 降级、任务调度器、timer、基础异步 I/O future
- C ABI 互操作与 Python 嵌入桥接
- CLI 命令：`run`、`build`、`repl`、`test`、`fmt`、`doc`、`lsp`
- Tree-sitter grammar 与初版 LSP server

这仍然是一个早期语言项目。API、运行时细节和工具链体验后续仍可能继续调整，但仓库已经按照 v1 边界组织，见 [`docs/tech/v1-boundary.md`](docs/tech/v1-boundary.md)。

## 仓库结构

```text
crates/
  talqor/        编译器库：lexer -> parser -> AST -> HIR -> MIR -> codegen
  talqor-cli/    CLI 入口和工具链命令
  talqor-rt/     AOT 输出所需的运行时库
docs/            规范、ADR、架构说明和 v1 边界
examples/        Talqor 示例程序和测试样例
stdlib/          内嵌标准库源码模块
tools/           编辑器工具，包括 tree-sitter-talqor
bench/           基准测试与对比脚本
tests/           项目测试目录
```

## 构建要求

基础要求：

- Rust toolchain 与 Cargo
- 可被 `rustc` 使用的 C/C++ 工具链

可选要求：

- 若要启用 LLVM 后端，需要 LLVM 18，并使用 `--features llvm`
- 若要启用 Python bridge，需要 Python 3.8+ 以及开发库，并使用 `--features python`
- 若要重新生成或测试 `tools/tree-sitter-talqor`，需要 Node.js

## 快速开始

使用默认的 Cranelift JIT 运行示例：

```powershell
cargo run -p talqor-cli -- run examples\hello.tq
```

编译为本地可执行文件：

```powershell
cargo run -p talqor-cli -- build examples\hello.tq -o hello
```

运行内置 Talqor 测试集：

```powershell
cargo run -p talqor-cli -- test
```

为 Talqor 模块生成 Markdown 文档：

```powershell
cargo run -p talqor-cli -- doc examples\hello.tq
```

通过 stdio 启动语言服务器：

```powershell
cargo run -p talqor-cli -- lsp
```

## LLVM 后端

先构建带 LLVM 支持的 CLI：

```powershell
cargo build -p talqor-cli --features llvm
```

然后使用 LLVM 后端编译：

```powershell
cargo run -p talqor-cli --features llvm -- build examples\hello.tq --backend=llvm -o hello_llvm
```

## Python 桥接

Talqor 现在并不是“直接兼容 Python 语法”，而是通过显式的 `py_*` builtin 嵌入并调用 CPython。

示例：

```talqor
let math = py_import("math");
let root = py_call(math, "sqrt", [81.0]);
print(py_to_float(root));
```

启用 Python 支持构建：

```powershell
cargo build -p talqor-cli --features python
```

运行 Python 示例：

```powershell
cargo run -p talqor-cli --features python -- run examples\test_python.tq
```

也可以同时开启 LLVM 与 Python：

```powershell
cargo build -p talqor-cli --features "llvm python"
```

## 工具链命令

- `talqor run <file.tq>`：JIT 编译并运行 Talqor 源文件
- `talqor build <file.tq>`：编译为本地可执行文件
- `talqor repl`：启动交互式 REPL
- `talqor test [paths...]`：运行 Talqor `.tq` 测试
- `talqor fmt [paths...]`：格式化 Talqor 源码
- `talqor doc [paths...]`：生成 Markdown API 文档
- `talqor lsp`：启动 Talqor LSP server

## 当前限制

- `talqor fmt` 目前是基于 AST 的 canonical formatter，还不能保留注释位置，所以遇到带注释文件会拒绝重写。
- 当前 LSP 已经可用，但符号索引、rename/reference 仍是轻量级实现，还不是成熟的全项目级语言服务。
- async 运行时在 v1 中保持最小可用设计，更复杂的调度器与更深的 I/O 集成留待后续阶段。

## 关键文档

- [`docs/tech/v1-boundary.md`](docs/tech/v1-boundary.md)
- [`docs/tech/architecture.md`](docs/tech/architecture.md)
- [`docs/spec/grammar.md`](docs/spec/grammar.md)
- [`docs/spec/semantics.md`](docs/spec/semantics.md)
- [`docs/adr/0002-llvm-backend-strategy.md`](docs/adr/0002-llvm-backend-strategy.md)
- [`docs/adr/0003-async-await-model.md`](docs/adr/0003-async-await-model.md)
- [`docs/adr/0004-python-embedding-strategy.md`](docs/adr/0004-python-embedding-strategy.md)

## License

MIT。
