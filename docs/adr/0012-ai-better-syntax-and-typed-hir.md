# ADR 0012: AI-Better Progressive Short Syntax and Typed HIR

- Status: Accepted
- Classification: v1.8-core
- Date: 2026-12-14

## Context

Talqor v1.0 through v1.7 established a native AOT/JIT compiler pipeline (AST -> HIR -> MIR -> Cranelift/LLVM) with owned ARC runtime values (ADR 0011), async tasks (ADR 0003), C ABI interoperability (ADR 0001), and native tensor primitives (ADR 0006–0009). As Talqor scales toward AI-native workloads and LLM-assisted software authoring, two foundational bottlenecks emerged:

1. **High token overhead and syntactic ceremony (Milestone 1A).** Writing idiomatic v1.0–v1.7 Talqor required two-keyword declaration headers (`def func`, `def class`, `def structure`, `def iter`), category-qualified built-in types (`Number.int64`, `Number.float64`, `Const.bool`, `Character.string`, `Dataset.list`), mandatory semicolons on every statement, mandatory parentheses around `if` / `elif` / `while` conditions, a mandatory `run` keyword in `for ... in ... run`, mandatory `new` for object construction, and explicit `let` / `const` prefixes on every class or struct field. Common numerical idioms—compound assignment (`+=`), half-open integer ranges (`0..n`), list repeat initialization (`[0.0; n]`), and unit `enum` constants—required verbose multi-line workarounds. Both human engineers and code-generating LLMs suffered unnecessary syntactic friction without gaining semantic clarity.
2. **Type erasure and `thread_local!` state in HIR (Milestone 1B).** Historically, `hir::TyKind` was a flat `Copy` enum that erased all user-defined classes and structures to `TyKind::Object`, erased list element types to `TyKind::List` (forcing `IndexGet` to assume `TyKind::Int64`), and discarded `T?` nullability annotations after parsing. To recover nominal class names for field and method resolution, HIR relied on `thread_local!` side-tables (`VAR_CLASS_MAP` keyed by bare variable name and `PENDING_CLOSURES` for lifted closure functions). That design broke lexical shadowing, could not propagate class identity across compositional expressions (`a.b.c`, `a.f().g()`, `xs[i].x`), prevented thread-safe parallel lowering, left `ExprKind::Cast` only partially handled, relied on a ~1,500-line ad-hoc `match` in `lower_stdlib_intrinsic`, and silently degraded unresolved types or errors to `TyKind::Void` or `Span::dummy()` (`0..0`).

Talqor v1.8 ("AI-Better") resolves both bottlenecks together while preserving **100% backward compatibility** with all valid v1.0–v1.7 programs and keeping explicit structural boundaries—mandatory `{ }` blocks and mandatory explicit `self.` member access.

## Decision

### 1. Progressive Short Declaration Keywords (Milestone 1A)

Talqor v1.8 introduces concise declaration forms while retaining every v1.0–v1.7 form with identical AST/HIR semantics:

- **Reserved keywords**: The lexer adds three hard keywords—`fn`, `struct`, and `enum`—alongside existing `self`, `class`, `iter`, `def`, `func`, and `structure`.
- **Functions and methods**:
  - `fn name(params) [-> T] { ... }` is equivalent to `def func name(params) [-> T] { ... }`.
  - `async fn name(params) [-> T] { ... }` is equivalent to `async def func name(params) [-> T] { ... }`.
  - Anonymous block functions accept `[async] fn (params) [-> T] { ... }` alongside `[async] def func (params) [-> T] { ... }`.
  - C ABI imports (ADR 0001) accept `extern "C" fn name(params) [-> T]` alongside `extern "C" def func name(params) [-> T];`.
- **Classes, structs, and generators**:
  - `class Name { ... }` is equivalent to `def class Name { ... }`.
  - `struct Name { ... }` is equivalent to `def structure Name { ... }`.
  - `iter name(params) [-> Extended.Iterator] { ... }` is equivalent to `def iter name(params) [-> Extended.Iterator] { ... }`.
- **Enums**:
  - `enum Name { VariantA, VariantB = 10, ... }` declares a nominal enumeration type whose variants may be separated by `,` or `StmtEnd` (`;` / newline), with optional trailing `,` or `;`.
  - Phase 1 (v1.8) lowers unit variants with sequential (`0, 1, ...`) or explicit integer discriminants as compile-time `int` (`i64`) discriminants accessed via `Name.VariantA`.
  - The AST reserves payload type lists (`Variant(T1, T2)`) on `ast::EnumVariant` for Phase 4 tagged unions; HIR rejects payload variants in v1.8 with a clear diagnostic.
- **Optional `new`-free construction**:
  - Calling a resolved `class` or `struct` type directly as `ClassName(args)` or `StructName(args)` lowers identically to `new ClassName(args)` or `new StructName(args)`. Named-field struct literals `StructName { x: 1, y: 2 }` remain unchanged.
- **Concise `class` / `struct` fields**:
  - Inside `class` and `struct` bodies, fields may omit `let` and write `x: T [= expr]` or `x = expr` (mutable field, identical to `let x: T [= expr]`), alongside explicit `let x [: T] [= expr]` and semantically immutable `const x: T [= expr]` / `const x = expr`. Fields terminate with `,` or `StmtEnd` (so single-line `struct Pair { a: int, b: float }` is valid).

### 2. Contextual Single-Token Type Names and Parameterized `list[T]` (Milestone 1A)

Short built-in type names are resolved contextually inside `TypeRef` positions and remain **ordinary `Identifier` tokens** in the lexer (except `vector`, which remains a keyword for `vector[...]` literals):

- Keeping `int`, `i64`, `float`, `f64`, `bool`, `str`, `string`, `list`, `vec`, `dict`, `tuple`, and `tensor` out of the lexer keyword table ensures that built-in conversion calls (`int(x)`, `float(x)`, `str(x)`), variable/parameter identifiers, and qualified v1.0–v1.7 type paths (`Const.bool`, `Dataset.list`, `Dataset.dict`, `Dataset.tuple`, `Number.int64`, `Character.string`) continue to lex and parse without breakage.
- Canonical short names and legacy equivalences:
  - `int`, `i64` <-> `Number.int64` (`TyKind::Int64`); fixed-width integer aliases (`i8`, `i16`, `i32`, `u8`, `u16`, `u32`, `u64`) map to the corresponding `Number.*` integer representation. Unsuffixed decimal integer literals default to 64-bit `int` (`i64`).
  - `float`, `f64` <-> `Number.float64` (`TyKind::Float64`); `f32` maps to `Number.float32`. Unsuffixed floating-point literals default to 64-bit `float` (`f64`).
  - `bool` <-> `Const.bool` (`TyKind::Bool`).
  - `str`, `string` <-> `Character.string` (`TyKind::String`).
  - `list[T]` -> homogeneous statically typed list (`TyKind::List(Box<TyKind>)`).
  - `list`, `Dataset.list` -> unparameterized list (`TyKind::List(Box::new(TyKind::Any))`) for 100% compatibility with legacy dynamic list code.
  - `vec`, `vector`, `Dataset.vector` -> `TyKind::Vector`.
  - `dict`, `Dataset.dict` -> `TyKind::Dict`.
  - `tuple`, `Dataset.tuple` -> `TyKind::Tuple`.
  - `tensor`, `Dataset.tensor`, `Extended.Tensor` -> `TyKind::Tensor`.
  - `T?` -> nullable wrapper (`TyKind::Nullable(Box<TyKind>)`).
- All qualified v1.0–v1.7 `Number.*`, `Character.*`, `Const.*`, `Dataset.*`, `Extended.*`, and `Exception.*` annotations remain valid and semantically identical.

### 3. Optional Semicolons and Deterministic Newline Disambiguation (Milestone 1A)

Simple statements terminate at `StmtEnd`, satisfied by an explicit `;`, a line break (`\n`) outside unclosed `(...)` or `[...]`, a closing `}` token ahead, or `EOF`. Multiple statements on a single line still require `;` between them.

To prevent multi-line expression ambiguity when `;` is omitted, the parser enforces four deterministic newline rules outside unclosed `(...)` / `[...]`:

1. **Bare `return`**: If a newline immediately follows `return`, the statement closes as a void `return;` rather than consuming the next line as a return value.
2. **Postfix `(` and `[`**: A `(` or `[` at the start of a new line begins a new statement (grouped expression, cast, tuple, or list literal) and never attaches to the previous line as a call or index suffix.
3. **Explicit casts `(T)(x)`**: In `(T)(x)`, the cast operand `(x)` must begin on the same line as `)`; a parenthesized expression on the following line starts a new statement.
4. **Leading unary `-`**: A `-` at the start of a new line begins a new unary-negation statement rather than continuing the preceding line as binary subtraction.

Inside unclosed parentheses `(...)` or brackets `[...]`, line breaks remain ordinary whitespace so multi-line argument lists, tuples, and list literals work naturally.

### 4. Control-Flow, Range, Compound Assignment, and List-Fill Ergonomics (Milestone 1A)

- **Optional outer parentheses and `else if`**: `if`, `elif`, `else if` (accepted as a direct synonym for `elif`), and `while` conditions do not require outer parentheses: `if x > 0 { ... } else if x == 0 { ... } else { ... }`. Parenthesized conditions `if (x > 0) { ... }` remain valid.
- **Header struct-literal disambiguation**: Unparenthesized `Ident { ... }` struct-literal parsing is disabled at the top level of `if`, `elif`, `else if`, `while`, and `for ... in <expr>` header expressions so the `{` opening the mandatory statement block is always unambiguous (`if flag { ... }`, `for x in items { ... }`). A struct literal inside a header expression is written in parentheses: `if (Config { ok: true }.ok) { ... }`.
- **Half-open integer ranges and optional `run`**:
  - Binary `..` constructs a half-open integer range `start..end` covering `[start, end)` with step `+1` (empty when `start >= end`).
  - The `run` keyword before `{` in `for` loops is optional: `for i in 0..n { ... }` and `for x in items { ... }` are equivalent to `for ... in ... run { ... }`.
  - `for i in start..end { ... }` lowers directly to an allocation-free scalar `HirStmt::ForRange` loop.
- **Compound assignments with single lvalue evaluation**:
  - `+=`, `-=`, `*=`, `/=`, `%=`, `<<=`, and `>>=` are supported on variable, member-field (`obj.field += v`), and index (`xs[i] += v`) targets.
  - For member and index targets, HIR/MIR evaluates the receiver object expression and index subexpression **exactly once** before reading the current slot, applying the binary operation, and writing back the updated value.
- **List repeat/fill `[val; n]`**:
  - `[val; n]` evaluates `val` once and non-negative integer length `n` (`int`) once, producing a `list[T]` (where `T` is `val`'s static type) of length `n` (`n < 0` raises/traps as an invalid negative length).
  - Per ADR 0011, when `val` is an ARC-managed pointer type (`str`, `class`, `list`, `dict`, `tuple`, `vector`, `tensor`, closure, task), each initialized slot retains its own owned ARC reference so subsequent slot overwrites or list destruction remain memory-safe.
- **Mandatory `{ }` blocks and mandatory explicit `self.`**:
  - All block constructs strictly require `{ ... }`; braceless single-statement bodies and significant-indentation blocks are forbidden.
  - Inside non-static `class` and `struct` methods, reading/writing instance fields and calling instance methods strictly require `self.<member>`. Unqualified identifiers resolve only through lexical locals, module globals, and imports—never implicitly to instance members.

### 5. Local, Field, and Simple Non-Recursive Return Type Inference (Milestone 1A & 1B)

- **Local and module variable inference**: When `: TypeRef` is omitted on `let`, `const`, `global`, or `local`, HIR infers the binding's `TyKind` from its initializer expression (`let count = 0` -> `int`, `let lr = 0.001` -> `float`, `let pts = [Point(0.0, 0.0)]` -> `list[Point]`). An empty list literal without an annotation (`let xs = []`) defaults to `list[any]` or should be annotated (`let xs: list[int] = []`) when static element typing is desired.
- **Class and struct field inference**: When `: TypeRef` is omitted on a `class` or `struct` field (`x = 0.0`, `let n = 0`, `const tag = "v1"`), HIR infers the field's static type from its default initializer expression during declaration collection. Omitting both `: TypeRef` and `= expr` is a compile-time error.
- **Simple non-recursive return type inference**: When `-> TypeRef` is omitted on a `fn` or method (other than `_init`, which always returns `Void`):
  - If the function body (excluding nested closures) contains no `return expr` statement, its return type is `TyKind::Void`.
  - If the body contains one or more `return expr` statements whose types do not depend recursively on the function's own unannotated signature, HIR unifies all returned expression types to infer the return `TyKind` (supporting numeric `int -> float` promotion and `T` + `none` -> `T?`).
  - Mixing `return expr` and bare `return` in the same function, returning incompatible types, or calling an unannotated function recursively before its return type is known produces a compile-time diagnostic at the offending `Span`.

### 6. Typed HIR Architecture and Removal of `thread_local!` Side-Tables (Milestone 1B)

`crates/talqor/src/hir/mod.rs` replaces erased tags and global side-tables with lexically scoped, structured static types:

- **Eliminate `VAR_CLASS_MAP` and `PENDING_CLOSURES`**: Both `thread_local!` statics are removed. Lexical scopes (`Vec<HashMap<String, TyKind>>`) and pending lifted closures (`Vec<HirFunction>`) are owned fields on the `HirLowerer` instance, making HIR lowering pure, deterministic, re-entrant, and safe for multi-threaded compilation and tooling.
- **Structured `TyKind`**: `TyKind` derives `Clone, PartialEq, Eq, Hash` and carries structural type parameters directly:
  - `TyKind::List(Box<TyKind>)`: homogeneous typed list `list[T]`.
  - `TyKind::Any`: dynamic/unparameterized element marker used by legacy `Dataset.list` / bare `list` (`TyKind::List(Box::new(TyKind::Any))`).
  - `TyKind::Class(String)`: nominal `class` or `struct` identity (replacing erased `TyKind::Object` for all statically known user types; `ClassInfo.is_structure` distinguishes value vs reference semantics).
  - `TyKind::Nullable(Box<TyKind>)`: explicit `T?` nullability representation in HIR.
  - Existing primitive and runtime variants (`Int64`, `Float64`, `Bool`, `String`, `None`, `Void`, `Tuple`, `Dict`, `Vector`, `Closure`, `Iterator`, `Exception`, `Task`, `PyObject`, `Tensor`) remain intact, and `TyKind::tag(&self)` / `TyKind::is_pointer(&self)` project structured HIR types cleanly onto the v1.7 MIR/ARC ABI tags.
- **Compositional static class and element propagation**: Because every `HirExpr` computes a full `TyKind` via `HirExpr::ty(&self)`, member and element access compose across arbitrary nesting depths:
  - Chained fields (`a.b.c`): `a` (`TyKind::Class("A")`) resolves `.b` to `(idx_b, TyKind::Class("B"))`, which immediately resolves `.c` on `B`.
  - Chained method calls (`a.f().g()`): `a.f()` carries return type `TyKind::Class("B")`, dispatching `.g()` directly to `B__g`.
  - Indexed class elements (`xs[i].x`): `xs` (`TyKind::List(Box::new(TyKind::Class("Point")))`) yields `HirExpr::IndexGet` with element type `TyKind::Class("Point")`, statically resolving `.x` and `.norm2()` on the element.

### 7. Table-Driven Intrinsics, `ExprKind::Cast`, and Fail-Fast `Span` Diagnostics (Milestone 1B)

- **Table-driven `lower_stdlib_intrinsic`**: The monolithic `match` over stdlib math/string/container/IO/tensor/Python helpers is refactored into a declarative intrinsic descriptor table encoding function name, arity, argument validation/coercion policy (such as `int -> float` widening for unary/binary math intrinsics), optional feature gates (`python`), runtime C ABI target symbol, and result `TyKind`.
- **First-class `ExprKind::Cast` lowering**: Explicit casts `(TypeRef)(expr)` lower uniformly in HIR:
  - Numeric casts between `int` and `float` (`IntCastCall` / `FloatCastCall`, plus no-op identity casts).
  - String conversion `(str)(expr)` (`StrCall` / `StrFromBoolCall`).
  - Nullable widening `(T?)(expr)` and compatible nominal identity casts.
  - Forbidden casts (e.g., between unrelated classes/structs, or `list` <-> `vector`) emit a static error at the cast expression's `Span`.
- **Fail-fast static diagnostics with exact `Span`**: Every AST and HIR error—undeclared variable, unqualified instance member access, unknown field or method on `TyKind::Class(C)`, `@private` visibility violation, argument count/type mismatch, invalid assignment or `none` into non-nullable `T`, non-boolean `if`/`while` condition, or conflicting inferred return types—records a `Diagnostic::error` with the exact source `Span` (never `Span::dummy()`). Compilation halts immediately after HIR if `DiagnosticBag::has_errors()` is true, preventing cascading bogus errors in MIR or codegen.

## Grammar Change

```ebnf
StmtEnd        = ";" | <Newline> | <Lookahead "}"> | <EOF> ;

TopLevelDecl   = ImportDecl
               | ExportDecl
               | VarDeclStmt
               | FunctionDecl
               | IteratorDecl
               | ExternDecl
               | ClassDecl
               | StructureDecl
               | EnumDecl
               | Stmt
               ;

FnHead         = "fn" | "def", "func" ;
IterHead       = "iter" | "def", "iter" ;
ClassHead      = "class" | "def", "class" ;
StructHead     = "struct" | "def", "structure" ;

FunctionDecl   = { Annotation }, [ "async" ], FnHead, Identifier,
                 "(", [ ParamList ], ")", [ "->", TypeRef ], Block ;

IteratorDecl   = { Annotation }, IterHead, Identifier,
                 "(", [ ParamList ], ")", [ "->", TypeRef ], Block ;

ExternDecl     = "extern", StringLit, FnHead, Identifier,
                 "(", [ ParamList ], ")", [ "->", TypeRef ], StmtEnd ;

ClassDecl      = { Annotation }, ClassHead, Identifier, "{", { ClassMember }, "}" ;
StructureDecl  = { Annotation }, StructHead, Identifier, "{", { StructureMember }, "}" ;

FieldEnd       = "," | StmtEnd ;

FieldDecl      = { Annotation }, [ "let" | "const" ], Identifier,
                 ( ":", TypeRef, [ "=", Expr ] | "=", Expr ),
                 FieldEnd ;

EnumDecl       = { Annotation }, "enum", Identifier, "{",
                 { EnumVariant, FieldEnd },
                 "}" ;
EnumVariant    = Identifier, [ "(", [ TypeRef, { ",", TypeRef }, [ "," ] ], ")" ], [ "=", Expr ] ;

AssignStmt     = AssignTarget, AssignOp, Expr, StmtEnd ;
AssignOp       = "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "<<=" | ">>=" ;

IfStmt         = "if", CondHeader, Block,
                 { ( "elif" | "else", "if" ), CondHeader, Block },
                 [ "else", Block ] ;
WhileStmt      = "while", CondHeader, Block ;
ForStmt        = "for", Identifier, "in", HeaderExpr, [ "run" ], Block ;
CondHeader     = "(", Expr, ")" | HeaderExpr ;

CompareExpr    = RangeExpr, { ( "<" | ">" | "<=" | ">=" ), RangeExpr } ;
RangeExpr      = BitOrExpr, [ "..", BitOrExpr ] ;

ListLiteral    = "[", [ Expr, { ",", Expr }, [ "," ] ], "]"
               | "[", Expr, ";", Expr, "]" ;

TypeRef        = QualifiedType, [ "[", TypeRef, { ",", TypeRef }, "]" ], [ "?" ] ;
QualifiedType  = Identifier, { ".", Identifier } ;
```

(`HeaderExpr` is `Expr` with top-level unparenthesized `Ident { ... }` struct literals disabled so the following `{` unambiguously begins `Block`.)

## Consequences

### Good

- **Dramatically lower token and cognitive overhead**: Idiomatic Talqor programs shrink by 25–40% in token count (`fn`, `struct`, `int`, `float`, `str`, `bool`, `list[T]`, optional `;`, optional condition parens, `0..n`, `+=`, `[val; n]`) while staying explicit and readable for both humans and LLMs.
- **Zero migration cliff**: 100% of existing v1.0–v1.7 tests, benchmarks, stdlib modules, and user scripts continue to compile without edits.
- **Compositional static safety**: Chained member access (`a.b.c`), method chains (`a.f().g()`), and typed container elements (`xs[i].x` on `list[Point]`) resolve statically at compile time with exact source spans.
- **Thread-safe, modular HIR**: Removing `VAR_CLASS_MAP` and `PENDING_CLOSURES` eliminates cross-test and cross-function state leaks and unblocks multi-threaded compilation and language-server analysis.
- **Maintainable stdlib intrinsic surface**: Adding or auditing stdlib intrinsics becomes a single table entry instead of multi-branch manual plumbing.

### Costs

- `fn`, `struct`, and `enum` become reserved keywords and can no longer be used as variable, function, or field identifiers.
- `TyKind` is no longer `Copy` (`Box<TyKind>` and `String` require `.clone()` at HIR->MIR boundaries), adding minor compile-time heap traffic during HIR lowering with zero runtime cost in generated native code.
- Parser complexity increases moderately to track newline boundaries for `StmtEnd` disambiguation and `HeaderExpr` struct-literal suppression.

## Rejected Alternatives

- **Making `int`, `float`, `bool`, `str`, `list`, `vec`, `dict`, `tuple`, `tensor` hard lexer keywords**: Rejected because `int(x)`, `float(x)`, and `str(x)` are core built-in conversion calls and `Const.bool`, `Dataset.list`, `Dataset.dict`, and `Dataset.tuple` use those exact segment names after `.`. Contextual `TypeRef` resolution achieves short syntax with zero ecosystem breakage.
- **Whitespace-significant blocks or optional `{ }` on single-line branches**: Rejected because mandatory `{ }` eliminates dangling-`else` hazards and prevents indentation corruption during automated LLM edits and merges.
- **Implicit `self` lookup for unqualified field/method names inside methods**: Rejected because implicit `this`/`self` lookup silently couples method bodies to field additions and shadows module-level functions; requiring `self.<member>` keeps side effects locally visible.
- **Global Hindley-Milner signature inference**: Rejected because cross-function unification produces non-local error spans and slows incremental checking; local, field, and non-recursive return inference delivers the ergonomic benefits with strictly local diagnostics.
- **Global type-interning arena to keep `TyKind: Copy` in v1.8**: Rejected for v1.8 because introducing a shared arena would re-introduce cross-module context plumbing right as `thread_local!` globals are removed; structural `TyKind` keeps `HirModule` self-contained.

## Open Questions (deferred)

1. Lowering and runtime tag representation for Phase 4 payload tagged-union `enum` variants (`Variant(T1, T2)`) and exhaustive `match` expressions.
2. Extending static container element parameters beyond `list[T]` to `dict[K, V]`, `tuple[T1, T2, ...]`, and typed `tensor[dtype, shape]` annotations.
3. User-defined generic functions and generic `class` / `struct` definitions (`fn map[T, U](...)`).
4. Inclusive range syntax (`..=`) and custom range stride syntax if needed beyond `range(start, stop, step)`.

## References

- `docs/spec/grammar.md`
- `docs/spec/semantics.md`
- `docs/adr/0001-c-abi-extern-declarations.md`
- `docs/adr/0011-owned-runtime-values.md`
- `docs/tech/architecture.md`
- `docs/tech/2.0-ai-roadmap.md`
