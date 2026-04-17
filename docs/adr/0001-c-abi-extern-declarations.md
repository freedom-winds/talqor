# ADR 0001: C ABI `extern` Function Declarations

- Status: Accepted
- Classification: v1-core
- Date: 2026-04-11

## Context

Phase 3 of the v1 boundary mandates C ABI interoperability. The tech route
document (section 12.1) calls for `extern "C"` import / export as the only
formally stable native interop boundary in v1.

The language grammar specification `docs/spec/grammar.md` does not currently
define `extern`, nor does the keyword appear in section 1.4 (reserved
keywords). A grammar and token change is therefore required.

## Decision

Introduce a new top-level declaration `ExternDecl` for importing C functions
from the host environment, with the following properties:

1. A new reserved keyword `extern`.
2. Calling convention is specified as a string literal immediately after
   `extern`. v1 only accepts `"C"`. Future ABIs (e.g. `"system"`, `"stdcall"`)
   may be added without breaking existing programs.
3. The declaration re-uses the existing `FunctionDecl` head (`def func ...`)
   but replaces the body with a terminating semicolon. The function name in
   Talqor source is also the external C symbol name. (Symbol renaming via a
   future `@extern_name("...")` annotation is left for a later ADR.)
4. Extern functions participate in the normal name resolution / call path.
   They are declared in Cranelift with `Linkage::Import`, identical to how
   runtime intrinsics are handled today.
5. Parameter and return types are restricted in v1 to:
   - `Number.int32`, `Number.int64`
   - `Number.float32`, `Number.float64`
   - `Character.string` (passes the heap-String pointer; external C code must
     treat it as an opaque pointer — direct C-string interop is deferred)
   - `Const.bool` (lowered to i64)
   - `Void` (no return)
   Aggregate types, nullable types, tuples, and Talqor objects cannot cross
   the extern boundary in v1.
6. JIT symbol resolution uses the existing `JITBuilder::symbol_lookup_fn`
   escape hatch to resolve unknown symbols via the running process's symbol
   table. On Windows this goes through `GetModuleHandleA(NULL)` +
   `GetProcAddress`; on Unix this uses `dlsym(RTLD_DEFAULT, name)`.
7. AOT object files declare extern functions as import symbols; the system
   linker resolves them automatically against the C runtime / user libraries
   passed via `-l` flags (v1 does not yet expose `-l` from `talqor build`,
   but the plumbing is in place for Phase 3.5).

## Grammar Change

```ebnf
TopLevelDecl = ImportDecl
             | ExportDecl
             | VarDeclStmt
             | FunctionDecl
             | ExternDecl           (* NEW *)
             | ClassDecl
             | StructureDecl
             ;

ExternDecl   = "extern", StringLit, "def", "func", Identifier,
               "(", [ ParamList ], ")",
               [ "->", TypeRef ],
               ";" ;
```

Reserved-keyword list (section 1.4) gains `extern`.

## Rationale

Alternatives considered:

- **`@direct` annotation.** Already defined in the grammar for low-level
  stdlib work, but its intent per section 11.3 is "directly enter the
  low-level code-generation path without being wrapped as a standard
  `Extended.Function` object" — this is about bypassing the object wrapper,
  not declaring a foreign symbol. Mixing the two intents would tangle
  semantics.
- **`@extern("name")` annotation with argument.** Would require teaching
  annotations to carry arguments, which is a larger grammar change with
  ripple effects on `@private` / `@static` / `@direct`. Rejected.
- **Pure-magic name prefixes** (e.g. names starting with `c_` are external).
  Implicit, non-greppable, and cannot encode ABI choice. Rejected.

The chosen syntax mirrors Rust's familiar form, is locally scoped, and adds
exactly one token to the keyword set.

## Consequences

- `extern` becomes a hard keyword. Any user code (including existing stdlib
  files) that uses `extern` as an identifier will fail to parse. A repo-wide
  check at ADR time shows no such uses.
- Parser, lexer, AST, HIR, MIR lowering, and codegen all gain an `Extern`
  path. Formatter, LSP, and syntax tooling will need updates when touched —
  tracked in Phase 5.
- v1 diagnostics must reject non-`"C"` ABI strings with an actionable error.
- Extern signatures do not support default parameter values, variadic
  parameters, or keyword arguments in v1. These are syntactically rejected
  at parse time.
- Exceptions may not propagate across the extern boundary (per semantics
  section 10). Calling an extern function from within a `try` block is
  allowed, but the extern function itself cannot `raise` into Talqor code.
  This mirrors the existing runtime-intrinsic contract and does not need new
  enforcement.

## Open Questions (deferred)

1. Symbol renaming via `@extern_name("...")` for mangled or platform-specific
   symbols.
2. `extern "C" export` for publishing Talqor functions as C entry points —
   useful for embedding Talqor as a library. Tracked for Phase 3.5.
3. Passing Talqor `structure` types with explicit layout through extern. The
   semantics spec reserves this, but the mechanism is not defined yet.
4. Variadic C functions (`printf`-style). Deferred until after basic extern
   is in production.

## Classification

v1-core. Required for Phase 3 C ABI interoperability milestone.
