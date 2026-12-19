# Talqor Language Grammar Specification (v1.8 Edition)

## 0. Document Scope

This document defines the **formal grammar** and **parsing boundaries** of Talqor v1 (through v1.8 "AI-Better").
The goals are:

1. the grammar can be parsed unambiguously by a hand-written Lexer / Parser;
2. the grammar is consistent with the object model, static HIR type system, runtime, and MIR design;
3. all grammar and calling rules frozen in v1.0–v1.7 remain **100% backward compatible** alongside the progressive short syntax and performance primitives introduced in v1.8 (ADR 0012 and ADR 0013).

This document describes only **language-level grammar and visible semantics**. It does not discuss compiler implementation details.

---

## 1. Notation and Conventions

### 1.1 Writing Conventions

- `<>`: grammar placeholder
- `[]`: optional
- `{}`: repeated zero or more times (used in EBNF)
- `|`: alternative branch
- `"`: literal terminal
- `;`: optional terminator of a simple statement (`StmtEnd`: satisfied by `;`, a line break outside unclosed `(...)` / `[...]`, lookahead `}`, or `EOF`; required when separating multiple statements on the same line)
- `{ ... }`: mandatory code block (braceless single-statement bodies and indentation-only blocks are forbidden)
- `//`: single-line comment
- `/* ... */`: multi-line comment

### 1.2 Case Sensitivity

Talqor keywords are case-sensitive.
For example, `fn`, `def`, `class`, `struct`, and `let` are keywords, while `Fn`, `Def`, `Class`, `Struct`, and `Let` are not.

### 1.3 Identifiers

Identifier rules:

```ebnf
Identifier = (Letter | "_"), { Letter | Digit | "_" } ;
Letter     = "A"…"Z" | "a"…"z" ;
Digit      = "0"…"9" ;
```

The following names are reserved for the compiler and runtime and may not be user-defined as top-level symbols with the same names:

- `_init`
- `_type`
- `_func`
- `_is_static`
- `_is_private`

### 1.4 Keywords

```text
const let global local weak
from import as strict loose export extern
if elif else match for while run in break continue
def func fn class structure struct enum return new self
async await yield iter
try except finally raise giveup
and or not
true false none
vector
```

Contextual type names (`int`, `i64`, `float`, `f64`, `bool`, `str`, `string`, `list`, `vec`, `dict`, `tuple`, `tensor`, and fixed-width integer/float aliases such as `i8`, `i16`, `i32`, `u8`, `u16`, `u32`, `u64`, `f32`) are **not** reserved keywords in the lexer. They lex as ordinary `Identifier` tokens and are recognized in `TypeRef` grammar positions so built-in conversion calls (`int(x)`, `float(x)`, `str(x)`) and qualified v1.0–v1.7 type paths (`Const.bool`, `Dataset.list`, `Dataset.dict`, `Dataset.tuple`) remain valid.

### 1.5 Comments

```talqor
// single-line comment

/* multi-line comment */
```

### 1.6 Statement Termination (`StmtEnd`) and Newline Disambiguation

Simple statements end at `StmtEnd`, which is satisfied by:

1. an explicit semicolon `;`;
2. a line break (`\n`) occurring outside unclosed parentheses `(...)` or brackets `[...]`;
3. a closing brace `}` immediately ahead (for the final statement in a block);
4. end of file (`EOF`).

Multiple statements written on the same line must be separated by `;`. Inside unclosed `(...)` or `[...]`, line breaks are treated as ordinary whitespace.

To guarantee unambiguous parsing when `;` is omitted across lines, four newline disambiguation rules apply outside unclosed `(...)` / `[...]`:

1. **Bare `return`**: If a line break immediately follows `return`, it parses as a void `return;` and never consumes the next line's expression.
2. **Postfix `(` and `[`**: A leading `(` or `[` after a line break starts a new statement (grouped expression, cast, tuple, or list literal) rather than continuing the previous line as a call or index suffix.
3. **Explicit casts `(T)(x)`**: The operand `(x)` of a cast `(T)(x)` must appear on the same line as `(T)`; a parenthesized expression on the next line starts a new statement.
4. **Leading unary `-`**: A leading `-` after a line break starts a new unary-negation statement rather than continuing the previous line as binary subtraction.

---

## 2. Type System

## 2.1 Type Overview

The system types of Talqor v1 are organized into six built-in categories (`Number`, `Character`, `Exception`, `Dataset`, `Extended`, `Const`) and concise v1.8 single-token contextual type names that resolve to the exact same static and runtime types:

| Short Type (v1.8) | Legacy / Qualified Equivalent (v1.0–v1.7) | Description |
|---|---|---|
| `int`, `i64` | `Number.int64` | 64-bit signed integer (default integer literal type) |
| `i8`, `i16`, `i32`, `u8`, `u16`, `u32`, `u64` | `Number.int8` … `Number.uint64` | Fixed-width signed / unsigned integer aliases |
| `float`, `f64` | `Number.float64` | 64-bit IEEE-754 float (default float literal type) |
| `f32` | `Number.float32` | 32-bit IEEE-754 float alias |
| `bool` | `Const.bool` | Boolean (`true` / `false`) |
| `str`, `string` | `Character.string` | UTF-8 ARC-managed string |
| `list[T]` | *(new in v1.8)* | Statically typed homogeneous mutable list of `T` |
| `list` | `Dataset.list` | Unparameterized mutable list (`list[any]`) |
| `vec`, `vector` | `Dataset.vector` | Homogeneous numeric vector |
| `dict` | `Dataset.dict` | Key-value dictionary mapping |
| `tuple` | `Dataset.tuple` | Fixed-length ordered tuple |
| `tensor` | `Dataset.tensor`, `Extended.Tensor` | Multi-dimensional native tensor |
| `fn(T1, ...) -> R` | `Extended.Function` *(erased)* | Statically typed first-class function / closure value (omitting `-> R` denotes `void`; nullable form is `(fn(T1, ...) -> R)?`) |
| `T?` | `T?` | Nullable `T` (permits `T` or `none`) |

Users may not create new built-in categories, but they may create:

- user-defined classes (`class` / `def class`)
- user-defined structures (`struct` / `def structure`)
- user-defined enumerations (`enum`)
- user-defined functions (`fn` / `def func`)
- user-defined async functions (`async fn` / `async def func`)
- user-defined generator functions (`iter` / `def iter`)

## 2.2 Number

```text
Number.int8
Number.uint8
Number.int16
Number.uint16
Number.int32
Number.uint32
Number.int64
Number.uint64
Number.float16
Number.float32
Number.float64
Number.decimal128
Number.decimal256
Number.high1024
Number.high4096
Number.highauto
Number.ZERO
Number.NAN
Number.INF
Number.NINF
Number.none
```

Notes:

- `Number.ZERO / NAN / INF / NINF` are reserved constant names in the built-in numeric constant family;
- `Number.highauto` is allowed only for compiler-internal inference and may not be specified explicitly by the user as a literal suffix;
- `Number.none` is the null constant of the Number category, used only in explicit type-system scenarios, and is not equivalent to the bare literal `none`.

## 2.3 Character

```text
Character.char
Character.string
Character.document
Character.none
```

## 2.4 Exception

```text
Exception.Exception
Exception.Error
Exception.none
```

## 2.5 Dataset

```text
Dataset.dict
Dataset._auto_dict
Dataset.list
Dataset._auto_list
Dataset.tuple
Dataset._auto_tuple
Dataset.vector
Dataset.tensor
Dataset.none
```

Short equivalents: `dict`, `list[T]`, `list`, `tuple`, `vec` (or `vector`), and `tensor`.

## 2.6 Extended

```text
Extended.Class
Extended.Function
Extended.Structure
Extended.AsyncTask
Extended.Iterator
Extended.Tensor
Extended.none
```

Notes:

- this is a runtime object classification and does not mean that all objects under Extended must share the same layout;
- `class` instances, closure objects, and async task objects all belong to the heap-object system;
- at the language level, `struct` (`structure`) is a value-type structure and is classified at runtime as `Extended.Structure`, while its **value semantics** remain distinct from `class`.

## 2.7 Const

```text
Const.bool
Const.none
```

Literals:

- `true`: `bool` (`Const.bool`)
- `false`: `bool` (`Const.bool`)
- `none`: `Const.none`

Notes:

- the Boolean type is uniformly `bool` (`Const.bool`);
- `true` / `false` are not treated as independent types;
- the bare literal `none` always denotes `Const.none`;
- category-prefixed `Number.none` / `Character.none` / `Dataset.none` / `Extended.none` / `Exception.none` are explicit category null constants.

## 2.8 User Types

Users may define:

- `class <Name> [: <Base>] { ... }` (or `def class <Name> [: <Base>] { ... }`)
- `struct <Name> { ... }` (or `def structure <Name> { ... }`)
- `enum <Name> { ... }` (unit enums with integer discriminants and closed tagged-union payload enums)

User-defined types may appear as type names in:

- variable declarations
- parameter declarations (including type arguments such as `list[Point]`)
- return type declarations
- field declarations
- explicit casts and nullable annotations (`Point?`)

---

## 3. Literals

## 3.1 Numeric Literals

### 3.1.1 Integer Literals

```talqor
0
123
0b1010
0xFF
42i8
255u8
1024i32
18446744073709551615u64
```

### 3.1.2 Floating-Point Literals

```talqor
3.14
2.0f32
1.0f64
1.234d128
0.333d256
```

### 3.1.3 High-Precision Literals

```talqor
1.234h1024
3.1415926535h4096
```

### 3.1.4 Default Inference Rules

If the user does not write a literal width suffix:

- an unsuffixed decimal, binary (`0b`), or hexadecimal (`0x`) integer without a decimal point defaults to 64-bit signed `int` (`i64` / `Number.int64`), and narrows or widens to an explicitly annotated target integer/float type if representable;
- an unsuffixed literal with a decimal point or scientific notation defaults to 64-bit floating point `float` (`f64` / `Number.float64`);
- an explicit width suffix (`i8`, `u8`, `i32`, `u64`, `f32`, `f64`, `d128`, `h1024`, etc.) selects the corresponding `Number.*` type directly;
- internal placeholder types (such as `Number.highauto` or `Dataset._auto_*`) are compiler-internal only and are not user-writable types.

## 3.2 Character Literals

```talqor
'a'
'\n'
'\t'
```

The type is `Character.char`.

## 3.3 String Literals

```talqor
"hello"
"line1\nline2"
```

The type is `Character.string`.

If a string is known at compile time and its length exceeds the `Character.document` threshold, the compiler may promote it to `Character.document`; this behavior does not affect the grammar.

## 3.4 Boolean and Null Literals

```talqor
true
false
none
```

---

## 4. Operators

## 4.1 Complete Set of Operators

### 4.1.1 Arithmetic Operators

- `+`
- `-`
- `*`
- `/`
- `%`
- `^`  (power)

### 4.1.2 Comparison Operators

- `<`
- `>`
- `<=`
- `>=`
- `==`
- `!=`
- `===`

Notes:

- `==`: value equality
- `===`: both type and value equality

### 4.1.3 Boolean Operators

- `&&`: logical AND
- `||`: logical OR
- `!`: logical NOT

Operands are required to be `Const.bool`, and `&&` / `||` use short-circuit evaluation.

### 4.1.4 Bitwise Operators

- `&`: bitwise AND
- `|`: bitwise OR
- `^^`: bitwise XOR
- `~`: bitwise NOT
- `<<`: left shift
- `>>`: right shift

Operands are required to be integer Number types.

### 4.1.5 Range, Assignment, and Structural Operators

- `..`: half-open integer range (`start..end`, covering `[start, end)` with step `+1`)
- `=`: assignment
- `+=`, `-=`, `*=`, `/=`, `%=`, `<<=`, `>>=`: compound assignment operators (single evaluation of lvalue receiver and index)
- `.`: member access
- `:`: type annotation, slice separator, key-value / struct-field separator
- `;`: statement terminator, list repeat separator (`[val; n]`)
- `->`: return type declaration
- `=>`: single-expression shorthand for anonymous functions
- `@`: annotation
- `...`: variadic-argument collection / argument expansion
- `[]`: indexing, slicing, list literals, and type arguments (`list[T]`)
- `()`: calls, explicit casts `(T)(x)`, tuples, and grouping

## 4.2 Keyword-Form Logical Operators

- `and` is equivalent to `&&`
- `or` is equivalent to `||`
- `not` is equivalent to `!`

They are **grammar-level aliases** with exactly the same semantics.

## 4.3 Precedence and Associativity

From high to low:

| Level | Operator/Form | Associativity |
|---|---|---|
| 1 | `()` call, `[]` index/slice, `.` member access | Left-associative |
| 2 | `(T)(x)` cast, `await`, unary `!` (`not`), `~`, unary `-` | Right-associative |
| 3 | `^` (power) | Right-associative |
| 4 | `*`, `/`, `%` | Left-associative |
| 5 | `+`, `-` | Left-associative |
| 6 | `<<`, `>>` | Left-associative |
| 7 | `&` | Left-associative |
| 8 | `^^` | Left-associative |
| 9 | `\|` | Left-associative |
| 10 | `..` (half-open integer range) | Non-associative |
| 11 | `<`, `>`, `<=`, `>=` | Left-associative |
| 12 | `==`, `!=`, `===` | Left-associative |
| 13 | `&&`, `and` | Left-associative |
| 14 | `\|\|`, `or` | Left-associative |
| 15 | `=>` (only in anonymous-function grammar positions) | Right-associative |
| 16 | `=`, `+=`, `-=`, `*=`, `/=`, `%=`, `<<=`, `>>=` | Right-associative |

## 4.4 Evaluation Order

Talqor v1 specifies for all expressions:

1. subexpressions are evaluated from left to right;
2. except for `&&` / `||`, code must not depend on unspecified evaluation order;
3. `&&` / `||` must short-circuit;
4. function arguments are fully evaluated from left to right before the call;
5. the “name binding” of named arguments is completed during parsing, while value expressions are still evaluated in written order.

---

## 5. Lexical and Expression Grammar

## 5.1 Top-Level EBNF

```ebnf
Program        = { TopLevelDecl } ;

StmtEnd        = ";" | <Newline> | <Lookahead "}"> | <EOF> ;

TopLevelDecl   = ImportDecl
               | ExportDecl
               | ExportConstDecl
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

ExternDecl     = "extern", StringLit, FnHead, Identifier,
                 "(", [ ParamList ], ")",
                 [ "->", TypeRef ],
                 StmtEnd ;

ImportDecl     = "from", ModulePath, [ ImportMode ], "import", ImportList, [ "as", Identifier ], StmtEnd
               | "import", ModulePath, [ "as", Identifier ], StmtEnd
               ;

ImportMode     = "strict" | "loose" ;

ImportList     = Identifier, { ",", Identifier } | "*" ;

ExportDecl      = "export", ExportItem, { ",", ExportItem }, StmtEnd ;
ExportItem      = Identifier ;
ExportConstDecl = "export", "const", Identifier, [ ":", TypeRef ], "=", Expr, StmtEnd ;

ModulePath     = Identifier, { ".", Identifier } ;
```

## 5.2 Statement EBNF

```ebnf
Stmt           = VarDeclStmt
               | AssignStmt
               | ExprStmt
               | IfStmt
               | MatchStmt
               | WhileStmt
               | ForStmt
               | BreakStmt
               | ContinueStmt
               | ReturnStmt
               | YieldStmt
               | TryStmt
               | RaiseStmt
               | GiveupStmt
               | Block
               ;

Block          = "{", { Stmt }, "}" ;

VarDeclStmt    = VarDeclHead, Identifier, [ ":", TypeRef ], [ "=", Expr ], StmtEnd ;
VarDeclHead    = ( "let" | "const" ), [ "weak" ]
               | "weak"
               | "global"
               | "local"
               ;

AssignStmt     = AssignTarget, AssignOp, Expr, StmtEnd ;
AssignOp       = "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "<<=" | ">>=" ;
AssignTarget   = Identifier
               | MemberExpr
               | IndexExpr
               ;

ExprStmt       = Expr, StmtEnd ;

CondHeader     = "(", Expr, ")" | HeaderExpr ;

IfStmt         = "if", CondHeader, Block,
                 { ( "elif" | "else", "if" ), CondHeader, Block },
                 [ "else", Block ] ;

MatchStmt      = "match", HeaderExpr, "{",
                 { MatchStmtArm, [ "," | ";" ] },
                 "}" ;
MatchStmtArm   = MatchPattern, "=>", ( Block | Stmt ) ;

MatchExpr      = "match", HeaderExpr, "{",
                 { MatchExprArm, [ "," | ";" ] },
                 "}" ;
MatchExprArm   = MatchPattern, "=>", Expr ;

MatchPattern   = "_"
               | Identifier, ".", Identifier, [ "(", [ MatchBinding, { ",", MatchBinding }, [ "," ] ], ")" ]
               | [ "-" ], IntLit
               | [ "-" ], FloatLit
               | BoolLit
               | StringLit
               | "none"
               ;
MatchBinding   = "_" | Identifier ;

WhileStmt      = "while", CondHeader, Block ;

ForStmt        = "for", Identifier, "in", HeaderExpr, [ "run" ], Block ;

BreakStmt      = "break", StmtEnd ;
ContinueStmt   = "continue", StmtEnd ;

ReturnStmt     = "return", [ Expr ], StmtEnd ;
YieldStmt      = "yield", Expr, StmtEnd ;

TryStmt        = "try", Block,
                 { "except", "(", TypeRef, [ Identifier ], ")", Block },
                 [ "finally", Block ] ;

RaiseStmt      = "raise", Expr, StmtEnd ;
GiveupStmt     = "giveup", Expr, StmtEnd ;
```

Note: `HeaderExpr` is identical to `Expr` except that top-level unparenthesized struct literals (`QualifiedType { ... }`) are disallowed so that `{` unambiguously begins the statement `Block` or `match` body (`if flag { ... }`, `match val { ... }`, `while active { ... }`, `for x in items { ... }`). To write a struct literal inside a control-flow header, enclose it in parentheses.

## 5.3 Expression EBNF (Abstract Layer)

```ebnf
Expr               = AssignmentExpr ;

AssignmentExpr     = LambdaExpr
                   | AssignableExpr, AssignOp, AssignmentExpr
                   ;

LambdaExpr         = OrExpr
                   | LambdaParamList, "=>", Expr
                   ;

OrExpr             = AndExpr, { ( "||" | "or" ), AndExpr } ;
AndExpr            = EqualityExpr, { ( "&&" | "and" ), EqualityExpr } ;
EqualityExpr       = CompareExpr, { ( "==" | "!=" | "===" ), CompareExpr } ;
CompareExpr        = RangeExpr, { ( "<" | ">" | "<=" | ">=" ), RangeExpr } ;
RangeExpr          = BitOrExpr, [ "..", BitOrExpr ] ;
BitOrExpr          = BitXorExpr, { "|", BitXorExpr } ;
BitXorExpr         = BitAndExpr, { "^^", BitAndExpr } ;
BitAndExpr         = ShiftExpr, { "&", ShiftExpr } ;
ShiftExpr          = AddExpr, { ( "<<" | ">>" ), AddExpr } ;
AddExpr            = MulExpr, { ( "+" | "-" ), MulExpr } ;
MulExpr            = PowExpr, { ( "*" | "/" | "%" ), PowExpr } ;
PowExpr            = UnaryExpr, [ "^", PowExpr ] ;

UnaryExpr          = PostfixExpr
                   | ( "!" | "not" | "~" | "-" ), UnaryExpr
                   | "await", UnaryExpr
                   | "(", TypeRef, ")", "(", Expr, ")"
                   ;

PostfixExpr        = PrimaryExpr, { PostfixSuffix } ;
PostfixSuffix      = CallSuffix | IndexSuffix | MemberSuffix ;

CallSuffix         = "(", [ ArgumentList ], ")" ;
IndexSuffix        = "[", SliceOrIndex, "]" ;
MemberSuffix       = ".", Identifier ;

PrimaryExpr        = Literal
                   | Identifier
                   | "self"
                   | "new", TypeRef, "(", [ ArgumentList ], ")"
                   | StructLiteral
                   | "(", Expr, ")"
                   | ListLiteral
                   | TupleLiteral
                   | DictLiteral
                   | VectorLiteral
                   | AnonymousFunction
                   | MatchExpr
                   ;

AnonymousFunction  = [ "async" ], FnHead, "(", [ ParamList ], ")", [ "->", TypeRef ], Block ;
```

Note: Calling a `class` or `struct` name directly as `ClassName(args)` or `StructName(args)` parses via `PostfixExpr` (`Identifier` followed by `CallSuffix`) and resolves semantically to constructor instantiation, identical to `new ClassName(args)` / `new StructName(args)`.

## 5.4 Parameter, Slice, and Literal EBNF

```ebnf
ArgumentList       = Argument, { ",", Argument }, [ "," ] ;
Argument           = [ Identifier, "=" ], Expr
                   | "...", Expr
                   ;

SliceOrIndex       = Expr
                   | [ Expr ], ":", [ Expr ], [ ":", [ Expr ] ]
                   ;

ListLiteral        = "[", [ Expr, { ",", Expr }, [ "," ] ], "]"
                   | "[", Expr, ";", Expr, "]"
                   ;
TupleLiteral       = "(", Expr, ",", Expr, { ",", Expr }, [ "," ], ")"
                   | "(", Expr, ",", ")"
                   ;
DictLiteral        = "{", [ DictItem, { ",", DictItem }, [ "," ] ], "}" ;
DictItem           = Expr, ":", Expr ;
VectorLiteral      = "vector", "[", [ Expr, { ",", Expr }, [ "," ] ], "]" ;
StructLiteral      = QualifiedType, "{", [ StructFieldInit, { ",", StructFieldInit }, [ "," ] ], "}" ;
StructFieldInit    = Identifier, ":", Expr ;
```

---

## 6. Type Annotations

## 6.1 Type Reference Syntax

```ebnf
TypeRef        = QualifiedType, [ "[", TypeRef, { ",", TypeRef }, "]" ], [ "?" ]
               | FnType
               | "(", FnType, ")", [ "?" ]
               ;
FnType         = "fn", "(", [ TypeRef, { ",", TypeRef }, [ "," ] ], ")", [ "->", TypeRef ] ;
QualifiedType  = Identifier, { ".", Identifier }
               | "vector"
               ;
```

Notes:

- single-token contextual type names (`int`, `i64`, `float`, `f64`, `bool`, `str`, `string`, `list`, `vec`, `dict`, `tuple`, `tensor`, and fixed-width numeric aliases) and qualified v1.0–v1.7 type paths (`Number.int64`, `Character.string`, `Const.bool`, `Dataset.list`, etc.) are interchangeable in all `TypeRef` positions;
- `fn(T1, T2) -> R` denotes a typed function/closure value taking `(T1, T2)` and returning `R`; omitting `-> R` (`fn(T1)`) denotes a `void`-returning function type;
- trailing `?` on a function type binds tightly to the return type (`fn(Packet?) -> Node?` parses as `fn(Packet?) -> (Node?)`); to make the function value itself nullable, wrap it in parentheses: `(fn(T1) -> R)?` or `(fn(T1))?`;
- unparameterized `Extended.Function` remains accepted for v1.0–v1.7 backward compatibility;
- `list[T]` denotes a statically typed homogeneous list whose elements have type `T` (including nested `list[list[float]]`, user types `list[Point]`, function types `list[fn(int) -> int]`, and nullable elements `list[str?]`);
- unparameterized `list` and `Dataset.list` denote an unparameterized dynamic list (`list[any]`);
- `?` denotes a nullable type (`T?`), permitting `none` at that position (for example, `str?` or `list[int]?`);
- a type position without `?` does not allow direct assignment of bare `none`;
- category null constants such as `Number.none` may only be assigned to compatible explicit type positions.

### 6.2 Examples

```talqor
let a: int = 3
let b: str = "hello"
let c: str? = none
let xs: list[float] = [1.0, 2.0, 3.0]
let d: MyStruct = MyStruct { x: 1, y: 2 }
let cb: fn(int, float) -> bool = fn (n: int, x: float) -> bool { return x > n }
let sink: fn(str) = fn (msg: str) { print(msg) }
let opt_cb: (fn(int) -> int?)? = none

// 100% compatible v1.0-v1.7 qualified syntax:
let legacy_a: Number.int32 = 3;
let legacy_b: Character.string = "hello";
```

---

## 7. Variables and Constants

## 7.1 Syntax

```talqor
let x: int = 1
let inferred = 42
const PI: float = 3.141592653589793
const SOLAR_MASS = 4.0 * PI * PI
export const DAYS_PER_YEAR: float = 365.24
global counter = 0
local temp: float = 1.25
let weak prev: Node? = curr
const weak anchor: Node? = curr
weak cursor: Node? = curr
```

## 7.2 Rules

1. `let`: mutable local or current-scope variable;
2. `const`: immutable constant binding in the current lexical or module top-level scope, which must be initialized at declaration time (`const NAME [: TypeRef] = Expr`);
3. top-level `const` bindings have module-wide lexical visibility across all functions, methods, generators, closures, and subsequent top-level initializer expressions in the declaring module, and may be exported either inline via `export const NAME [: TypeRef] = Expr` or via a standalone `export NAME` declaration;
4. `global`: module-level mutable global variable, allowed only at the top level;
5. `local`: explicit current local variable declaration, allowed only inside functions / methods / blocks;
6. if `: TypeRef` is omitted, the variable or constant's static type is inferred from its initializer by the compiler;
7. once a `const` binding is initialized, any direct assignment (`NAME = ...`) or compound assignment (`NAME += ...`) to it—either in the declaring module or in an importing module—is a compile-time error;
8. top-level `let` is equivalent to `global`; `global` is retained only to emphasize mutable module-global semantics, and mutable variable declarations (`let`, `global`, `local`) as well as block-local `const` declarations may not be prefixed with `export`;
9. `weak`: `let weak`, `const weak`, and bare `weak` (a shorthand equivalent to `let weak`) declare non-owning weak class-reference local bindings (valid only on nullable reference-`class` types `C?`; see `docs/spec/semantics.md` §16). `weak` may not be combined with `export`, `global`, or `local`.

---

## 8. Modules, Imports, and Exports

## 8.1 Syntax

```talqor
import math
import math as m

from math strict import sin, cos
from net.http loose import Client as HttpClient

export const PI = 3.141592653589793
export const DAYS_PER_YEAR: float = 365.24
const SOLAR_MASS = 4.0 * PI * PI

export foo, Bar, SOLAR_MASS
```

## 8.2 Rules

1. modules have independent global scopes;
2. a module is initialized once upon first import, evaluating top-level `const` and global initializers in source order before exported symbols are observed by importers;
3. `export` elevates top-level symbols to importable visibility either via a standalone export list (`export foo, Bar, SOLAR_MASS`) or inline on a top-level constant declaration (`export const NAME [: TypeRef] = Expr`); inline `export` is disallowed on `let`, `global`, and `local` declarations and inside block scopes;
4. exported top-level `const` bindings may be imported across modules via `from mod import CONST_NAME` (including `strict` / `loose` and `*`) or read as qualified `mod.CONST_NAME` after `import mod [as alias]`, preserving their static type and compile-time immutability;
5. `strict import`:
   - names imported into the current module are treated as read-only bindings;
   - rebinding those imported names in the current module is not allowed;
6. `loose import`:
   - the imported names themselves still may not be redeclared and shadowed in the current module;
   - however, if the imported object itself is mutable, its internal state may be modified through its public interface;
7. in v1, **there is no semantic notion of “directly sharing same-named global variables across modules”**;
8. circular module imports are allowed in v1, but access to unfinished initialization within the cycle raises an error.

---

## 9. Branching and Loops

## 9.1 if / elif / else if / else

```talqor
if cond1 {
    ...
} elif cond2 {
    ...
} else if cond3 {
    ...
} else {
    ...
}
```

Rules:

- outer parentheses around the condition (`if (cond1) { ... }`) are optional;
- `else if` is a grammar-level synonym for `elif`;
- the body of every branch must be enclosed in `{ ... }`;
- the condition expression must be `bool` (`Const.bool`).

## 9.2 while

```talqor
while cond {
    ...
}
```

Outer parentheses around `cond` (`while (cond) { ... }`) are optional, and `{ ... }` is mandatory.

## 9.3 for ... in

```talqor
for i in 0..n {
    ...
}

for item in dataset {
    ...
}

// Compatible legacy form with explicit `run`:
for item in dataset run {
    ...
}
```

Rules:

- the `run` keyword before `{` is optional;
- after `in`, the expression may be a half-open integer range `start..end` (`[start, end)` with step `+1`), a `Dataset` (`list[T]`, `list`, `tuple`, `dict`, `vec`), or `Extended.Iterator`;
- unparenthesized struct literals are not allowed directly as the top-level header expression in `if`, `elif`, `else if`, `while`, or `for` (wrap a struct literal in `(...)` if needed);
- in each iteration of `for`, the current value is bound to the loop variable (typed as `int` for `start..end`, or `T` when iterating over `list[T]`);
- the loop variable is read-only inside the loop body; if mutation is needed, copy it into a mutable local variable.

## 9.4 match (Statement and Expression)

```talqor
match val {
    JsonValue.Object(root) => {
        return len(root.names)
    },
    JsonValue.Null => return 0,
    _ => return -1,
}

let is_red = match color {
    Color.Red => true,
    Color.Black => false,
}
```

Rules:

- `match` appears in both statement position (`MatchStmt`, where each arm body is a `{ ... }` block or a single statement such as `return`, `giveup`, assignment, nested `match`, or expression statement) and expression position (`MatchExpr`, where each arm body evaluates to a value of a unified result type);
- arms may be separated by `,`, `;`, or line breaks (optional trailing `,` or `;`);
- supported patterns are wildcard `_`, enum variant patterns `EnumName.Variant` and `EnumName.Variant(x1, _, x2)`, and scalar/`none` literals (`int`, `float`, `bool`, `str`, `none`, with optional unary `-` on numeric literals);
- exhaustiveness, duplicate-arm rejection, unreachable arms after `_`, and payload binding types are enforced statically at compile time (see `docs/spec/semantics.md` §16.4).

## 9.5 break / continue

```talqor
break
continue
```

These are allowed only inside loop bodies.

---

## 10. Functions

## 10.1 Ordinary Functions

### 10.1.1 Syntax

```ebnf
FunctionDecl  = { Annotation }, [ "async" ], FnHead, Identifier,
                "(", [ ParamList ], ")",
                [ "->", TypeRef ],
                Block ;

FnHead        = "fn" | "def", "func" ;

ParamList     = Param, { ",", Param }, [ "," ] ;
Param         = [ "..." ], Identifier, ":", TypeRef, [ "=", Expr ] ;
```

### 10.1.2 Example

```talqor
fn add(a: int, b: int) -> int {
    return a + b
}

// Inferred simple non-recursive return type:
fn square(x: float) {
    return x * x
}

// Compatible v1.0-v1.7 form:
def func legacy_add(a: Number.int32, b: Number.int32) -> Number.int32 {
    return a + b;
}
```

### 10.1.3 Return Type Inference

When `-> TypeRef` is omitted on a function or method (excluding `_init`, which is always void):

1. if the function body (excluding nested closures) contains no value-returning `return expr`, its return type is `Void`;
2. if the body contains one or more `return expr` statements that do not recursively depend on the function's own unannotated signature, the return type is inferred by unifying all returned expression types;
3. mixing `return expr` and bare `return` in the same function, returning incompatible types, or calling an unannotated function recursively is a compile-time error.

## 10.2 Parameter Rules

1. ordinary parameters are bound in declaration order;
2. parameters with default values must appear after all ordinary parameters without default values;
3. at most one variadic parameter `...args: list` (or `list[T]` / `Dataset.list`) is allowed, and it must appear at the end of the parameter list;
4. v1 does not support a second collection pass after mixing keyword arguments and variadic arguments;
5. parameter default values are evaluated **once when the module containing the function definition is initialized**, not re-evaluated on every call;
6. default-value expressions may not reference local variables that have not yet been initialized.

## 10.3 Call Rules

```talqor
add(1, 2);
add(a=1, b=2);
add(1, b=2);
call(...args);
```

Rules:

1. mixing “positional arguments + named arguments” is allowed;
2. all positional arguments must appear before named arguments;
3. the same parameter may not be assigned more than once;
4. `...expr` may expand only linear sequences (tuple / list / vector);
5. after `...expr` expansion, the rule that positional arguments come first still applies;
6. the name of a named argument must exist in the callee’s signature.

---

## 11. Annotations

## 11.1 Syntax

```ebnf
Annotation = "@", Identifier ;
```

## 11.2 Built-in Annotations in v1

- `@private`
- `@static`
- `@direct`

## 11.3 Semantics

- `@private`
  - top-level classes / functions: visible only in the current file
  - class / structure members: visible only inside the current definition body
- `@static`
  - when applied to a class: all methods in the class are static methods
  - when applied to a method: the method does not receive implicit `self`
- `@direct`
  - allowed only for kernel-level or low-level standard-library implementations;
  - not guaranteed to be available at the user level;
  - its semantics are “directly enter the low-level code-generation path without being wrapped as a standard `Extended.Function` object.”

---

## 12. Classes

## 12.1 Syntax

```ebnf
ClassDecl      = { Annotation }, ClassHead, Identifier, [ ":", Identifier ], ClassBlock ;
ClassHead      = "class" | "def", "class" ;
ClassBlock     = "{", { ClassMember }, "}" ;

ClassMember    = FieldDecl
               | MethodDecl
               ;

FieldEnd       = "," | StmtEnd ;

FieldDecl      = { Annotation }, [ "private" ], [ "let" | "const" ], [ "weak" ], Identifier,
                 ( ":", TypeRef, [ "=", Expr ] | "=", Expr ),
                 FieldEnd ;

MethodDecl     = { Annotation }, [ "private" ], [ "override" ], [ "async" ], FnHead, Identifier,
                 "(", [ ParamList ], ")",
                 [ "->", TypeRef ],
                 Block ;

SuperCallExpr  = "super", ".", Identifier, "(", [ ArgumentList ], ")" ;
```

## 12.2 Example

```talqor
class Point {
    x: float
    y = 0.0

    fn _init(x: float, y: float) {
        self.x = x
        self.y = y
    }

    fn norm2() -> float {
        return self.x * self.x + self.y * self.y
    }

    @static
    fn origin() -> Point {
        return Point(0.0, 0.0)
    }

    @private
    fn _reset() {
        self.x = 0.0
        self.y = 0.0
    }
}
```

## 12.3 Rules

1. a `class` (`class Name` or `def class Name`) is a **fixed-field-layout reference type**;
2. class fields must be declared explicitly and terminate with `,` or `StmtEnd` (`;`, newline, or before `}`); bare fields (`x: T` or `x = expr`) are mutable and equivalent to `let x: T` / `let x = expr`, `const` fields (`const x: T [= expr]` or `const x = expr`) enforce immutability semantically, and `weak` class fields (`weak parent: Node? = none`, `let weak parent: Node? = none`, `const weak root: Node? = none`, optionally prefixed with `@private` or `private`) hold non-owning weak references to nullable `class` types `C?` (rejected on `struct` fields; see `docs/spec/semantics.md` §16);
3. every field—whether bare, `let`, `const`, or `weak`—syntactically requires `: TypeRef`, `= Expr` (from which its type is inferred), or both; undeclared fields may not be added dynamically at runtime;
4. non-static methods semantically receive a hidden `self`;
5. `self` is **not written explicitly** in the method signature;
6. `self` is allowed only inside non-static method bodies, and accessing any instance field or calling any instance method inside a non-static method **strictly requires explicit `self.<member>`**;
7. `_init` is the constructor name; if it is absent, the compiler synthesizes a default constructor accepting zero arguments (initializing fields from their `= Expr` defaults or zero/null defaults) or positional field-order arguments (with trailing defaulted fields optional);
8. `_init` does not write a return type, and may not explicitly `return <value>`;
9. static methods do not receive `self`;
10. private members (marked `@private` or prefixed with the contextual `private` modifier on `FieldDecl` or `MethodDecl`) may be accessed only inside the current class definition body; because `private` is a contextual member modifier rather than a reserved keyword, an identifier or field named `private` (e.g. `private: bool = false`, `self.private`) remains valid;
11. nominal single inheritance is supported on reference-type `class` declarations (`class Sub : Base { ... }`), where `Base` must be an in-scope `class` (value `struct` types cannot inherit or be subclassed, and inheritance chains must be acyclic); derived classes cannot shadow inherited field names, must mark overriding instance methods with the contextual `override` modifier (`override fn m(...)`, invariant parameter/return types and non-tightening visibility; `_init` and `@static` cannot be `override`), and may invoke direct non-virtual base methods via contextual `super.m(...)` / `super._init(...)` strictly inside derived instance methods or `_init` (standalone `super` values, `super.field`, and local `super` shadowing inside derived classes are rejected; see `docs/spec/semantics.md` §4.7 and ADR 0015);
12. class instances may be created either via `ClassName(args)` or `new ClassName(args)`.

## 12.4 Member Access

```talqor
let p = Point(1.0, 2.0)
let p2 = new Point(1.0, 2.0)
p.x += 2.0
let n = p.norm2()
let o = Point.origin()
```

---

## 13. Structures and Enumerations

## 13.1 Structure Syntax

```ebnf
StructureDecl   = { Annotation }, StructHead, Identifier, StructureBlock ;
StructHead      = "struct" | "def", "structure" ;
StructureBlock  = "{", { StructureMember }, "}" ;

StructureMember = FieldDecl | MethodDecl ;
```

## 13.2 Structure Example

```talqor
struct Pair { a: int, b: float }

struct Vec2 {
    x: float = 0.0
    y = 0.0

    fn length2() -> float {
        return self.x * self.x + self.y * self.y
    }
}
```

## 13.3 Structure Instantiation

```talqor
let a = Vec2(1.0, 2.0)
let a_legacy = new Vec2(1.0, 2.0)

let b = Vec2 {
    x: 3.0,
    y: 4.0,
}
```

## 13.4 Structure Rules

1. a `struct` (`struct Name` or `def structure Name`) is a **fixed-field-layout value type**;
2. once structure fields are defined, they are fixed, and undeclared fields may not be added; bare fields (`x: T` or `x = expr`) are mutable like `let`;
3. a structure may define methods;
4. non-static methods likewise have a hidden `self`, and accessing instance fields or methods inside them strictly requires `self.<member>`;
5. `Struct(args)` and `new Struct(args)` construct by field order (or `_init` if defined);
6. `Struct { ... }` is a named-field literal construction;
7. omitted fields take their default values if defaults exist; otherwise an error is reported;
8. structures do not support inheritance;
9. when a structure is used as a function parameter or return value, it follows value semantics; the compiler may optimize it into move.

## 13.5 Enumerations (`enum`)

### 13.5.1 Syntax

```ebnf
EnumDecl       = { Annotation }, "enum", Identifier, "{",
                 { EnumVariant, FieldEnd },
                 "}" ;
EnumVariant    = Identifier, [ "(", [ TypeRef, { ",", TypeRef }, [ "," ] ], ")" ], [ "=", Expr ] ;
```

Variants may be separated by `,` or `StmtEnd` (`;`, line break, or before `}`), with an optional trailing `,` or `;`.

### 13.5.2 Example and Rules

```talqor
enum DType {
    Float32 = 0,
    Float64 = 1,
    Int64 = 2,
}

enum JsonValue {
    Null,
    Bool(bool),
    Number(str),
    Str(str),
    Array(list[JsonValue]),
    Object(JsonObject),
}

let dt = DType.Float64
let j = JsonValue.Bool(true)
```

1. **Unit `enum`** (all variants have empty payload lists `()` omitted): variants carry `int` (`i64`) discriminants (defaulting to `0, 1, 2, ...` or explicit integer constant expressions `= Expr`), erase to zero-overhead `i64` scalars (keeping `list[UnitEnum]` unboxed 8-byte `TAG_INT`), and participate in exhaustive `match`;
2. **Closed tagged-union payload `enum`** (at least one variant declares payload types `Variant(T1, T2, ...)`): introduces a distinct nominal type `EnumName` (`TyKind::Enum`), where 0-payload variants are constructed via `EnumName.Variant` and payload variants via `EnumName.Variant(e1, e2, ...)`;
3. variant names and discriminants within an `enum` must be unique; payload variants may reference forward-declared classes, structs, enums, or recursively reference their own enum (directly or via `list[EnumName]` / `Class`).

---

## 14. Anonymous Functions and Closures

## 14.1 Syntax

```talqor
let f = fn (x: int, y: int) -> int {
    return x + y
}

let f_legacy = def func (x: Number.int32, y: Number.int32) -> Number.int32 {
    return x + y;
};

let g = async fn (x: int) -> int {
    return x + 1
}

let h = (x: int, y: int) => x + y
```

## 14.2 Rules

1. an anonymous function is essentially a function object;
2. anonymous functions may be assigned, passed as arguments, and returned as return values;
3. the value of a single-expression anonymous function is its return value;
4. anonymous functions may capture variables from outer scopes;
5. in v1, closure capture defaults to **read-only reference capture**;
6. if a captured variable may still be modified after closure creation, the compiler promotes it to a shared closure-environment object;
7. v1 does not provide explicit `move` capture syntax; related optimizations are performed by the compiler.

---

## 15. Async Functions

## 15.1 Syntax

```talqor
async fn fetch_data(url: str) -> str {
    return await http_get(url)
}

// Compatible v1.0-v1.7 form:
async def func fetch_data_legacy(url: Character.string) -> Character.string {
    return await http_get(url);
}
```

## 15.2 Rules

1. `async fn` (or `async def func`) defines an async function;
2. the result type of calling an async function is `Extended.AsyncTask`;
3. `await` may appear only inside async-function bodies;
4. `await expr` requires `expr` to be awaitable;
5. the return-type annotation of an async function writes the “final result type,” not `Extended.AsyncTask`;
6. task exceptions are rethrown at `await` time.

---

## 16. Iterators and Generators

## 16.1 Syntax

```talqor
iter range_like(n: int) -> Extended.Iterator {
    let i = 0
    while i < n {
        yield i
        i += 1
    }
}

// Compatible v1.0-v1.7 form:
def iter range_like_legacy(n: Number.int32) -> Extended.Iterator {
    let i: Number.int32 = 0;
    while (i < n) {
        yield i;
        i = i + 1;
    }
}
```

## 16.2 Rules

1. `iter` (or `def iter`) defines a generator function;
2. its return type is `Extended.Iterator` (inferred automatically when `-> Extended.Iterator` is omitted);
3. `yield` may appear only inside `iter` / `def iter`;
4. the result of calling a generator function is an iterator object;
5. v1 does not support `async iter`.

---

## 17. Function Calls, Instantiation, Indexing, and Slicing

## 17.1 Function Calls

```talqor
foo(1, 2)
foo(a=1, b=2)
foo(1, b=2)
foo(...args)
```

## 17.2 Instantiation

```talqor
let obj = MyClass(1, 2)
let obj2 = new MyClass(1, 2)
let s = MyStruct { x: 1, y: 2 }
```

## 17.3 Indexing

```talqor
arr[0];
text[1];
matrix[i];
```

## 17.4 Slicing

```talqor
arr[1:5];
arr[1:10:2];
arr[:];
arr[:5];
arr[2:];
```

Rules:

1. indices start at `0`;
2. negative indices are allowed;
3. a slice may contain at most three parts: `start:end:step`;
4. semantically, `dataset[...]` is equivalent to calling the built-in indexing protocol of the corresponding type; for `str` (`Character.string`), `s[i]` and `s[start:end]` index UTF-8 byte offsets and enforce UTF-8 code-point boundaries (alongside O(1) byte primitives `str_byte_len` / `byte_len`, `str_byte_at` / `byte_at`, and `str_slice` / `byte_slice`; see `docs/spec/semantics.md` §15);
5. using `[]` on a non-indexable object is a compile-time error.

---

## 18. Error Handling

## 18.1 Syntax

```talqor
try {
    ...
} except (Exception.Exception e) {
    ...
} except (MyErrorType err) {
    ...
} finally {
    ...
}
```

## 18.2 Rules

1. `raise expr;` throws a catchable exception;
2. `giveup expr;` throws an unrecoverable error;
3. `except` clauses are matched from top to bottom;
4. `finally` executes on normal return, exception, `break`, and `continue` alike;
5. if `finally` throws again, it overrides the previously pending exception;
6. by default, `giveup` is not caught by ordinary `except`, unless receipt of `Exception.Error` is explicitly declared.

---

## 19. Dataset

## 19.1 list

```talqor
let a: list[int] = [1, 2, 3]
let zeros = [0.0; 128]
```

## 19.2 tuple

```talqor
let b = (1, 2, 3)
let c = (1,)
```

## 19.3 dict

```talqor
let d = {
    "x": 1,
    "y": 2,
}
```

## 19.4 vector

```talqor
let v: vec = vector[1.0, 2.0, 3.0]
```

## 19.5 Rules

1. `list[T]`: statically typed homogeneous mutable linear container; unparameterized `list` (`Dataset.list`) denotes a dynamic `list[any]`;
2. `[val; n]`: list repeat/fill expression that evaluates `val` once and non-negative integer count `n` (`int`) once, creating a list of length `n` (retaining an owned ARC reference per slot when `val` is a pointer value);
3. `tuple` (`Dataset.tuple`): fixed-length ordered container;
4. `dict` (`Dataset.dict`): key-value mapping;
5. `vec` / `vector` (`Dataset.vector`): homogeneous numeric vector container;
6. `Dataset._auto_*` are compiler-internal inferred classifications only, not explicit user syntax.

---

## 20. Scope and Name Lookup

## 20.1 Rules

1. unqualified identifier lookup order is strictly lexical:
   - current local scope
   - outer enclosing local scopes
   - current module top level
   - imported symbols
2. **explicit `self.` is mandatory for instance members**: fields and methods of an enclosing `class` or `struct` are **never** resolved implicitly through unqualified identifier lookup. Inside non-static methods, instance field access and instance method calls must always be written as `self.<member>`;
3. `self` does not participate in ordinary shadowing rules;
4. anonymous functions, class methods, and structure methods all follow lexical scope;
5. a `@private` name is not resolvable outside its visibility domain;
6. forward references where a top-level symbol is referenced before its definition are allowed for functions, classes, structures, and enumerations; functions and methods anywhere in a module may reference top-level `const` bindings of that module, while top-level constant and variable initializers evaluate in top-to-bottom declaration order.

---

## 21. Type Compatibility and Conversion

## 21.1 Implicit Conversions

v1 allows only the following implicit conversions:

1. small integers to larger integers that can contain them;
2. integers to floating point;
3. `Character.char` to `str` (`Character.string`);
4. `T` to `T?`;
5. nominal `class` upcasts along a single-inheritance chain (`Sub` to `Base`, `Sub?` to `Base?`, `Sub` to `Base?`, and `Sub` to `Object`), which are zero-cost pointer identity conversions;
6. concrete numeric literals to the declared target numeric type (if representable).

## 21.2 Forbidden Implicit Conversions

1. `none` to a non-nullable type;
2. floating point to integer;
3. mutual conversion between different `struct` types or unrelated `class` types, or implicit downcasts (`Base` to `Sub`);
4. covariant conversion between typed lists (`list[Sub]` to `list[Base]` or `list[Sub?]` to `list[Base?]` — `list[T]` is strictly invariant);
5. automatic conversion between `list` / `list[T]` and `vec` (`Dataset.vector`);
6. mutual conversion between `bool` and integer.

## 21.3 Explicit Conversion

A uniform cast form is used (alongside built-in conversion functions `int(x)`, `float(x)`, `str(x)`):

```talqor
(<TypeRef>)(<Expr>)
```

Example:

```talqor
let x = (float)(a)
let y = (Number.float64)(a)
```

---

## 22. Syntax Explicitly Unsupported in v1

The following are reserved but do not enter v1 (through v1.8):

- multiple class inheritance, mixins, and `struct` inheritance (single `class` inheritance is supported in v1.8)
- user-defined generic type parameters on functions/classes/structs (built-in `list[T]` is supported in v1.8)
- trait / interface
- macro system
- `async iter`
- pattern matching and payload tagged-union `enum` variants (reserved for Phase 4)
- custom operator overloading
- user-defined annotation metaprogramming
- top-level `await`

---

## 23. Grammar Consistency Ruling

If user documents, standard-library documents, or example code conflict with this document, this document prevails.
If this document conflicts with *Talqor v1 Supplementary Notes on Semantic Freeze*, the ruling is based on the **combined judgment of the grammar document + the semantic freeze notes**.
