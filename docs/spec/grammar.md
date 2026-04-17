# Talqor Language Grammar Specification (v1 Official Edition)

## 0. Document Scope

This document defines the **formal grammar** and **parsing boundaries** of Talqor v1.  
The goals are:

1. the grammar can be parsed unambiguously by a hand-written Lexer / Parser;
2. the grammar is consistent with the object model, type system, runtime, and MIR design;
3. grammar and calling rules frozen in v1 will not be broken in later minor versions.

This document describes only **language-level grammar and visible semantics**. It does not discuss compiler implementation details.

---

## 1. Notation and Conventions

### 1.1 Writing Conventions

- `<>`: grammar placeholder
- `[]`: optional
- `{}`: repeated zero or more times (used in EBNF)
- `|`: alternative branch
- `"`: literal terminal
- `;`: terminator of a simple statement
- `{ ... }`: code block
- `//`: single-line comment
- `/* ... */`: multi-line comment

### 1.2 Case Sensitivity

Talqor keywords are case-sensitive.  
For example, `def`, `class`, and `let` are keywords, while `Def`, `Class`, and `Let` are not.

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
const let global local
from import as strict loose export extern
if elif else for while run in break continue
def func class structure return new
async await yield iter
try except finally raise giveup
and or not
true false none
vector
```

### 1.5 Comments

```talqor
// single-line comment

/* multi-line comment */
```

---

## 2. Type System

## 2.1 Type Overview

The system types of Talqor v1 are divided into six major categories:

- `Number`
- `Character`
- `Exception`
- `Dataset`
- `Extended`
- `Const`

Users may not create new categories, but they may create:

- user-defined classes (`class`)
- user-defined structures (`structure`)
- user-defined functions (`func`)
- user-defined async functions (`async func`)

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
Dataset.none
```

## 2.6 Extended

```text
Extended.Class
Extended.Function
Extended.Structure
Extended.AsyncTask
Extended.Iterator
Extended.none
```

Notes:

- this is a runtime object classification and does not mean that all objects under Extended must share the same layout;
- `class` instances, closure objects, and async task objects all belong to the heap-object system;
- at the language level, `structure` is a structure type and is classified at runtime as `Extended.Structure`, but its **default-value semantics** are independent of `class`.

## 2.7 Const

```text
Const.bool
Const.none
```

Literals:

- `true`: `Const.bool`
- `false`: `Const.bool`
- `none`: `Const.none`

Notes:

- in v1, the Boolean type is uniformly `Const.bool`;
- `true` / `false` are no longer treated as independent types;
- the bare literal `none` always denotes `Const.none`;
- category-prefixed `Number.none` / `Character.none` / `Dataset.none` / `Extended.none` / `Exception.none` are explicit category null constants.

## 2.8 User Types

Users may define:

- `def class <Name> { ... }`
- `def structure <Name> { ... }`

Both may appear as type names in:

- variable declarations
- parameter declarations
- return type declarations
- field declarations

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

If the user does not write a suffix:

- a decimal integer without a decimal point is inferred as `Number.int32` first, and promoted to the first type in the same series that can hold it if necessary;
- a literal with a decimal point or scientific notation is inferred as `Number.float64` first;
- `0b` / `0x` are tried as unsigned integer types first by default, then fall back to signed integer types;
- if the compiler cannot yet determine the final type internally, it may temporarily use internal `auto`, but `auto` is not a user-writable type.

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

### 4.1.5 Other Operators

- `=`: assignment
- `.`: member access
- `:`: type annotation, key-value separator
- `->`: return type declaration
- `=>`: single-expression shorthand for anonymous functions
- `@`: annotation
- `...`: variadic-argument collection / argument expansion
- `[]`: indexing and slicing
- `()`: calls and grouping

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
| 2 | unary `!`, `~`, unary `-` | Right-associative |
| 3 | `^` (power) | Right-associative |
| 4 | `*`, `/`, `%` | Left-associative |
| 5 | `+`, `-` | Left-associative |
| 6 | `<<`, `>>` | Left-associative |
| 7 | `&` | Left-associative |
| 8 | `^^` | Left-associative |
| 9 | `|` | Left-associative |
| 10 | `<`, `>`, `<=`, `>=` | Left-associative |
| 11 | `==`, `!=`, `===` | Left-associative |
| 12 | `&&`, `and` | Left-associative |
| 13 | `||`, `or` | Left-associative |
| 14 | `=>` (only in anonymous-function grammar positions) | Right-associative |
| 15 | `=` | Right-associative |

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

TopLevelDecl   = ImportDecl
               | ExportDecl
               | VarDeclStmt
               | FunctionDecl
               | ExternDecl
               | ClassDecl
               | StructureDecl
               ;

ExternDecl     = "extern", StringLit, "def", "func", Identifier,
                 "(", [ ParamList ], ")",
                 [ "->", TypeRef ],
                 ";" ;

ImportDecl     = "from", ModulePath, [ ImportMode ], "import", ImportList, [ "as", Identifier ], ";"
               | "import", ModulePath, [ "as", Identifier ], ";"
               ;

ImportMode     = "strict" | "loose" ;

ImportList     = Identifier, { ",", Identifier } | "*" ;

ExportDecl     = "export", ExportItem, { ",", ExportItem }, ";" ;
ExportItem     = Identifier ;

ModulePath     = Identifier, { ".", Identifier } ;
```

## 5.2 Statement EBNF

```ebnf
Stmt           = VarDeclStmt
               | AssignStmt
               | ExprStmt
               | IfStmt
               | WhileStmt
               | ForStmt
               | BreakStmt
               | ContinueStmt
               | ReturnStmt
               | TryStmt
               | RaiseStmt
               | GiveupStmt
               | Block
               ;

Block          = "{", { Stmt }, "}" ;

VarDeclStmt    = VarPrefix, Identifier, [ ":", TypeRef ], [ "=", Expr ], ";" ;
VarPrefix      = "let" | "const" | "global" | "local" ;

AssignStmt     = AssignTarget, "=", Expr, ";" ;
AssignTarget   = Identifier
               | MemberExpr
               | IndexExpr
               ;

ExprStmt       = Expr, ";" ;

IfStmt         = "if", "(", Expr, ")", Block,
                 { "elif", "(", Expr, ")", Block },
                 [ "else", Block ] ;

WhileStmt      = "while", "(", Expr, ")", Block ;

ForStmt        = "for", Identifier, "in", Expr, "run", Block ;

BreakStmt      = "break", ";" ;
ContinueStmt   = "continue", ";" ;

ReturnStmt     = "return", [ Expr ], ";" ;

TryStmt        = "try", Block,
                 { "except", "(", TypeRef, [ Identifier ], ")", Block },
                 [ "finally", Block ] ;

RaiseStmt      = "raise", Expr, ";" ;
GiveupStmt     = "giveup", Expr, ";" ;
```

## 5.3 Expression EBNF (Abstract Layer)

```ebnf
Expr               = AssignmentExpr ;

AssignmentExpr     = LambdaExpr
                   | AssignableExpr, "=", AssignmentExpr
                   ;

LambdaExpr         = OrExpr
                   | LambdaParamList, "=>", Expr
                   ;

OrExpr             = AndExpr, { ( "||" | "or" ), AndExpr } ;
AndExpr            = EqualityExpr, { ( "&&" | "and" ), EqualityExpr } ;
EqualityExpr       = CompareExpr, { ( "==" | "!=" | "===" ), CompareExpr } ;
CompareExpr        = BitOrExpr, { ( "<" | ">" | "<=" | ">=" ), BitOrExpr } ;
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
                   | "(", Expr, ")"
                   | ListLiteral
                   | TupleLiteral
                   | DictLiteral
                   | VectorLiteral
                   | AnonymousFunction
                   ;
```

## 5.4 Parameter, Slice, and Literal EBNF

```ebnf
ArgumentList       = Argument, { ",", Argument }, [ "," ] ;
Argument           = [ Identifier, "=" ], Expr
                   | "...", Expr
                   ;

SliceOrIndex       = Expr
                   | [ Expr ], ":", [ Expr ], [ ":", [ Expr ] ]
                   ;

ListLiteral        = "[", [ Expr, { ",", Expr }, [ "," ] ], "]" ;
TupleLiteral       = "(", Expr, ",", Expr, { ",", Expr }, [ "," ], ")"
                   | "(", Expr, ",", ")"
                   ;
DictLiteral        = "{", [ DictItem, { ",", DictItem }, [ "," ] ], "}" ;
DictItem           = Expr, ":", Expr ;
VectorLiteral      = "vector", "[", [ Expr, { ",", Expr }, [ "," ] ], "]" ;
```

---

## 6. Type Annotations

## 6.1 Type Reference Syntax

```ebnf
TypeRef        = QualifiedType, [ "?" ] ;
QualifiedType  = Identifier, { ".", Identifier } ;
```

Notes:

- `?` denotes a nullable type;
- `T?` means `none` is allowed at that position;
- a type position without `?` does not allow direct assignment of bare `none`;
- category null constants such as `Number.none` may only be assigned to compatible explicit type positions.

### 6.2 Examples

```talqor
let a: Number.int32 = 3;
let b: Character.string = "hello";
let c: Character.string? = none;
let d: MyStruct = MyStruct { x: 1, y: 2 };
```

---

## 7. Variables and Constants

## 7.1 Syntax

```talqor
let x: Number.int32 = 1;
const PI: Number.float64 = 3.1415926;
global counter: Number.int32 = 0;
local temp: Number.float64 = 1.25;
```

## 7.2 Rules

1. `let`: mutable local or current-scope variable;
2. `const`: current-scope constant, which must be initialized at declaration time;
3. `global`: module-level global variable, allowed only at the top level;
4. `local`: explicit current local variable declaration, allowed only inside functions / methods / blocks;
5. if the type of a variable is omitted, it is inferred by the compiler;
6. once the value of `const` is bound, it cannot be reassigned;
7. top-level `let` is equivalent to `global`; `global` is retained only to emphasize the semantics.

---

## 8. Modules, Imports, and Exports

## 8.1 Syntax

```talqor
import math;
import math as m;

from math strict import sin, cos;
from net.http loose import Client as HttpClient;

export foo, Bar, baz;
```

## 8.2 Rules

1. modules have independent global scopes;
2. a module is initialized once upon first import;
3. `export` only elevates the specified top-level symbols to importable visibility;
4. `strict import`:
   - names imported into the current module are treated as read-only bindings;
   - rebinding those imported names in the current module is not allowed;
5. `loose import`:
   - the imported names themselves still may not be redeclared and shadowed in the current module;
   - however, if the imported object itself is mutable, its internal state may be modified through its public interface;
6. in v1, **there is no semantic notion of “directly sharing same-named global variables across modules”**;
7. circular module imports are allowed in v1, but access to unfinished initialization within the cycle raises an error.

---

## 9. Branching and Loops

## 9.1 if / elif / else

```talqor
if (cond1) {
    ...
} elif (cond2) {
    ...
} else {
    ...
}
```

The condition expression must be `Const.bool` or explicitly convertible to `Const.bool`.

## 9.2 while

```talqor
while (cond) {
    ...
}
```

## 9.3 for in run

```talqor
for item in dataset run {
    ...
}
```

Rules:

- after `in`, the value may be a `Dataset` or `Extended.Iterator`;
- in each iteration of `for`, the current value is bound to the loop variable;
- the loop variable is read-only inside the loop body; if mutation is needed, it may be copied into a new local variable.

## 9.4 break / continue

```talqor
break;
continue;
```

These are allowed only inside loop bodies.

---

## 10. Functions

## 10.1 Ordinary Functions

### 10.1.1 Syntax

```ebnf
FunctionDecl  = { Annotation }, "def", "func", Identifier,
                "(", [ ParamList ], ")",
                [ "->", TypeRef ],
                Block ;

ParamList     = Param, { ",", Param }, [ "," ] ;
Param         = [ "..."], Identifier, ":", TypeRef, [ "=", Expr ] ;
```

### 10.1.2 Example

```talqor
def func add(a: Number.int32, b: Number.int32) -> Number.int32 {
    return a + b;
}
```

## 10.2 Parameter Rules

1. ordinary parameters are bound in declaration order;
2. parameters with default values must appear after all ordinary parameters without default values;
3. at most one variadic parameter `...args: Dataset.list` is allowed, and it must appear at the end of the parameter list;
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
ClassDecl      = { Annotation }, "def", "class", Identifier, ClassBlock ;
ClassBlock     = "{", { ClassMember }, "}" ;

ClassMember    = FieldDecl
               | MethodDecl
               ;

FieldDecl      = { Annotation }, ( "let" | "const" ), Identifier, ":", TypeRef, [ "=", Expr ], ";" ;

MethodDecl     = { Annotation }, "def", "func", Identifier,
                 "(", [ ParamList ], ")",
                 [ "->", TypeRef ],
                 Block ;
```

## 12.2 Example

```talqor
def class Point {
    let x: Number.float64;
    let y: Number.float64;

    def func _init(x: Number.float64, y: Number.float64) {
        self.x = x;
        self.y = y;
    }

    def func norm2() -> Number.float64 {
        return self.x * self.x + self.y * self.y;
    }

    @static
    def func origin() -> Point {
        return new Point(0.0, 0.0);
    }

    @private
    def func _reset() {
        self.x = 0.0;
        self.y = 0.0;
    }
}
```

## 12.3 Rules

1. a `class` is a **fixed-field-layout reference type**;
2. class fields must be declared explicitly; v1 does not allow undeclared fields to be added dynamically at runtime;
3. non-static methods semantically receive a hidden `self`;
4. `self` is **not written explicitly** in the method signature;
5. `self` is allowed only inside non-static method bodies;
6. `_init` is the constructor name; if it is absent, the compiler generates a default no-argument constructor;
7. `_init` does not write a return type, and may not explicitly `return <value>`;
8. static methods do not receive `self`;
9. private members may be accessed only inside the current class definition body;
10. v1 does not support class inheritance; use composition when reuse is needed;
11. class instances must be created through `new`.

## 12.4 Member Access

```talqor
let p = new Point(1.0, 2.0);
p.x = 3.0;
let n = p.norm2();
let o = Point.origin();
```

---

## 13. Structures

## 13.1 Syntax

```ebnf
StructureDecl   = { Annotation }, "def", "structure", Identifier, StructureBlock ;
StructureBlock  = "{", { StructureMember }, "}" ;

StructureMember = FieldDecl | MethodDecl ;
```

## 13.2 Example

```talqor
def structure Vec2 {
    let x: Number.float64 = 0.0;
    let y: Number.float64 = 0.0;

    def func length2() -> Number.float64 {
        return self.x * self.x + self.y * self.y;
    }
}
```

## 13.3 Instantiation

```talqor
let a = new Vec2(1.0, 2.0);

let b = Vec2 {
    x: 3.0,
    y: 4.0,
};
```

## 13.4 Rules

1. a `structure` is a **fixed-field-layout value type**;
2. once structure fields are defined, they are fixed, and undeclared fields may not be added;
3. a structure may define methods;
4. non-static methods likewise have a hidden `self`;
5. `new Struct(...)` constructs by field order;
6. `Struct { ... }` is a named-field literal construction;
7. omitted fields take their default values if defaults exist; otherwise an error is reported;
8. structures do not support inheritance;
9. when a structure is used as a function parameter or return value, it follows value semantics; the compiler may optimize it into move.

---

## 14. Anonymous Functions and Closures

## 14.1 Syntax

```talqor
let f = def func (x: Number.int32, y: Number.int32) -> Number.int32 {
    return x + y;
};

let g = async def func (x: Number.int32) -> Number.int32 {
    return x + 1;
};

let h = (x: Number.int32, y: Number.int32) => x + y;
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
async def func fetch_data(url: Character.string) -> Character.string {
    return await http_get(url);
}
```

## 15.2 Rules

1. `async def func` defines an async function;
2. the result type of calling an async function is `Extended.AsyncTask`;
3. `await` may appear only inside async-function bodies;
4. `await expr` requires `expr` to be awaitable;
5. the return-type annotation of an async function writes the “final result type,” not `Extended.AsyncTask`;
6. task exceptions are rethrown at `await` time.

---

## 16. Iterators and Generators

## 16.1 Syntax

```talqor
def iter range_like(n: Number.int32) -> Extended.Iterator {
    let i: Number.int32 = 0;
    while (i < n) {
        yield i;
        i = i + 1;
    }
}
```

## 16.2 Rules

1. `def iter` defines a generator function;
2. its return type must be `Extended.Iterator`;
3. `yield` may appear only inside `def iter`;
4. the result of calling a generator function is an iterator object;
5. v1 does not support `async iter`.

---

## 17. Function Calls, Instantiation, Indexing, and Slicing

## 17.1 Function Calls

```talqor
foo(1, 2);
foo(a=1, b=2);
foo(1, b=2);
foo(...args);
```

## 17.2 Instantiation

```talqor
let obj = new MyClass(1, 2);
let s = MyStruct { x: 1, y: 2 };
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
4. semantically, `dataset[...]` is equivalent to calling the built-in indexing protocol of the corresponding type;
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
let a = [1, 2, 3];
```

## 19.2 tuple

```talqor
let b = (1, 2, 3);
let c = (1,);
```

## 19.3 dict

```talqor
let d = {
    "x": 1,
    "y": 2,
};
```

## 19.4 vector

```talqor
let v = vector[1.0, 2.0, 3.0];
```

## 19.5 Rules

1. list: mutable linear container;
2. tuple: fixed-length ordered container;
3. dict: key-value mapping;
4. vector: homogeneous numeric vector container;
5. `Dataset._auto_*` are compiler-internal inferred classifications only, not explicit user syntax.

---

## 20. Scope and Name Lookup

## 20.1 Rules

1. name lookup order:
   - current local scope
   - outer local scope
   - members of the class/structure containing the current function (if inside a method)
   - current module top level
   - imported symbols
2. `self` does not participate in ordinary shadowing rules;
3. anonymous functions, methods, and structure methods all follow lexical scope;
4. a `@private` name is not resolvable outside its visibility domain;
5. forward references where a top-level symbol is declared before it is defined are allowed only for functions, not for variables.

---

## 21. Type Compatibility and Conversion

## 21.1 Implicit Conversions

v1 allows only the following implicit conversions:

1. small integers to larger integers that can contain them;
2. integers to floating point;
3. `Character.char` to `Character.string`;
4. `T` to `T?`;
5. concrete numeric literals to the declared target numeric type (if representable).

## 21.2 Forbidden Implicit Conversions

1. `none` to a non-nullable type;
2. floating point to integer;
3. mutual conversion between different structures/classes;
4. automatic conversion between `Dataset.list` and `Dataset.vector`;
5. mutual conversion between Boolean and integer.

## 21.3 Explicit Conversion

A uniform form is used:

```talqor
(<TypeRef>)(<Expr>)
```

Example:

```talqor
let x = (Number.float64)(a);
```

---

## 22. Syntax Explicitly Unsupported in v1

The following are reserved but do not enter v1:

- class inheritance
- generic parameter declarations
- trait / interface
- macro system
- `async iter`
- pattern matching
- custom operator overloading
- user-defined annotation metaprogramming
- top-level `await`

---

## 23. Grammar Consistency Ruling

If user documents, standard-library documents, or example code conflict with this document, this document prevails.  
If this document conflicts with *Talqor v1 Supplementary Notes on Semantic Freeze*, the ruling is based on the **combined judgment of the grammar document + the semantic freeze notes**.
