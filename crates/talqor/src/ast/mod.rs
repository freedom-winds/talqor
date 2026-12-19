use crate::common::Span;

// ---------------------------------------------------------------------------
// Spanned wrapper
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct Spanned<T> {
    pub node: T,
    pub span: Span,
}

impl<T> Spanned<T> {
    pub fn new(node: T, span: Span) -> Self {
        Self { node, span }
    }
}

// ---------------------------------------------------------------------------
// Program — the top-level compilation unit
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct Program {
    pub decls: Vec<TopLevelDecl>,
    pub span: Span,
}

// ---------------------------------------------------------------------------
// Top-level declarations
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub enum TopLevelDecl {
    Import(ImportDecl),
    Export(ExportDecl),
    VarDecl(VarDeclStmt),
    Function(FunctionDecl),
    Extern(ExternDecl),
    Class(ClassDecl),
    Structure(StructureDecl),
    Enum(EnumDecl),
    Iterator(IteratorDecl),
    /// Top-level statement (expression statement, assignment, control flow).
    /// Required for script-style programs: `print("hello");`
    Stmt(Stmt),
}

/// `extern "C" def func name(params) -> return_type;`
#[derive(Debug, Clone)]
pub struct ExternDecl {
    pub abi: Spanned<String>,
    pub name: Spanned<String>,
    pub params: Vec<Param>,
    pub return_type: Option<TypeRef>,
    pub span: Span,
}

// ---------------------------------------------------------------------------
// Imports & Exports
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct ImportDecl {
    pub module_path: Vec<Spanned<String>>,
    pub mode: Option<ImportMode>,
    pub items: ImportItems,
    pub alias: Option<Spanned<String>>,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ImportMode {
    Strict,
    Loose,
}

#[derive(Debug, Clone)]
pub enum ImportItems {
    /// `import math;` — import the whole module
    Module,
    /// `from math import sin, cos`
    Names(Vec<Spanned<String>>),
    /// `from math import *`
    Wildcard,
}

#[derive(Debug, Clone)]
pub struct ExportDecl {
    pub names: Vec<Spanned<String>>,
    pub span: Span,
}

// ---------------------------------------------------------------------------
// Variable declarations
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct VarDeclStmt {
    pub is_exported: bool,
    pub is_weak: bool,
    pub prefix: VarPrefix,
    pub name: Spanned<String>,
    pub type_ann: Option<TypeRef>,
    pub init: Option<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VarPrefix {
    Let,
    Const,
    Global,
    Local,
}

// ---------------------------------------------------------------------------
// Type references
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct FnTypeRef {
    pub params: Vec<TypeRef>,
    pub ret: Option<Box<TypeRef>>,
}

#[derive(Debug, Clone)]
pub struct TypeRef {
    pub segments: Vec<Spanned<String>>,
    pub type_args: Vec<TypeRef>,
    pub fn_sig: Option<Box<FnTypeRef>>,
    pub nullable: bool,
    pub span: Span,
}

// ---------------------------------------------------------------------------
// Functions
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct FunctionDecl {
    pub annotations: Vec<Annotation>,
    pub is_async: bool,
    pub is_override: bool,
    pub name: Spanned<String>,
    pub params: Vec<Param>,
    pub return_type: Option<TypeRef>,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct IteratorDecl {
    pub annotations: Vec<Annotation>,
    pub name: Spanned<String>,
    pub params: Vec<Param>,
    pub return_type: Option<TypeRef>,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Param {
    pub is_variadic: bool,
    pub name: Spanned<String>,
    pub type_ann: TypeRef,
    pub default: Option<Expr>,
    pub span: Span,
}

// ---------------------------------------------------------------------------
// Classes and Structures
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct ClassDecl {
    pub annotations: Vec<Annotation>,
    pub name: Spanned<String>,
    pub super_class: Option<Spanned<String>>,
    pub members: Vec<ClassMember>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum ClassMember {
    Field(FieldDecl),
    Method(FunctionDecl),
}

#[derive(Debug, Clone)]
pub struct FieldDecl {
    pub annotations: Vec<Annotation>,
    pub mutable: bool, // let / bare field = true, const = false
    pub is_weak: bool,
    pub name: Spanned<String>,
    pub type_ann: Option<TypeRef>,
    pub default: Option<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct StructureDecl {
    pub annotations: Vec<Annotation>,
    pub name: Spanned<String>,
    pub members: Vec<StructureMember>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum StructureMember {
    Field(FieldDecl),
    Method(FunctionDecl),
}

// ---------------------------------------------------------------------------
// Enums
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct EnumDecl {
    pub annotations: Vec<Annotation>,
    pub name: Spanned<String>,
    pub variants: Vec<EnumVariant>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct EnumVariant {
    pub name: Spanned<String>,
    /// Optional payload types for closed tagged-union variants.
    pub fields: Vec<TypeRef>,
    /// Optional explicit integer discriminant (`Variant = 1`).
    pub discriminant: Option<Expr>,
    pub span: Span,
}

// ---------------------------------------------------------------------------
// Annotations
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct Annotation {
    pub name: Spanned<String>,
    pub span: Span,
}

// ---------------------------------------------------------------------------
// Statements
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum Stmt {
    VarDecl(VarDeclStmt),
    Assign(AssignStmt),
    Expr(ExprStmt),
    If(IfStmt),
    Match(MatchStmt),
    While(WhileStmt),
    For(ForStmt),
    Break(Span),
    Continue(Span),
    Return(ReturnStmt),
    Try(TryStmt),
    Raise(RaiseStmt),
    Giveup(GiveupStmt),
    Yield(YieldStmt),
    Block(Block),
}

#[derive(Debug, Clone)]
pub struct AssignStmt {
    pub op: Option<BinaryOp>,
    pub target: Expr,
    pub value: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ExprStmt {
    pub expr: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct IfStmt {
    pub condition: Expr,
    pub body: Block,
    pub elif_clauses: Vec<ElifClause>,
    pub else_body: Option<Block>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ElifClause {
    pub condition: Expr,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum MatchPattern {
    Wildcard(Span),
    EnumVariant {
        enum_name: Spanned<String>,
        variant_name: Spanned<String>,
        bindings: Vec<Spanned<String>>,
        has_parens: bool,
        span: Span,
    },
    IntLiteral {
        negated: bool,
        value: String,
        span: Span,
    },
    FloatLiteral {
        negated: bool,
        value: String,
        span: Span,
    },
    BoolLiteral(bool, Span),
    StringLiteral(String, Span),
    NoneLiteral(Span),
}

impl MatchPattern {
    pub fn span(&self) -> Span {
        match self {
            MatchPattern::Wildcard(s)
            | MatchPattern::EnumVariant { span: s, .. }
            | MatchPattern::IntLiteral { span: s, .. }
            | MatchPattern::FloatLiteral { span: s, .. }
            | MatchPattern::BoolLiteral(_, s)
            | MatchPattern::StringLiteral(_, s)
            | MatchPattern::NoneLiteral(s) => *s,
        }
    }
}

#[derive(Debug, Clone)]
pub struct MatchStmt {
    pub scrutinee: Expr,
    pub arms: Vec<MatchStmtArm>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct MatchStmtArm {
    pub pattern: MatchPattern,
    pub body: Box<Stmt>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct MatchExprArm {
    pub pattern: MatchPattern,
    pub body: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct WhileStmt {
    pub condition: Expr,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ForStmt {
    pub var: Spanned<String>,
    pub iterable: Expr,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ReturnStmt {
    pub value: Option<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct TryStmt {
    pub body: Block,
    pub except_clauses: Vec<ExceptClause>,
    pub finally: Option<Block>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ExceptClause {
    pub exception_type: TypeRef,
    pub name: Option<Spanned<String>>,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct RaiseStmt {
    pub expr: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct GiveupStmt {
    pub expr: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct YieldStmt {
    pub expr: Expr,
    pub span: Span,
}

// ---------------------------------------------------------------------------
// Expressions
// ---------------------------------------------------------------------------

pub type Expr = Box<Spanned<ExprKind>>;

#[derive(Debug, Clone)]
pub enum ExprKind {
    // Literals
    IntLiteral(String),
    FloatLiteral(String),
    HighPrecLiteral(String),
    CharLiteral(String),
    StringLiteral(String),
    BoolLiteral(bool),
    NoneLiteral,

    // Identifier
    Ident(String),
    SelfExpr,

    // Binary operations
    BinaryOp {
        op: BinaryOp,
        left: Expr,
        right: Expr,
    },

    // Unary operations
    UnaryOp {
        op: UnaryOp,
        operand: Expr,
    },

    // Member access: expr.name
    MemberAccess {
        object: Expr,
        field: Spanned<String>,
    },

    // Function/method call: expr(args)
    Call {
        callee: Expr,
        args: Vec<Argument>,
    },

    // Index: expr[index]
    Index {
        object: Expr,
        index: IndexKind,
    },

    // new Type(args)
    New {
        type_ref: TypeRef,
        args: Vec<Argument>,
    },

    // Struct literal: Type { field: value, ... }
    StructLiteral {
        type_name: Vec<Spanned<String>>,
        fields: Vec<StructLiteralField>,
    },

    // List literal: [a, b, c]
    ListLiteral(Vec<Expr>),

    // List fill / repeat literal: [value; count]
    ListFill {
        value: Expr,
        count: Expr,
    },

    // Half-open integer range: start..end
    Range {
        start: Expr,
        end: Expr,
    },

    // Tuple literal: (a, b, c) or (a,)
    TupleLiteral(Vec<Expr>),

    // Dict literal: { key: value, ... }
    DictLiteral(Vec<DictEntry>),

    // Vector literal: vector[a, b, c]
    VectorLiteral(Vec<Expr>),

    // Anonymous function: def func (...) -> T { ... }
    AnonFunction {
        is_async: bool,
        params: Vec<Param>,
        return_type: Option<TypeRef>,
        body: Block,
    },

    // Arrow function: (params) => expr
    ArrowFunction {
        params: Vec<ArrowParam>,
        body: Expr,
    },

    // Await: await expr
    Await(Expr),

    // Explicit cast: (Type)(expr)
    Cast {
        target_type: TypeRef,
        expr: Expr,
    },

    // Grouping: (expr) — not tuple
    Grouped(Expr),

    // Match expression: match expr { Pattern => expr, ... }
    Match {
        scrutinee: Expr,
        arms: Vec<MatchExprArm>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BinaryOp {
    Add,      // +
    Sub,      // -
    Mul,      // *
    Div,      // /
    Mod,      // %
    Pow,      // ^
    BitAnd,   // &
    BitOr,    // |
    BitXor,   // ^^
    Shl,      // <<
    Shr,      // >>
    And,      // && / and
    Or,       // || / or
    Eq,       // ==
    Ne,       // !=
    StrictEq, // ===
    Lt,       // <
    Gt,       // >
    Le,       // <=
    Ge,       // >=
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum UnaryOp {
    Neg,    // -
    Not,    // ! / not
    BitNot, // ~
}

#[derive(Debug, Clone)]
pub struct Argument {
    pub name: Option<Spanned<String>>,
    pub is_spread: bool, // ...expr
    pub value: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum IndexKind {
    /// Simple indexing: expr
    Single(Expr),
    /// Slice: [start:end:step] — each part optional
    Slice {
        start: Option<Expr>,
        end: Option<Expr>,
        step: Option<Expr>,
    },
}

#[derive(Debug, Clone)]
pub struct StructLiteralField {
    pub name: Spanned<String>,
    pub value: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct DictEntry {
    pub key: Expr,
    pub value: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ArrowParam {
    pub name: Spanned<String>,
    pub type_ann: Option<TypeRef>,
    pub span: Span,
}
