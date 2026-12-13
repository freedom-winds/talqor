//! HIR — High-level Intermediate Representation
//!
//! Responsibilities (per tech route S4.4):
//! - Name resolution
//! - Scope construction
//! - Type resolution from annotations
//! - Lowering of high-level syntactic sugar
//! - Builtin function identification
//! - Class/structure/closure/iterator/exception lowering

use crate::ast;
use crate::common::DiagnosticBag;
use crate::runtime;
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

// ---------------------------------------------------------------------------
// Talqor type system (shared across HIR / MIR / codegen)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TyKind {
    Int64,
    Float64,
    Bool,
    String,
    None,
    Void,
    Object,
    List,
    Tuple,
    Dict,
    Vector,
    Closure,
    Iterator,
    Exception,
    Task,
    PyObject,
    Tensor,
}

impl TyKind {
    pub fn is_numeric(self) -> bool {
        matches!(self, TyKind::Int64 | TyKind::Float64)
    }
    pub fn is_int(self) -> bool {
        self == TyKind::Int64
    }
    pub fn is_float(self) -> bool {
        self == TyKind::Float64
    }
    pub fn is_pointer(self) -> bool {
        matches!(
            self,
            TyKind::String
                | TyKind::Object
                | TyKind::List
                | TyKind::Tuple
                | TyKind::Dict
                | TyKind::Vector
                | TyKind::Closure
                | TyKind::Iterator
                | TyKind::Exception
                | TyKind::Task
                | TyKind::PyObject
                | TyKind::Tensor
        )
    }
    pub fn tag(self) -> i64 {
        match self {
            TyKind::Int64 => runtime::TAG_INT,
            TyKind::Float64 => runtime::TAG_FLOAT,
            TyKind::Bool => runtime::TAG_BOOL,
            TyKind::String => runtime::TAG_STRING,
            TyKind::None | TyKind::Void => runtime::TAG_NONE,
            TyKind::Object => runtime::TAG_OBJECT,
            TyKind::List => runtime::TAG_LIST,
            TyKind::Tuple => runtime::TAG_TUPLE,
            TyKind::Dict => runtime::TAG_DICT,
            TyKind::Vector => runtime::TAG_VECTOR,
            TyKind::Closure => runtime::TAG_CLOSURE,
            TyKind::Iterator => runtime::TAG_ITERATOR,
            TyKind::Exception => runtime::TAG_STRING, // exceptions are strings in v1
            TyKind::Task => runtime::TAG_TASK,
            TyKind::PyObject => runtime::TAG_PYOBJECT,
            TyKind::Tensor => runtime::TAG_TENSOR,
        }
    }
}

// ---------------------------------------------------------------------------
// HIR nodes
// ---------------------------------------------------------------------------

#[derive(Debug)]
pub struct HirModule {
    pub functions: Vec<HirFunction>,
    pub main_body: Vec<HirStmt>,
    pub classes: Vec<HirClass>,
    pub externs: Vec<HirExternFunction>,
}

/// C ABI extern function declaration.
/// v1 only supports `extern "C"` per ADR 0001.
#[derive(Debug, Clone)]
pub struct HirExternFunction {
    pub name: String,
    pub params: Vec<TyKind>,
    pub return_ty: TyKind,
}

#[derive(Debug, Clone)]
pub struct HirClass {
    pub name: String,
    pub class_id: i64,
    pub is_structure: bool,
    pub fields: Vec<HirField>,
    pub methods: Vec<HirFunction>, // mangled: ClassName__method
    pub static_methods: Vec<HirFunction>,
    pub init_method: Option<HirFunction>,
}

#[derive(Debug, Clone)]
pub struct HirField {
    pub name: String,
    pub ty: TyKind,
    pub index: usize,
    pub default: Option<HirExpr>,
    pub is_private: bool,
}

#[derive(Debug, Clone)]
pub struct HirFunction {
    pub name: String,
    pub params: Vec<HirParam>,
    /// For async functions this is the **inner** result type (what the body
    /// returns), not the outer `AsyncTask`. Non-async functions: the declared
    /// return type.
    pub return_ty: TyKind,
    pub body: Vec<HirStmt>,
    pub is_closure_body: bool,
    pub captures: Vec<(String, TyKind)>,
    /// Phase 4 (ADR 0003). When true, MIR lowering splits this into a
    /// constructor + `__resume` pair instead of a plain function.
    pub is_async: bool,
}

#[derive(Debug, Clone)]
pub struct HirParam {
    pub name: String,
    pub ty: TyKind,
}

#[derive(Debug, Clone)]
pub enum HirStmt {
    Let {
        name: String,
        ty: TyKind,
        init: HirExpr,
    },
    Assign {
        name: String,
        value: HirExpr,
    },
    FieldAssign {
        object: HirExpr,
        field_idx: usize,
        field_ty: TyKind,
        value: HirExpr,
    },
    IndexAssign {
        object: HirExpr,
        index: HirExpr,
        value: HirExpr,
        obj_ty: TyKind,
    },
    If {
        cond: HirExpr,
        then_body: Vec<HirStmt>,
        elif_branches: Vec<(HirExpr, Vec<HirStmt>)>,
        else_body: Vec<HirStmt>,
    },
    While {
        cond: HirExpr,
        body: Vec<HirStmt>,
    },
    For {
        var: String,
        var_ty: TyKind,
        iterable: HirExpr,
        iter_ty: TyKind,
        body: Vec<HirStmt>,
    },
    ForRange {
        var: String,
        var_ty: TyKind,
        start: HirExpr,
        stop: HirExpr,
        step: HirExpr,
        body: Vec<HirStmt>,
    },
    Return(Option<HirExpr>),
    Expr(HirExpr),
    Break,
    Continue,
    Print {
        args: Vec<HirExpr>,
    },
    Try {
        body: Vec<HirStmt>,
        except_var: Option<String>,
        except_body: Vec<HirStmt>,
        finally_body: Vec<HirStmt>,
    },
    Raise {
        expr: HirExpr,
    },
    Giveup {
        expr: HirExpr,
    },
    Yield {
        expr: HirExpr,
        expr_ty: TyKind,
    },
    CaptureSet {
        idx: usize,
        value: HirExpr,
        ty: TyKind,
    },
}

#[derive(Debug, Clone)]
pub enum HirExpr {
    IntLit(i64),
    FloatLit(f64),
    BoolLit(bool),
    StringLit(String),
    NoneLit,
    Var {
        name: String,
        ty: TyKind,
    },
    Binary {
        op: ast::BinaryOp,
        left: Box<HirExpr>,
        right: Box<HirExpr>,
        ty: TyKind,
    },
    Unary {
        op: ast::UnaryOp,
        operand: Box<HirExpr>,
        ty: TyKind,
    },
    Call {
        func: String,
        args: Vec<HirExpr>,
        ty: TyKind,
    },
    /// print(expr) — single arg, legacy
    PrintCall {
        arg: Box<HirExpr>,
        arg_ty: TyKind,
    },
    /// str(expr)
    StrCall {
        arg: Box<HirExpr>,
        arg_ty: TyKind,
    },
    // -- Phase 2 nodes --
    /// new ClassName(args...)
    NewObject {
        class_name: String,
        class_id: i64,
        is_structure: bool,
        num_fields: usize,
        args: Vec<HirExpr>,
        has_init: bool,
    },
    /// obj.field (read)
    FieldGet {
        object: Box<HirExpr>,
        field_idx: usize,
        field_ty: TyKind,
    },
    /// obj.method(args) — non-static
    MethodCall {
        object: Box<HirExpr>,
        method_name: String,
        args: Vec<HirExpr>,
        ty: TyKind,
    },
    /// ClassName.static_method(args)
    StaticCall {
        method_name: String,
        args: Vec<HirExpr>,
        ty: TyKind,
    },
    /// [a, b, c]
    ListLit {
        elements: Vec<HirExpr>,
    },
    /// (a, b, c)
    TupleLit {
        elements: Vec<HirExpr>,
    },
    /// { k: v, ... }
    DictLit {
        keys: Vec<HirExpr>,
        values: Vec<HirExpr>,
    },
    /// vector[a, b, c]
    VectorLit {
        elements: Vec<HirExpr>,
    },
    /// container[idx] (read)
    IndexGet {
        object: Box<HirExpr>,
        index: Box<HirExpr>,
        obj_ty: TyKind,
    },
    /// container[start:end] (slice)
    SliceGet {
        object: Box<HirExpr>,
        start: Box<HirExpr>,
        end: Box<HirExpr>,
        obj_ty: TyKind,
    },
    /// Closure creation
    ClosureCreate {
        func_name: String,
        captures: Vec<(String, TyKind)>,
    },
    /// Calling a closure variable
    ClosureCall {
        closure: Box<HirExpr>,
        args: Vec<HirExpr>,
        ret_ty: TyKind,
    },
    /// Read captured variable from __env
    CaptureGet {
        idx: usize,
        ty: TyKind,
    },
    /// len(arg)
    LenCall {
        arg: Box<HirExpr>,
        arg_ty: TyKind,
    },
    /// range(args...) -> iterator
    RangeCall {
        start: Box<HirExpr>,
        stop: Box<HirExpr>,
        step: Box<HirExpr>,
    },
    /// str(bool)
    StrFromBoolCall {
        arg: Box<HirExpr>,
    },
    /// type(value) -> string
    TypeOfCall {
        arg: Box<HirExpr>,
        arg_ty: TyKind,
    },
    /// int(value) -> int64
    IntCastCall {
        arg: Box<HirExpr>,
        arg_ty: TyKind,
    },
    /// float(value) -> float64
    FloatCastCall {
        arg: Box<HirExpr>,
        arg_ty: TyKind,
    },
    /// append(list, item)
    AppendCall {
        list: Box<HirExpr>,
        item: Box<HirExpr>,
        item_ty: TyKind,
    },
    /// self expression (inside methods)
    SelfExpr,
    /// Direct runtime function call (stdlib intrinsics: math/string/io)
    RuntimeIntrinsic {
        func: String,
        args: Vec<HirExpr>,
        arg_types: Vec<TyKind>,
        ret_ty: TyKind,
    },
    /// `await expr` — only legal in async function bodies, only at
    /// statement positions (ADR 0003 §4). `ret_ty` is the inner result
    /// type of the awaited task.
    Await {
        task: Box<HirExpr>,
        ret_ty: TyKind,
    },
    /// `run_task(expr)` — blocking driver for non-async contexts
    /// (ADR 0003 §8). Drives the task to completion via the scheduler
    /// and returns the task's typed inner result. `ret_ty` is recovered
    /// from the async function's declared return type when the argument
    /// is a direct call; otherwise defaults to `Int64`.
    RunTask {
        task: Box<HirExpr>,
        ret_ty: TyKind,
    },
}

impl HirExpr {
    pub fn ty(&self) -> TyKind {
        match self {
            HirExpr::IntLit(_) => TyKind::Int64,
            HirExpr::FloatLit(_) => TyKind::Float64,
            HirExpr::BoolLit(_) => TyKind::Bool,
            HirExpr::StringLit(_) => TyKind::String,
            HirExpr::NoneLit => TyKind::None,
            HirExpr::Var { ty, .. } => *ty,
            HirExpr::Binary { ty, .. } => *ty,
            HirExpr::Unary { ty, .. } => *ty,
            HirExpr::Call { ty, .. } => *ty,
            HirExpr::PrintCall { .. } => TyKind::Void,
            HirExpr::StrCall { .. } => TyKind::String,
            HirExpr::NewObject { .. } => TyKind::Object,
            HirExpr::FieldGet { field_ty, .. } => *field_ty,
            HirExpr::MethodCall { ty, .. } => *ty,
            HirExpr::StaticCall { ty, .. } => *ty,
            HirExpr::ListLit { .. } => TyKind::List,
            HirExpr::TupleLit { .. } => TyKind::Tuple,
            HirExpr::DictLit { .. } => TyKind::Dict,
            HirExpr::VectorLit { .. } => TyKind::Vector,
            HirExpr::IndexGet { obj_ty, .. } => {
                match obj_ty {
                    TyKind::Vector => TyKind::Float64,
                    TyKind::Tensor => TyKind::Float64,
                    TyKind::String => TyKind::String,
                    // For list/tuple/dict, element type unknown at HIR — use Int64 as fallback
                    _ => TyKind::Int64,
                }
            }
            HirExpr::SliceGet { obj_ty, .. } => *obj_ty,
            HirExpr::ClosureCreate { .. } => TyKind::Closure,
            HirExpr::ClosureCall { ret_ty, .. } => *ret_ty,
            HirExpr::CaptureGet { ty, .. } => *ty,
            HirExpr::LenCall { .. } => TyKind::Int64,
            HirExpr::RangeCall { .. } => TyKind::Iterator,
            HirExpr::StrFromBoolCall { .. } => TyKind::String,
            HirExpr::TypeOfCall { .. } => TyKind::String,
            HirExpr::IntCastCall { .. } => TyKind::Int64,
            HirExpr::FloatCastCall { .. } => TyKind::Float64,
            HirExpr::AppendCall { .. } => TyKind::Void,
            HirExpr::SelfExpr => TyKind::Object,
            HirExpr::RuntimeIntrinsic { ret_ty, .. } => *ret_ty,
            HirExpr::Await { ret_ty, .. } => *ret_ty,
            HirExpr::RunTask { ret_ty, .. } => *ret_ty,
        }
    }
}

// ---------------------------------------------------------------------------
// Internal: class/structure info for resolution
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct ClassInfo {
    class_id: i64,
    is_structure: bool,
    fields: Vec<(String, TyKind, usize)>, // (name, ty, index)
    #[allow(dead_code)]
    methods: HashMap<String, TyKind>, // method_name -> return_ty
    static_methods: HashMap<String, TyKind>,
    has_init: bool,
    private_fields: Vec<String>,
    private_methods: Vec<String>,
}

#[derive(Debug, Clone)]
struct FuncSig {
    params: Vec<TyKind>,
    return_ty: TyKind,
    is_async: bool,
}

// ---------------------------------------------------------------------------
// Module resolution context
// ---------------------------------------------------------------------------

/// Compiler-side module resolution inputs.
///
/// This keeps the current source-file behavior intact while allowing callers
/// to add extra directory roots or provide an already-resolved package
/// environment for third-party modules.
#[derive(Debug, Clone, Default)]
pub struct ModuleResolutionContext {
    pub base_dir: Option<PathBuf>,
    pub extra_search_roots: Vec<PathBuf>,
    pub package_env: Option<ResolvedPackageEnvironment>,
}

impl ModuleResolutionContext {
    pub fn new(base_dir: Option<&Path>) -> Self {
        Self {
            base_dir: base_dir.map(|p| p.to_path_buf()),
            extra_search_roots: Vec::new(),
            package_env: None,
        }
    }

    pub fn with_extra_search_root(mut self, root: impl Into<PathBuf>) -> Self {
        self.extra_search_roots.push(root.into());
        self
    }

    pub fn with_extra_search_roots<I>(mut self, roots: I) -> Self
    where
        I: IntoIterator<Item = PathBuf>,
    {
        self.extra_search_roots.extend(roots);
        self
    }

    pub fn with_package_env(mut self, package_env: ResolvedPackageEnvironment) -> Self {
        self.package_env = Some(package_env);
        self
    }
}

/// Resolved package metadata supplied by a higher-level package manager.
///
/// The resolver treats the module path string as the lookup key. A package
/// manager can encode whatever naming/versioning scheme it wants into the key.
#[derive(Debug, Clone, Default)]
pub struct ResolvedPackageEnvironment {
    modules: HashMap<String, ResolvedPackageModule>,
}

impl ResolvedPackageEnvironment {
    pub fn new() -> Self {
        Self {
            modules: HashMap::new(),
        }
    }

    pub fn insert_module(&mut self, module_path: impl Into<String>, module: ResolvedPackageModule) {
        self.modules.insert(module_path.into(), module);
    }

    pub fn get_module(&self, module_path: &str) -> Option<&ResolvedPackageModule> {
        self.modules.get(module_path)
    }
}

/// A resolved module supplied by the package environment.
#[derive(Debug, Clone)]
pub struct ResolvedPackageModule {
    pub source: String,
    pub display_path: String,
    pub canonical_id: String,
    pub base_dir: Option<PathBuf>,
}

impl ResolvedPackageModule {
    pub fn new(
        source: impl Into<String>,
        display_path: impl Into<String>,
        canonical_id: impl Into<String>,
    ) -> Self {
        Self {
            source: source.into(),
            display_path: display_path.into(),
            canonical_id: canonical_id.into(),
            base_dir: None,
        }
    }

    pub fn with_base_dir(mut self, base_dir: impl Into<PathBuf>) -> Self {
        self.base_dir = Some(base_dir.into());
        self
    }
}

// ---------------------------------------------------------------------------
// AST -> HIR lowering
// ---------------------------------------------------------------------------

pub struct HirLowering {
    functions: HashMap<String, FuncSig>,
    classes: HashMap<String, ClassInfo>,
    scopes: Vec<HashMap<String, TyKind>>,
    pub diagnostics: DiagnosticBag,
    next_class_id: i64,
    // Closure support
    current_captures: Option<Vec<(String, TyKind)>>,
    closure_counter: usize,
    current_class: Option<String>,
    /// Phase 4: set while lowering the body of an `async def func`.
    /// Gates `HirExpr::Await` emission and pointer-across-await checks.
    current_async: bool,
    // Module system support
    module_context: ModuleResolutionContext,
    loaded_modules: HashSet<String>,
    exported_symbols: Vec<String>,
    /// Functions imported from other modules (appended to output)
    imported_functions: Vec<HirFunction>,
    /// Classes imported from other modules (appended to output)
    imported_classes: Vec<HirClass>,
    /// Main body statements from imported modules (init code)
    imported_init: Vec<HirStmt>,
    imported_init_modules: HashSet<String>,
    /// C ABI extern function declarations (ADR 0001)
    externs: Vec<HirExternFunction>,
    /// Names of extern functions — calls to these are lowered as RuntimeIntrinsic
    extern_names: HashSet<String>,
}

impl HirLowering {
    pub fn new() -> Self {
        Self::new_with_module_context(None)
    }

    pub fn new_with_module_context(base_dir: Option<&Path>) -> Self {
        Self::new_with_module_resolution_context(ModuleResolutionContext::new(base_dir))
    }

    pub fn new_with_module_resolution_context(module_context: ModuleResolutionContext) -> Self {
        Self {
            functions: HashMap::new(),
            classes: HashMap::new(),
            scopes: vec![HashMap::new()],
            diagnostics: DiagnosticBag::new(),
            next_class_id: 1,
            current_captures: None,
            closure_counter: 0,
            current_class: None,
            current_async: false,
            module_context,
            loaded_modules: HashSet::new(),
            exported_symbols: Vec::new(),
            imported_functions: Vec::new(),
            imported_classes: Vec::new(),
            imported_init: Vec::new(),
            imported_init_modules: HashSet::new(),
            externs: Vec::new(),
            extern_names: HashSet::new(),
        }
    }

    pub fn lower(mut self, program: &ast::Program) -> Result<HirModule, DiagnosticBag> {
        // Pass 0: process imports and exports first
        for decl in &program.decls {
            match decl {
                ast::TopLevelDecl::Import(imp) => {
                    self.process_import(imp);
                }
                ast::TopLevelDecl::Export(exp) => {
                    for name in &exp.names {
                        self.exported_symbols.push(name.node.clone());
                    }
                }
                _ => {}
            }
        }

        // Pass 1: collect all function signatures and class definitions
        for decl in &program.decls {
            match decl {
                ast::TopLevelDecl::Function(f) => {
                    let params: Vec<TyKind> = f
                        .params
                        .iter()
                        .map(|p| self.resolve_type(&p.type_ann))
                        .collect();
                    let return_ty = f
                        .return_type
                        .as_ref()
                        .map(|t| self.resolve_type(t))
                        .unwrap_or(TyKind::Void);
                    self.functions.insert(
                        f.name.node.clone(),
                        FuncSig {
                            params,
                            return_ty,
                            is_async: f.is_async,
                        },
                    );
                }
                ast::TopLevelDecl::Iterator(it) => {
                    let params: Vec<TyKind> = it
                        .params
                        .iter()
                        .map(|p| self.resolve_type(&p.type_ann))
                        .collect();
                    self.functions.insert(
                        it.name.node.clone(),
                        FuncSig {
                            params,
                            return_ty: TyKind::Iterator,
                            is_async: false,
                        },
                    );
                }
                ast::TopLevelDecl::Class(c) => {
                    self.register_class(c, false);
                }
                ast::TopLevelDecl::Structure(s) => {
                    self.register_structure(s);
                }
                ast::TopLevelDecl::Extern(e) => {
                    self.register_extern(e);
                }
                _ => {}
            }
        }

        // Pass 2: lower everything
        let mut hir_functions = Vec::new();
        let mut hir_classes = Vec::new();
        let mut main_body = Vec::new();

        // Prepend imported module init code (runs before current module's top-level)
        main_body.extend(self.imported_init.drain(..));

        for decl in &program.decls {
            match decl {
                ast::TopLevelDecl::Function(f) => {
                    hir_functions.push(self.lower_function(f));
                }
                ast::TopLevelDecl::Iterator(it) => {
                    hir_functions.push(self.lower_iterator(it));
                }
                ast::TopLevelDecl::Class(c) => {
                    let hir_class = self.lower_class(c, false);
                    // Collect methods into top-level functions
                    for m in &hir_class.methods {
                        hir_functions.push(m.clone());
                    }
                    for m in &hir_class.static_methods {
                        hir_functions.push(m.clone());
                    }
                    if let Some(ref init) = hir_class.init_method {
                        hir_functions.push(init.clone());
                    }
                    hir_classes.push(hir_class);
                }
                ast::TopLevelDecl::Structure(s) => {
                    let hir_class = self.lower_structure(s);
                    for m in &hir_class.methods {
                        hir_functions.push(m.clone());
                    }
                    for m in &hir_class.static_methods {
                        hir_functions.push(m.clone());
                    }
                    if let Some(ref init) = hir_class.init_method {
                        hir_functions.push(init.clone());
                    }
                    hir_classes.push(hir_class);
                }
                ast::TopLevelDecl::VarDecl(v) => {
                    main_body.push(self.lower_var_decl(v));
                }
                ast::TopLevelDecl::Stmt(s) => {
                    main_body.extend(self.lower_stmt(s));
                }
                _ => {}
            }
        }

        // Prepend imported functions and classes
        let mut all_functions = self.imported_functions.drain(..).collect::<Vec<_>>();
        all_functions.extend(hir_functions);
        let mut all_classes = self.imported_classes.drain(..).collect::<Vec<_>>();
        all_classes.extend(hir_classes);

        if self.diagnostics.has_errors() {
            return Err(self.diagnostics);
        }

        Ok(HirModule {
            functions: all_functions,
            main_body,
            classes: all_classes,
            externs: std::mem::take(&mut self.externs),
        })
    }

    // -- C ABI extern registration (ADR 0001) --

    fn register_extern(&mut self, e: &ast::ExternDecl) {
        // v1 only accepts "C" ABI. The parser validates this, but double-check.
        if e.abi.node != "C" {
            self.diagnostics.error(
                e.abi.span,
                format!(
                    "extern ABI '{}' is not supported in v1 — only \"C\" is allowed",
                    e.abi.node
                ),
            );
            return;
        }

        // Resolve and validate parameter types (ADR 0001 restricts to primitives).
        let mut param_tys: Vec<TyKind> = Vec::new();
        for p in &e.params {
            let ty = self.resolve_type(&p.type_ann);
            if !Self::is_extern_legal_ty(ty) {
                self.diagnostics.error(
                    p.span,
                    format!(
                        "type not supported across extern boundary in v1 (param '{}')",
                        p.name.node
                    ),
                );
            }
            param_tys.push(ty);
        }

        // Return type (Void is explicit absence).
        let return_ty = e
            .return_type
            .as_ref()
            .map(|t| self.resolve_type(t))
            .unwrap_or(TyKind::Void);
        if return_ty != TyKind::Void && !Self::is_extern_legal_ty(return_ty) {
            self.diagnostics.error(
                e.span,
                format!(
                    "return type not supported across extern boundary in v1 (function '{}')",
                    e.name.node
                ),
            );
        }

        // Register as callable. The call site will emit RuntimeIntrinsic via extern_names.
        self.functions.insert(
            e.name.node.clone(),
            FuncSig {
                params: param_tys.clone(),
                return_ty,
                is_async: false,
            },
        );
        self.extern_names.insert(e.name.node.clone());
        self.externs.push(HirExternFunction {
            name: e.name.node.clone(),
            params: param_tys,
            return_ty,
        });
    }

    fn is_extern_legal_ty(ty: TyKind) -> bool {
        matches!(
            ty,
            TyKind::Int64 | TyKind::Float64 | TyKind::Bool | TyKind::String
        )
    }

    // -- Module system: import processing --

    fn resolve_module_source(&self, module_path: &[ast::Spanned<String>]) -> Option<ModuleSource> {
        // 1. Embedded stdlib takes priority — always available regardless of cwd
        if module_path.len() == 1 {
            if let Some(src) = lookup_embedded_stdlib(&module_path[0].node) {
                return Some(ModuleSource::Embedded {
                    virtual_name: format!("<stdlib>/{}.tq", module_path[0].node),
                    source: src,
                });
            }
        }

        // 2. User modules resolved relative to the importing file
        if let Some(base) = self.module_context.base_dir.as_ref() {
            if let Some(file_path) = resolve_module_file(base, module_path) {
                return Some(ModuleSource::File(file_path));
            }

            // base_dir/stdlib/<segments>.tq (local project stdlib override)
            let mut stdlib_path = base.to_path_buf();
            stdlib_path.push("stdlib");
            for segment in module_path {
                stdlib_path.push(&segment.node);
            }
            stdlib_path.set_extension("tq");
            if stdlib_path.exists() {
                return Some(ModuleSource::File(stdlib_path));
            }
        }

        // 3. Package environment supplied by the caller.
        let module_key = module_path_key(module_path);
        if let Some(package_env) = self.module_context.package_env.as_ref() {
            if let Some(module) = package_env.get_module(&module_key) {
                return Some(ModuleSource::Package {
                    source: module.source.clone(),
                    display_path: module.display_path.clone(),
                    canonical_id: module.canonical_id.clone(),
                    base_dir: module.base_dir.clone(),
                });
            }
        }

        // 4. Additional search roots supplied by the caller.
        for root in &self.module_context.extra_search_roots {
            if let Some(file_path) = resolve_module_file(root, module_path) {
                return Some(ModuleSource::File(file_path));
            }
            let mut stdlib_path = root.to_path_buf();
            stdlib_path.push("stdlib");
            for segment in module_path {
                stdlib_path.push(&segment.node);
            }
            stdlib_path.set_extension("tq");
            if stdlib_path.exists() {
                return Some(ModuleSource::File(stdlib_path));
            }
        }

        None
    }

    fn process_import(&mut self, imp: &ast::ImportDecl) {
        let module_source_kind = match self.resolve_module_source(&imp.module_path) {
            Some(s) => s,
            None => {
                let mod_name: Vec<&str> = imp.module_path.iter().map(|s| s.node.as_str()).collect();
                self.diagnostics.error(
                    imp.span,
                    format!("cannot find module '{}'", mod_name.join(".")),
                );
                return;
            }
        };

        // Resolve canonical identity for the loaded-modules guard,
        // and extract the module source text + display path + base dir.
        let (module_source, display_path, canonical_id, module_base): (
            String,
            String,
            String,
            Option<PathBuf>,
        ) = match module_source_kind {
            ModuleSource::File(file_path) => {
                let canonical = file_path
                    .canonicalize()
                    .unwrap_or_else(|_| file_path.clone());
                let src = match std::fs::read_to_string(&file_path) {
                    Ok(s) => s,
                    Err(e) => {
                        self.diagnostics.error(
                            imp.span,
                            format!("cannot read module '{}': {}", file_path.display(), e),
                        );
                        return;
                    }
                };
                let display = file_path.display().to_string();
                let base = file_path.parent().map(|p| p.to_path_buf());
                (src, display, canonical.display().to_string(), base)
            }
            ModuleSource::Embedded {
                virtual_name,
                source,
            } => {
                // Use the virtual name as the canonical id. No filesystem base.
                (source.to_string(), virtual_name.clone(), virtual_name, None)
            }
            ModuleSource::Package {
                source,
                display_path,
                canonical_id,
                base_dir,
            } => (source, display_path, canonical_id, base_dir),
        };

        if self.loaded_modules.contains(&canonical_id) {
            return;
        }
        self.loaded_modules.insert(canonical_id.clone());

        let (module_ast, parse_diag) = crate::parser::parse(&module_source);
        if parse_diag.has_errors() {
            self.diagnostics.error(
                imp.span,
                format!(
                    "parse error in module '{}': {}",
                    display_path,
                    parse_diag.format(&module_source, &display_path)
                ),
            );
            return;
        }

        // Lower the imported module with its own context
        let mut sub_lowering =
            HirLowering::new_with_module_resolution_context(ModuleResolutionContext {
                base_dir: module_base,
                extra_search_roots: self.module_context.extra_search_roots.clone(),
                package_env: self.module_context.package_env.clone(),
            });
        // Share loaded_modules set to prevent circular loading
        sub_lowering.loaded_modules = self.loaded_modules.clone();
        // Continue class ID numbering to avoid conflicts
        sub_lowering.next_class_id = self.next_class_id;

        let module_hir = match sub_lowering.lower(&module_ast) {
            Ok(m) => m,
            Err(diag) => {
                self.diagnostics.error(
                    imp.span,
                    format!(
                        "error in module '{}': {}",
                        display_path,
                        diag.format(&module_source, &display_path)
                    ),
                );
                return;
            }
        };

        // Update our class ID counter to avoid conflicts
        // (sub_lowering was consumed by .lower(), but we bumped next_class_id before)
        self.next_class_id += module_hir.classes.len() as i64;

        // Collect the module's exported symbols
        // By default, all top-level symbols are accessible (if no export decl, everything is public)
        let has_exports = module_ast
            .decls
            .iter()
            .any(|d| matches!(d, ast::TopLevelDecl::Export(_)));
        let mut exported_names: HashSet<String> = HashSet::new();
        if has_exports {
            for decl in &module_ast.decls {
                if let ast::TopLevelDecl::Export(exp) = decl {
                    for name in &exp.names {
                        exported_names.insert(name.node.clone());
                    }
                }
            }
        }

        // Determine which symbols to import based on ImportItems
        let filter: Box<dyn Fn(&str) -> bool> = match &imp.items {
            ast::ImportItems::Module => {
                // `import math;` — import all exported symbols
                if has_exports {
                    Box::new(move |name: &str| exported_names.contains(name))
                } else {
                    Box::new(|_: &str| true)
                }
            }
            ast::ImportItems::Names(names) => {
                let name_set: HashSet<String> = names.iter().map(|n| n.node.clone()).collect();
                if has_exports {
                    // Check that requested names are actually exported
                    for name in names {
                        if !exported_names.contains(&name.node) {
                            self.diagnostics.error(
                                name.span,
                                format!("'{}' is not exported from module", name.node),
                            );
                        }
                    }
                    Box::new(move |name: &str| {
                        name_set.contains(name) && exported_names.contains(name)
                    })
                } else {
                    Box::new(move |name: &str| name_set.contains(name))
                }
            }
            ast::ImportItems::Wildcard => {
                // `from math import *` — import all exported symbols
                if has_exports {
                    Box::new(move |name: &str| exported_names.contains(name))
                } else {
                    Box::new(|_: &str| true)
                }
            }
        };

        // Import matching functions (register their signatures)
        for func in &module_hir.functions {
            let base_name = &func.name;
            if filter(base_name) || base_name.contains('_') {
                let params: Vec<TyKind> = func.params.iter().map(|p| p.ty).collect();
                self.functions.insert(
                    func.name.clone(),
                    FuncSig {
                        params,
                        return_ty: func.return_ty,
                        is_async: func.is_async,
                    },
                );
                if !self
                    .imported_functions
                    .iter()
                    .any(|existing| existing.name == func.name)
                {
                    self.imported_functions.push(func.clone());
                }
            }
        }

        // Import matching classes
        for class in &module_hir.classes {
            if !filter(&class.name) {
                continue;
            }
            let fields = class
                .fields
                .iter()
                .map(|field| (field.name.clone(), field.ty, field.index))
                .collect::<Vec<_>>();
            let mut methods = HashMap::new();
            let mut static_methods = HashMap::new();
            let private_fields = class
                .fields
                .iter()
                .filter(|field| field.is_private)
                .map(|field| field.name.clone())
                .collect::<Vec<_>>();

            if let Some(ref init) = class.init_method {
                self.functions.insert(
                    init.name.clone(),
                    FuncSig {
                        params: init.params.iter().map(|p| p.ty).collect(),
                        return_ty: init.return_ty,
                        is_async: false,
                    },
                );
            }
            for m in &class.methods {
                let ret_ty = m.return_ty;
                let method_base = m
                    .name
                    .strip_prefix(&format!("{}_", class.name))
                    .unwrap_or(&m.name);
                methods.insert(method_base.to_string(), ret_ty);
                self.functions.insert(
                    m.name.clone(),
                    FuncSig {
                        params: m.params.iter().map(|p| p.ty).collect(),
                        return_ty: ret_ty,
                        is_async: m.is_async,
                    },
                );
            }
            for m in &class.static_methods {
                let ret_ty = m.return_ty;
                let method_base = m
                    .name
                    .strip_prefix(&format!("{}_", class.name))
                    .unwrap_or(&m.name);
                static_methods.insert(method_base.to_string(), ret_ty);
                self.functions.insert(
                    m.name.clone(),
                    FuncSig {
                        params: m.params.iter().map(|p| p.ty).collect(),
                        return_ty: ret_ty,
                        is_async: m.is_async,
                    },
                );
            }

            self.classes.insert(
                class.name.clone(),
                ClassInfo {
                    class_id: class.class_id,
                    is_structure: class.is_structure,
                    fields,
                    methods,
                    static_methods,
                    has_init: class.init_method.is_some(),
                    private_fields,
                    private_methods: Vec::new(),
                },
            );

            if !self
                .imported_classes
                .iter()
                .any(|existing| existing.name == class.name)
            {
                self.imported_classes.push(class.clone());
            }
        }

        // Import module initialization code (top-level statements)
        if self.imported_init_modules.insert(canonical_id) {
            self.imported_init.extend(module_hir.main_body);
        }

        // Propagate extern declarations from imported modules so codegen
        // sees them and the importing scope can also call them.
        for ext in module_hir.externs {
            if !self.extern_names.contains(&ext.name) {
                self.functions.insert(
                    ext.name.clone(),
                    FuncSig {
                        params: ext.params.clone(),
                        return_ty: ext.return_ty,
                        is_async: false,
                    },
                );
                self.extern_names.insert(ext.name.clone());
                self.externs.push(ext);
            }
        }

        // Update loaded_modules with what the sub-module loaded
        // (already done since sub_lowering started with our set)
    }

    // -- Class/Structure registration (Pass 1) --

    fn register_class(&mut self, c: &ast::ClassDecl, is_structure: bool) {
        let class_id = self.next_class_id;
        self.next_class_id += 1;

        // Pre-register class name so self-referencing return types resolve
        self.classes.insert(
            c.name.node.clone(),
            ClassInfo {
                class_id,
                is_structure,
                fields: Vec::new(),
                methods: HashMap::new(),
                static_methods: HashMap::new(),
                has_init: false,
                private_fields: Vec::new(),
                private_methods: Vec::new(),
            },
        );

        let mut fields = Vec::new();
        let mut methods = HashMap::new();
        let mut static_methods = HashMap::new();
        let mut has_init = false;
        let mut field_idx = 0;
        let mut private_fields = Vec::new();
        let mut private_methods = Vec::new();

        for member in &c.members {
            match member {
                ast::ClassMember::Field(f) => {
                    let ty = self.resolve_type(&f.type_ann);
                    let is_private = f.annotations.iter().any(|a| a.name.node == "private");
                    if is_private {
                        private_fields.push(f.name.node.clone());
                    }
                    fields.push((f.name.node.clone(), ty, field_idx));
                    field_idx += 1;
                }
                ast::ClassMember::Method(m) => {
                    let is_static = m.annotations.iter().any(|a| a.name.node == "static");
                    let is_private = m.annotations.iter().any(|a| a.name.node == "private");
                    let ret_ty = m
                        .return_type
                        .as_ref()
                        .map(|t| self.resolve_type(t))
                        .unwrap_or(TyKind::Void);
                    let mangled = format!("{}_{}", c.name.node, m.name.node);
                    if m.name.node == "_init" {
                        has_init = true;
                    }
                    if is_private {
                        private_methods.push(m.name.node.clone());
                    }
                    if is_static {
                        static_methods.insert(m.name.node.clone(), ret_ty);
                    } else {
                        methods.insert(m.name.node.clone(), ret_ty);
                    }
                    // Register mangled function
                    let params: Vec<TyKind> = if is_static {
                        m.params
                            .iter()
                            .map(|p| self.resolve_type(&p.type_ann))
                            .collect()
                    } else {
                        let mut ps = vec![TyKind::Object]; // self
                        ps.extend(m.params.iter().map(|p| self.resolve_type(&p.type_ann)));
                        ps
                    };
                    self.functions.insert(
                        mangled,
                        FuncSig {
                            params,
                            return_ty: ret_ty,
                            is_async: m.is_async,
                        },
                    );
                }
            }
        }

        // Update with complete info
        self.classes.insert(
            c.name.node.clone(),
            ClassInfo {
                class_id,
                is_structure,
                fields,
                methods,
                static_methods,
                has_init,
                private_fields,
                private_methods,
            },
        );
    }

    fn register_structure(&mut self, s: &ast::StructureDecl) {
        let class_id = self.next_class_id;
        self.next_class_id += 1;
        let mut fields = Vec::new();
        let mut methods = HashMap::new();
        let static_methods = HashMap::new();
        let mut field_idx = 0;

        for member in &s.members {
            match member {
                ast::StructureMember::Field(f) => {
                    let ty = self.resolve_type(&f.type_ann);
                    fields.push((f.name.node.clone(), ty, field_idx));
                    field_idx += 1;
                }
                ast::StructureMember::Method(m) => {
                    let ret_ty = m
                        .return_type
                        .as_ref()
                        .map(|t| self.resolve_type(t))
                        .unwrap_or(TyKind::Void);
                    methods.insert(m.name.node.clone(), ret_ty);
                    let mangled = format!("{}_{}", s.name.node, m.name.node);
                    let mut params = vec![TyKind::Object];
                    params.extend(m.params.iter().map(|p| self.resolve_type(&p.type_ann)));
                    self.functions.insert(
                        mangled,
                        FuncSig {
                            params,
                            return_ty: ret_ty,
                            is_async: m.is_async,
                        },
                    );
                }
            }
        }

        self.classes.insert(
            s.name.node.clone(),
            ClassInfo {
                class_id,
                is_structure: true,
                fields,
                methods,
                static_methods,
                has_init: false,
                private_fields: Vec::new(),
                private_methods: Vec::new(),
            },
        );
    }

    // -- Class/Structure lowering (Pass 2) --

    fn lower_class(&mut self, c: &ast::ClassDecl, _is_structure: bool) -> HirClass {
        let info = self.classes.get(&c.name.node).unwrap().clone();
        let mut fields = Vec::new();
        let mut methods = Vec::new();
        let mut static_methods = Vec::new();
        let mut init_method = None;

        self.current_class = Some(c.name.node.clone());

        for member in &c.members {
            match member {
                ast::ClassMember::Field(f) => {
                    let ty = self.resolve_type(&f.type_ann);
                    let is_private = f.annotations.iter().any(|a| a.name.node == "private");
                    let default = f.default.as_ref().map(|e| self.lower_expr(e));
                    let idx = fields.len();
                    fields.push(HirField {
                        name: f.name.node.clone(),
                        ty,
                        index: idx,
                        default,
                        is_private,
                    });
                }
                ast::ClassMember::Method(m) => {
                    let is_static = m.annotations.iter().any(|a| a.name.node == "static");
                    let mangled = format!("{}_{}", c.name.node, m.name.node);

                    if m.name.node == "_init" {
                        let func = self.lower_method(m, &c.name.node, false);
                        init_method = Some(HirFunction {
                            name: mangled,
                            ..func
                        });
                    } else if is_static {
                        let func = self.lower_method(m, &c.name.node, true);
                        static_methods.push(HirFunction {
                            name: mangled,
                            ..func
                        });
                    } else {
                        let func = self.lower_method(m, &c.name.node, false);
                        methods.push(HirFunction {
                            name: mangled,
                            ..func
                        });
                    }
                }
            }
        }

        self.current_class = None;

        HirClass {
            name: c.name.node.clone(),
            class_id: info.class_id,
            is_structure: false,
            fields,
            methods,
            static_methods,
            init_method,
        }
    }

    fn lower_structure(&mut self, s: &ast::StructureDecl) -> HirClass {
        let info = self.classes.get(&s.name.node).unwrap().clone();
        let mut fields = Vec::new();
        let mut methods = Vec::new();

        self.current_class = Some(s.name.node.clone());

        for member in &s.members {
            match member {
                ast::StructureMember::Field(f) => {
                    let ty = self.resolve_type(&f.type_ann);
                    let default = f.default.as_ref().map(|e| self.lower_expr(e));
                    let idx = fields.len();
                    fields.push(HirField {
                        name: f.name.node.clone(),
                        ty,
                        index: idx,
                        default,
                        is_private: false,
                    });
                }
                ast::StructureMember::Method(m) => {
                    let mangled = format!("{}_{}", s.name.node, m.name.node);
                    let func = self.lower_method(m, &s.name.node, false);
                    methods.push(HirFunction {
                        name: mangled,
                        ..func
                    });
                }
            }
        }

        self.current_class = None;

        HirClass {
            name: s.name.node.clone(),
            class_id: info.class_id,
            is_structure: true,
            fields,
            methods,
            static_methods: Vec::new(),
            init_method: None,
        }
    }

    fn lower_method(
        &mut self,
        m: &ast::FunctionDecl,
        class_name: &str,
        is_static: bool,
    ) -> HirFunction {
        self.push_scope();

        let mut params = Vec::new();
        if !is_static {
            self.define_var("self", TyKind::Object);
            params.push(HirParam {
                name: "self".to_string(),
                ty: TyKind::Object,
            });
        }
        for p in &m.params {
            let ty = self.resolve_type(&p.type_ann);
            self.define_var(&p.name.node, ty);
            params.push(HirParam {
                name: p.name.node.clone(),
                ty,
            });
        }

        // Make class fields accessible via self
        let _class_info = self.classes.get(class_name).cloned();

        let return_ty = m
            .return_type
            .as_ref()
            .map(|t| self.resolve_type(t))
            .unwrap_or(TyKind::Void);

        let old_class = self.current_class.clone();
        self.current_class = Some(class_name.to_string());
        let prev_async = self.current_async;
        self.current_async = m.is_async;
        let body = self.lower_block(&m.body);
        self.current_async = prev_async;
        self.current_class = old_class;

        self.pop_scope();

        HirFunction {
            name: m.name.node.clone(),
            params,
            return_ty,
            body,
            is_closure_body: false,
            captures: Vec::new(),
            is_async: m.is_async,
        }
    }

    // -- Iterator lowering --

    fn lower_iterator(&mut self, it: &ast::IteratorDecl) -> HirFunction {
        self.push_scope();

        let mut params = Vec::new();
        for p in &it.params {
            let ty = self.resolve_type(&p.type_ann);
            self.define_var(&p.name.node, ty);
            params.push(HirParam {
                name: p.name.node.clone(),
                ty,
            });
        }

        // Lower body — yield statements will be preserved
        let inner_body = self.lower_block(&it.body);
        self.pop_scope();

        // Wrap: iter_begin, body (with yields), iter_end, return
        let mut body = Vec::new();
        body.push(HirStmt::Expr(HirExpr::Call {
            func: "__iter_begin".to_string(),
            args: vec![],
            ty: TyKind::Void,
        }));
        body.extend(inner_body);
        // Return iter_end result
        body.push(HirStmt::Return(Some(HirExpr::Call {
            func: "__iter_end".to_string(),
            args: vec![],
            ty: TyKind::Iterator,
        })));

        HirFunction {
            name: it.name.node.clone(),
            params,
            return_ty: TyKind::Iterator,
            body,
            is_closure_body: false,
            captures: Vec::new(),
            is_async: false,
        }
    }

    // -- Type resolution --

    fn resolve_type(&self, type_ref: &ast::TypeRef) -> TyKind {
        let path: Vec<&str> = type_ref.segments.iter().map(|s| s.node.as_str()).collect();
        match path.as_slice() {
            ["Number", "int8" | "int16" | "int32" | "int64"] => TyKind::Int64,
            ["Number", "uint8" | "uint16" | "uint32" | "uint64"] => TyKind::Int64,
            ["Number", "float16" | "float32" | "float64"] => TyKind::Float64,
            ["Number", "decimal128" | "decimal256"] => TyKind::Float64,
            ["Const", "bool"] => TyKind::Bool,
            ["Character", "string" | "document"] => TyKind::String,
            ["Character", "char"] => TyKind::Int64,
            ["Const", "none"] => TyKind::None,
            ["Dataset", "list"] => TyKind::List,
            ["Dataset", "tuple"] => TyKind::Tuple,
            ["Dataset", "dict"] => TyKind::Dict,
            ["Dataset", "vector"] => TyKind::Vector,
            ["Dataset", "tensor"] => TyKind::Tensor,
            ["Extended", "Function"] => TyKind::Closure,
            ["Extended", "Iterator"] => TyKind::Iterator,
            ["Extended", "Class"] => TyKind::Object,
            ["Extended", "Structure"] => TyKind::Object,
            ["Extended", "AsyncTask"] => TyKind::Task,
            ["Extended", "Tensor"] => TyKind::Tensor,
            // Phase 3 aliases: Parameter is tensor-like; Module uses list handles for now.
            ["Extended", "Parameter"] => TyKind::Tensor,
            ["Extended", "Module"] => TyKind::List,
            ["Exception", "Exception"] => TyKind::Exception,
            ["Exception", "Error"] => TyKind::Exception,
            [name] => {
                // Single-segment: check if it's a class/structure name
                if self.classes.contains_key(*name) {
                    TyKind::Object
                } else {
                    TyKind::Void
                }
            }
            _ => TyKind::Void,
        }
    }

    // -- Function lowering --

    fn lower_function(&mut self, f: &ast::FunctionDecl) -> HirFunction {
        self.push_scope();
        let mut params = Vec::new();
        for p in &f.params {
            let ty = self.resolve_type(&p.type_ann);
            self.define_var(&p.name.node, ty);
            params.push(HirParam {
                name: p.name.node.clone(),
                ty,
            });
        }
        let return_ty = f
            .return_type
            .as_ref()
            .map(|t| self.resolve_type(t))
            .unwrap_or(TyKind::Void);
        let prev_async = self.current_async;
        self.current_async = f.is_async;
        let body = self.lower_block(&f.body);
        self.current_async = prev_async;
        self.pop_scope();

        HirFunction {
            name: f.name.node.clone(),
            params,
            return_ty,
            body,
            is_closure_body: false,
            captures: Vec::new(),
            is_async: f.is_async,
        }
    }

    // -- Block and statement lowering --

    fn lower_block(&mut self, block: &ast::Block) -> Vec<HirStmt> {
        let mut stmts = Vec::new();
        for s in &block.stmts {
            stmts.extend(self.lower_stmt(s));
        }
        stmts
    }

    fn lower_stmt(&mut self, stmt: &ast::Stmt) -> Vec<HirStmt> {
        match stmt {
            ast::Stmt::VarDecl(v) => vec![self.lower_var_decl(v)],
            ast::Stmt::Assign(a) => self.lower_assign(a),
            ast::Stmt::Expr(e) => vec![HirStmt::Expr(self.lower_expr(&e.expr))],
            ast::Stmt::If(i) => vec![self.lower_if(i)],
            ast::Stmt::While(w) => vec![self.lower_while(w)],
            ast::Stmt::For(f) => vec![self.lower_for(f)],
            ast::Stmt::Return(r) => {
                vec![HirStmt::Return(
                    r.value.as_ref().map(|e| self.lower_expr_allow_await(e)),
                )]
            }
            ast::Stmt::Break(_) => vec![HirStmt::Break],
            ast::Stmt::Continue(_) => vec![HirStmt::Continue],
            ast::Stmt::Block(b) => self.lower_block(b),
            ast::Stmt::Try(t) => vec![self.lower_try(t)],
            ast::Stmt::Raise(r) => vec![HirStmt::Raise {
                expr: self.lower_expr(&r.expr),
            }],
            ast::Stmt::Giveup(g) => vec![HirStmt::Giveup {
                expr: self.lower_expr(&g.expr),
            }],
            ast::Stmt::Yield(y) => {
                let expr = self.lower_expr(&y.expr);
                let expr_ty = expr.ty();
                vec![HirStmt::Yield { expr, expr_ty }]
            }
        }
    }

    fn lower_var_decl(&mut self, v: &ast::VarDeclStmt) -> HirStmt {
        let init = v.init.as_ref().map(|e| self.lower_expr_allow_await(e));
        let ty = if let Some(ref type_ann) = v.type_ann {
            self.resolve_type(type_ann)
        } else if let Some(ref init_expr) = init {
            init_expr.ty()
        } else {
            TyKind::None
        };
        let init = init.unwrap_or(match ty {
            TyKind::Int64 => HirExpr::IntLit(0),
            TyKind::Float64 => HirExpr::FloatLit(0.0),
            TyKind::Bool => HirExpr::BoolLit(false),
            TyKind::String => HirExpr::StringLit(String::new()),
            _ => HirExpr::NoneLit,
        });
        self.define_var(&v.name.node, ty);
        // Track variable→class mapping for method resolution
        match &init {
            HirExpr::NewObject { class_name, .. } => {
                VAR_CLASS_MAP.with(|m| {
                    m.borrow_mut()
                        .insert(v.name.node.clone(), class_name.clone());
                });
            }
            HirExpr::Call { ref func, .. } => {
                // Regular call like Point_origin — extract class name
                self.track_var_class(&v.name.node, func);
            }
            HirExpr::StaticCall {
                ref method_name, ..
            } => {
                self.track_var_class(&v.name.node, method_name);
            }
            _ => {}
        }
        HirStmt::Let {
            name: v.name.node.clone(),
            ty,
            init,
        }
    }

    fn lower_assign(&mut self, a: &ast::AssignStmt) -> Vec<HirStmt> {
        let value = self.lower_expr_allow_await(&a.value);

        match &a.target.node {
            ast::ExprKind::Ident(name) => {
                // Check if assigning to a captured variable inside a closure
                if let Some(ref captures) = self.current_captures {
                    if let Some(pos) = captures.iter().position(|(n, _)| n == name) {
                        let ty = captures[pos].1;
                        return vec![HirStmt::CaptureSet {
                            idx: pos,
                            value,
                            ty,
                        }];
                    }
                }
                if let Some(ty) = self.lookup_var(name) {
                    if ty == TyKind::None && value.ty() != TyKind::None {
                        self.define_var(name, value.ty());
                    }
                }
                vec![HirStmt::Assign {
                    name: name.clone(),
                    value,
                }]
            }
            ast::ExprKind::MemberAccess { object, field } => {
                let obj = self.lower_expr(object);
                // Look up field index
                if let Some((field_idx, field_ty)) = self.resolve_field(&obj, &field.node) {
                    vec![HirStmt::FieldAssign {
                        object: obj,
                        field_idx,
                        field_ty,
                        value,
                    }]
                } else {
                    vec![HirStmt::Expr(value)]
                }
            }
            ast::ExprKind::Index { object, index } => {
                let obj = self.lower_expr(object);
                let obj_ty = obj.ty();
                if let ast::IndexKind::Single(idx_expr) = index {
                    let idx = self.lower_expr(idx_expr);
                    vec![HirStmt::IndexAssign {
                        object: obj,
                        index: idx,
                        value,
                        obj_ty,
                    }]
                } else {
                    vec![HirStmt::Expr(value)]
                }
            }
            _ => vec![HirStmt::Expr(value)],
        }
    }

    fn lower_if(&mut self, i: &ast::IfStmt) -> HirStmt {
        let cond = self.lower_expr(&i.condition);
        self.push_scope();
        let then_body = self.lower_block(&i.body);
        self.pop_scope();

        let mut elif_branches = Vec::new();
        for elif in &i.elif_clauses {
            let elif_cond = self.lower_expr(&elif.condition);
            self.push_scope();
            let elif_body = self.lower_block(&elif.body);
            self.pop_scope();
            elif_branches.push((elif_cond, elif_body));
        }

        let else_body = if let Some(ref else_block) = i.else_body {
            self.push_scope();
            let body = self.lower_block(else_block);
            self.pop_scope();
            body
        } else {
            vec![]
        };

        HirStmt::If {
            cond,
            then_body,
            elif_branches,
            else_body,
        }
    }

    fn lower_while(&mut self, w: &ast::WhileStmt) -> HirStmt {
        let cond = self.lower_expr(&w.condition);
        self.push_scope();
        let body = self.lower_block(&w.body);
        self.pop_scope();
        HirStmt::While { cond, body }
    }

    fn lower_for(&mut self, f: &ast::ForStmt) -> HirStmt {
        let iterable = self.lower_expr(&f.iterable);
        self.push_scope();
        // For variable type depends on what we're iterating
        let var_ty = TyKind::Int64; // default
        self.define_var(&f.var.node, var_ty);
        let body = self.lower_block(&f.body);
        self.pop_scope();
        match iterable {
            HirExpr::RangeCall { start, stop, step } => HirStmt::ForRange {
                var: f.var.node.clone(),
                var_ty,
                start: *start,
                stop: *stop,
                step: *step,
                body,
            },
            iterable => HirStmt::For {
                var: f.var.node.clone(),
                var_ty,
                iter_ty: iterable.ty(),
                iterable,
                body,
            },
        }
    }

    fn lower_try(&mut self, t: &ast::TryStmt) -> HirStmt {
        self.push_scope();
        let body = self.lower_block(&t.body);
        self.pop_scope();

        let mut except_var = None;
        let mut except_body = Vec::new();
        if let Some(first_except) = t.except_clauses.first() {
            if let Some(ref name) = first_except.name {
                except_var = Some(name.node.clone());
            }
            self.push_scope();
            if let Some(ref var_name) = except_var {
                self.define_var(var_name, TyKind::String);
            }
            except_body = self.lower_block(&first_except.body);
            self.pop_scope();
        }

        let finally_body = if let Some(ref fin) = t.finally {
            self.push_scope();
            let fb = self.lower_block(fin);
            self.pop_scope();
            fb
        } else {
            vec![]
        };

        HirStmt::Try {
            body,
            except_var,
            except_body,
            finally_body,
        }
    }

    // -- Expression lowering --

    fn lower_expr(&mut self, expr: &ast::Expr) -> HirExpr {
        match &expr.node {
            ast::ExprKind::IntLiteral(s) => HirExpr::IntLit(self.parse_int(s)),
            ast::ExprKind::FloatLiteral(s) => HirExpr::FloatLit(self.parse_float(s)),
            ast::ExprKind::BoolLiteral(b) => HirExpr::BoolLit(*b),
            ast::ExprKind::StringLiteral(s) => HirExpr::StringLit(self.unescape_string(s)),
            ast::ExprKind::NoneLiteral => HirExpr::NoneLit,
            ast::ExprKind::CharLiteral(s) => {
                let ch = self.unescape_char(s);
                HirExpr::IntLit(ch as i64)
            }
            ast::ExprKind::Ident(name) => {
                // Check if we're inside a closure and this is a captured variable
                if let Some(ref captures) = self.current_captures {
                    if let Some(pos) = captures.iter().position(|(n, _)| n == name) {
                        let ty = captures[pos].1;
                        return HirExpr::CaptureGet { idx: pos, ty };
                    }
                }
                let ty = self.lookup_var(name).unwrap_or(TyKind::None);
                HirExpr::Var {
                    name: name.clone(),
                    ty,
                }
            }
            ast::ExprKind::SelfExpr => HirExpr::SelfExpr,
            ast::ExprKind::BinaryOp { op, left, right } => {
                let left = self.lower_expr(left);
                let right = self.lower_expr(right);
                let ty = self.binary_result_type(*op, left.ty(), right.ty());
                HirExpr::Binary {
                    op: *op,
                    left: Box::new(left),
                    right: Box::new(right),
                    ty,
                }
            }
            ast::ExprKind::UnaryOp { op, operand } => {
                let operand = self.lower_expr(operand);
                let ty = match op {
                    ast::UnaryOp::Neg => operand.ty(),
                    ast::UnaryOp::Not => TyKind::Bool,
                    ast::UnaryOp::BitNot => operand.ty(),
                };
                HirExpr::Unary {
                    op: *op,
                    operand: Box::new(operand),
                    ty,
                }
            }
            ast::ExprKind::Call { callee, args } => self.lower_call(callee, args),
            ast::ExprKind::Grouped(inner) => self.lower_expr(inner),
            ast::ExprKind::MemberAccess { object, field } => {
                self.lower_member_access(object, &field.node)
            }
            ast::ExprKind::New { type_ref, args } => self.lower_new(type_ref, args),
            ast::ExprKind::StructLiteral { type_name, fields } => {
                self.lower_struct_literal(type_name, fields)
            }
            ast::ExprKind::Index { object, index } => self.lower_index(object, index),
            ast::ExprKind::ListLiteral(elements) => {
                let elems: Vec<HirExpr> = elements.iter().map(|e| self.lower_expr(e)).collect();
                HirExpr::ListLit { elements: elems }
            }
            ast::ExprKind::TupleLiteral(elements) => {
                let elems: Vec<HirExpr> = elements.iter().map(|e| self.lower_expr(e)).collect();
                HirExpr::TupleLit { elements: elems }
            }
            ast::ExprKind::DictLiteral(entries) => {
                let keys: Vec<HirExpr> = entries.iter().map(|e| self.lower_expr(&e.key)).collect();
                let values: Vec<HirExpr> =
                    entries.iter().map(|e| self.lower_expr(&e.value)).collect();
                HirExpr::DictLit { keys, values }
            }
            ast::ExprKind::VectorLiteral(elements) => {
                let elems: Vec<HirExpr> = elements.iter().map(|e| self.lower_expr(e)).collect();
                HirExpr::VectorLit { elements: elems }
            }
            ast::ExprKind::AnonFunction {
                is_async: _,
                params,
                return_type,
                body,
            } => self.lower_anon_function(params, return_type.as_ref(), body),
            ast::ExprKind::ArrowFunction { params, body } => {
                self.lower_arrow_function(params, body)
            }
            ast::ExprKind::Await(inner) => {
                // v1 (ADR 0003 §4): `await` is only valid at statement
                // positions (`let x = await e;`, `x = await e;`,
                // `return await e;`). The legal call sites use
                // `lower_expr_allow_await`; reaching this arm means the
                // await was nested inside some other expression.
                self.diagnostics.error(
                    expr.span,
                    "`await` only allowed at statement position in v1 (let/assign/return). Split the expression into a temporary.".to_string(),
                );
                let _ = self.lower_expr(inner);
                HirExpr::NoneLit
            }
            _ => HirExpr::NoneLit,
        }
    }

    /// Lower an AST expression that appears at a statement-level await
    /// position (the RHS of `let = await ...`, `... = await ...`, or
    /// `return await ...`). If the AST node is `Await(inner)`, this
    /// emits a legal `HirExpr::Await` with the proper inner result type.
    /// Otherwise falls back to plain `lower_expr`.
    fn lower_expr_allow_await(&mut self, expr: &ast::Expr) -> HirExpr {
        if let ast::ExprKind::Await(inner) = &expr.node {
            if !self.current_async {
                self.diagnostics.error(
                    expr.span,
                    "`await` is only allowed inside an async function body".to_string(),
                );
            }
            let task_expr = self.lower_expr(inner);
            let inner_ty = self.await_inner_ty(&task_expr);
            if inner_ty.is_pointer() {
                self.diagnostics.error(
                    expr.span,
                    "v1: only scalar (int/float/bool) values may be awaited; pointer types (string, list, object, etc.) cannot cross an `await` yet (ADR 0003)".to_string(),
                );
            }
            HirExpr::Await {
                task: Box::new(task_expr),
                ret_ty: inner_ty,
            }
        } else {
            self.lower_expr(expr)
        }
    }

    /// Compute the inner result type of an awaited expression. For a
    /// direct async function call (`f(args)`) this is the callee's
    /// declared return type. For anything else that yields a Task, we
    /// don't have static information and fall back to Int64.
    fn await_inner_ty(&self, task_expr: &HirExpr) -> TyKind {
        if let HirExpr::Call { func, .. } = task_expr {
            if let Some(sig) = self.functions.get(func) {
                if sig.is_async {
                    return sig.return_ty;
                }
            }
        }
        // Runtime-intrinsic task constructors (timer_sleep etc.) all
        // produce None-typed results in v1.
        if let HirExpr::RuntimeIntrinsic { func, .. } = task_expr {
            if func == "talqor_timer_new" {
                return TyKind::None;
            }
            if func == "talqor_io_read_line_async" {
                return TyKind::String;
            }
        }
        TyKind::Int64
    }

    fn lower_call(&mut self, callee: &ast::Expr, args: &[ast::Argument]) -> HirExpr {
        // Check for method call: obj.method(args)
        if let ast::ExprKind::MemberAccess { object, field } = &callee.node {
            return self.lower_method_call(object, &field.node, args);
        }

        if let ast::ExprKind::Ident(name) = &callee.node {
            let lowered_args: Vec<HirExpr> =
                args.iter().map(|a| self.lower_expr(&a.value)).collect();

            match name.as_str() {
                "print" => {
                    if lowered_args.len() == 1 {
                        let arg = lowered_args.into_iter().next().unwrap();
                        let arg_ty = arg.ty();
                        return HirExpr::PrintCall {
                            arg: Box::new(arg),
                            arg_ty,
                        };
                    } else {
                        // Multi-arg print becomes a statement-level Print
                        // But we're in expression context, so we return Void
                        // The caller (lower_stmt for Expr) will handle this
                        return HirExpr::Call {
                            func: "__print_multi".to_string(),
                            args: lowered_args,
                            ty: TyKind::Void,
                        };
                    }
                }
                "str" => {
                    let arg = lowered_args
                        .into_iter()
                        .next()
                        .unwrap_or(HirExpr::StringLit(String::new()));
                    let arg_ty = arg.ty();
                    if arg_ty == TyKind::Bool {
                        return HirExpr::StrFromBoolCall { arg: Box::new(arg) };
                    }
                    return HirExpr::StrCall {
                        arg: Box::new(arg),
                        arg_ty,
                    };
                }
                "len" => {
                    let arg = lowered_args.into_iter().next().unwrap_or(HirExpr::NoneLit);
                    let arg_ty = arg.ty();
                    return HirExpr::LenCall {
                        arg: Box::new(arg),
                        arg_ty,
                    };
                }
                "range" => {
                    let mut iter = lowered_args.into_iter();
                    let first = iter.next().unwrap_or(HirExpr::IntLit(0));
                    let second = iter.next();
                    let third = iter.next();
                    let (start, stop, step) = match (second, third) {
                        (None, None) => (HirExpr::IntLit(0), first, HirExpr::IntLit(1)),
                        (Some(s), None) => (first, s, HirExpr::IntLit(1)),
                        (Some(s), Some(st)) => (first, s, st),
                        (None, Some(st)) => (HirExpr::IntLit(0), first, st),
                    };
                    return HirExpr::RangeCall {
                        start: Box::new(start),
                        stop: Box::new(stop),
                        step: Box::new(step),
                    };
                }
                "type" => {
                    let arg = lowered_args.into_iter().next().unwrap_or(HirExpr::NoneLit);
                    let arg_ty = arg.ty();
                    return HirExpr::TypeOfCall {
                        arg: Box::new(arg),
                        arg_ty,
                    };
                }
                "int" => {
                    let arg = lowered_args.into_iter().next().unwrap_or(HirExpr::NoneLit);
                    let arg_ty = arg.ty();
                    return HirExpr::IntCastCall {
                        arg: Box::new(arg),
                        arg_ty,
                    };
                }
                "float" => {
                    let arg = lowered_args.into_iter().next().unwrap_or(HirExpr::NoneLit);
                    let arg_ty = arg.ty();
                    return HirExpr::FloatCastCall {
                        arg: Box::new(arg),
                        arg_ty,
                    };
                }
                "append" => {
                    let mut iter = lowered_args.into_iter();
                    let list = iter.next().unwrap_or(HirExpr::NoneLit);
                    let item = iter.next().unwrap_or(HirExpr::NoneLit);
                    let item_ty = item.ty();
                    return HirExpr::AppendCall {
                        list: Box::new(list),
                        item: Box::new(item),
                        item_ty,
                    };
                }
                "run_task" => {
                    // v1 blocking driver (ADR 0003 §8). When the argument
                    // is a direct call to a known async function, recover
                    // the inner return type from the callee's FuncSig so
                    // MIR can read back the right result slot. Otherwise
                    // fall back to Int64 and let codegen emit a warning-
                    // free default load.
                    if lowered_args.len() != 1 {
                        self.diagnostics.error(
                            callee.span,
                            "run_task(task) takes exactly one argument".to_string(),
                        );
                        return HirExpr::NoneLit;
                    }
                    let task = lowered_args.into_iter().next().unwrap();
                    let ret_ty = self.await_inner_ty(&task);
                    return HirExpr::RunTask {
                        task: Box::new(task),
                        ret_ty,
                    };
                }
                _ => {
                    // Stdlib intrinsic dispatch (math / string / io)
                    // Only fires if the name isn't a user-defined function.
                    if !self.functions.contains_key(name) {
                        if let Some(intr) = lower_stdlib_intrinsic(name, &lowered_args) {
                            return intr;
                        }
                    }
                }
            }

            // Check if it's a known function
            if let Some(sig) = self.functions.get(name).cloned() {
                // Extern "C" functions go through RuntimeCall so codegen
                // applies per-arg type coercion against the C signature.
                if self.extern_names.contains(name) {
                    let arg_types = sig.params.clone();
                    return HirExpr::RuntimeIntrinsic {
                        func: name.clone(),
                        args: lowered_args,
                        arg_types,
                        ret_ty: sig.return_ty,
                    };
                }
                // Calling an async function produces a Task (grammar §15).
                // The underlying body return type is preserved in FuncSig
                // and surfaced by await.
                let call_ty = if sig.is_async {
                    TyKind::Task
                } else {
                    sig.return_ty
                };
                return HirExpr::Call {
                    func: name.clone(),
                    args: lowered_args,
                    ty: call_ty,
                };
            }

            // Check if it's a closure variable
            if let Some(ty) = self.lookup_var(name) {
                if ty == TyKind::Closure {
                    let closure_var = HirExpr::Var {
                        name: name.clone(),
                        ty: TyKind::Closure,
                    };
                    return HirExpr::ClosureCall {
                        closure: Box::new(closure_var),
                        args: lowered_args,
                        ret_ty: TyKind::Int64, // unknown return type
                    };
                }
            }

            if name.starts_with("py_") && !cfg!(feature = "python") {
                self.diagnostics.error(
                    callee.span,
                    format!(
                        "unknown function '{}'; rebuild with --features python to enable the Python bridge",
                        name
                    ),
                );
                return HirExpr::NoneLit;
            }

            HirExpr::Call {
                func: name.clone(),
                args: lowered_args,
                ty: TyKind::Void,
            }
        } else {
            // Calling non-identifier (e.g. closure expression)
            let callee_expr = self.lower_expr(callee);
            let lowered_args: Vec<HirExpr> =
                args.iter().map(|a| self.lower_expr(&a.value)).collect();
            if callee_expr.ty() == TyKind::Closure {
                HirExpr::ClosureCall {
                    closure: Box::new(callee_expr),
                    args: lowered_args,
                    ret_ty: TyKind::Int64,
                }
            } else {
                HirExpr::NoneLit
            }
        }
    }

    fn lower_method_call(
        &mut self,
        object: &ast::Expr,
        method: &str,
        args: &[ast::Argument],
    ) -> HirExpr {
        let lowered_args: Vec<HirExpr> = args.iter().map(|a| self.lower_expr(&a.value)).collect();

        // Check for static method call: ClassName.method(args)
        if let ast::ExprKind::Ident(name) = &object.node {
            if let Some(info) = self.classes.get(name).cloned() {
                if info.static_methods.contains_key(method) {
                    let mangled = format!("{}_{}", name, method);
                    if let Some(sig) = self.functions.get(&mangled).cloned() {
                        return HirExpr::StaticCall {
                            method_name: mangled,
                            args: lowered_args,
                            ty: sig.return_ty,
                        };
                    }
                }
            }
        }

        let obj = self.lower_expr(object);

        // Try to find the class type of the object
        if let Some(class_name) = self.object_class_name(&obj) {
            // Check @private enforcement for methods
            if let Some(info) = self.classes.get(&class_name).cloned() {
                if info.private_methods.contains(&method.to_string()) {
                    let inside_class = self.current_class.as_ref() == Some(&class_name);
                    if !inside_class {
                        self.diagnostics.error(
                            crate::common::Span { start: 0, end: 0 },
                            &format!(
                                "cannot call private method '{}' of class '{}'",
                                method, class_name
                            ),
                        );
                    }
                }
            }
            let mangled = format!("{}_{}", class_name, method);
            if let Some(sig) = self.functions.get(&mangled).cloned() {
                return HirExpr::MethodCall {
                    object: Box::new(obj),
                    method_name: mangled,
                    args: lowered_args,
                    ty: sig.return_ty,
                };
            }
        }

        // Fallback: generic method call (will resolve at runtime)
        let mangled = format!("unknown_{}", method);
        HirExpr::MethodCall {
            object: Box::new(obj),
            method_name: mangled,
            args: lowered_args,
            ty: TyKind::Void,
        }
    }

    fn lower_member_access(&mut self, object: &ast::Expr, field: &str) -> HirExpr {
        // Check for ClassName.static_method
        if let ast::ExprKind::Ident(name) = &object.node {
            if let Some(info) = self.classes.get(name).cloned() {
                if info.static_methods.contains_key(field) {
                    let mangled = format!("{}_{}", name, field);
                    // Return a reference to the static method — it will be resolved when called
                    return HirExpr::Var {
                        name: mangled,
                        ty: TyKind::Closure, // treat as callable
                    };
                }
            }
        }

        let obj = self.lower_expr(object);
        if let Some((field_idx, field_ty)) = self.resolve_field(&obj, field) {
            HirExpr::FieldGet {
                object: Box::new(obj),
                field_idx,
                field_ty,
            }
        } else {
            // Unknown field — return none
            HirExpr::NoneLit
        }
    }

    fn lower_new(&mut self, type_ref: &ast::TypeRef, args: &[ast::Argument]) -> HirExpr {
        let name = type_ref
            .segments
            .first()
            .map(|s| s.node.as_str())
            .unwrap_or("");
        let lowered_args: Vec<HirExpr> = args.iter().map(|a| self.lower_expr(&a.value)).collect();

        if let Some(info) = self.classes.get(name).cloned() {
            HirExpr::NewObject {
                class_name: name.to_string(),
                class_id: info.class_id,
                is_structure: info.is_structure,
                num_fields: info.fields.len(),
                args: lowered_args,
                has_init: info.has_init,
            }
        } else {
            HirExpr::NoneLit
        }
    }

    fn lower_struct_literal(
        &mut self,
        type_name: &[ast::Spanned<String>],
        fields: &[ast::StructLiteralField],
    ) -> HirExpr {
        let name = type_name.first().map(|s| s.node.as_str()).unwrap_or("");

        if let Some(info) = self.classes.get(name).cloned() {
            // Build args in field order
            let mut args = vec![HirExpr::NoneLit; info.fields.len()];
            for sf in fields {
                if let Some((_, _, idx)) = info.fields.iter().find(|(n, _, _)| n == &sf.name.node) {
                    args[*idx] = self.lower_expr(&sf.value);
                }
            }
            HirExpr::NewObject {
                class_name: name.to_string(),
                class_id: info.class_id,
                is_structure: info.is_structure,
                num_fields: info.fields.len(),
                args,
                has_init: false, // struct literal doesn't call _init
            }
        } else {
            HirExpr::NoneLit
        }
    }

    fn lower_index(&mut self, object: &ast::Expr, index: &ast::IndexKind) -> HirExpr {
        let obj = self.lower_expr(object);
        let obj_ty = obj.ty();

        match index {
            ast::IndexKind::Single(idx_expr) => {
                let idx = self.lower_expr(idx_expr);
                HirExpr::IndexGet {
                    object: Box::new(obj),
                    index: Box::new(idx),
                    obj_ty,
                }
            }
            ast::IndexKind::Slice {
                start,
                end,
                step: _,
            } => {
                let s = start
                    .as_ref()
                    .map(|e| self.lower_expr(e))
                    .unwrap_or(HirExpr::IntLit(0));
                let e = end
                    .as_ref()
                    .map(|e| self.lower_expr(e))
                    .unwrap_or(HirExpr::IntLit(i64::MAX));
                HirExpr::SliceGet {
                    object: Box::new(obj),
                    start: Box::new(s),
                    end: Box::new(e),
                    obj_ty,
                }
            }
        }
    }

    // -- Closure lowering --

    fn lower_anon_function(
        &mut self,
        params: &[ast::Param],
        return_type: Option<&ast::TypeRef>,
        body: &ast::Block,
    ) -> HirExpr {
        let closure_name = format!("__closure_{}", self.closure_counter);
        self.closure_counter += 1;

        // Determine captures: scan body for free variables
        let param_names: Vec<String> = params.iter().map(|p| p.name.node.clone()).collect();
        let free_vars = self.find_free_vars_block(body, &param_names);

        let mut captures = Vec::new();
        for name in &free_vars {
            if let Some(ty) = self.lookup_var(name) {
                captures.push((name.clone(), ty));
            }
        }

        // Lower params
        let mut hir_params = Vec::new();
        // First param is __env (closure environment pointer)
        hir_params.push(HirParam {
            name: "__env".to_string(),
            ty: TyKind::Int64,
        });
        for p in params {
            let ty = self.resolve_type(&p.type_ann);
            hir_params.push(HirParam {
                name: p.name.node.clone(),
                ty,
            });
        }

        let return_ty = return_type
            .map(|t| self.resolve_type(t))
            .unwrap_or(TyKind::Void);

        // Lower body with captures active
        self.push_scope();
        for p in params {
            let ty = self.resolve_type(&p.type_ann);
            self.define_var(&p.name.node, ty);
        }
        let old_captures = self.current_captures.take();
        self.current_captures = Some(captures.clone());
        let hir_body = self.lower_block(body);
        self.current_captures = old_captures;
        self.pop_scope();

        // Register the closure function
        let sig_params: Vec<TyKind> = hir_params.iter().map(|p| p.ty).collect();
        self.functions.insert(
            closure_name.clone(),
            FuncSig {
                params: sig_params,
                return_ty,
                is_async: false,
            },
        );

        // Create the HirFunction and add to module
        let func = HirFunction {
            name: closure_name.clone(),
            params: hir_params,
            return_ty,
            body: hir_body,
            is_closure_body: true,
            captures: captures.clone(),
            is_async: false,
        };
        // We'll store it in the module's functions list via the calling context
        // For now, just produce the ClosureCreate expression
        // The function itself needs to be added — we do this by storing it temporarily
        PENDING_CLOSURES.with(|pc| pc.borrow_mut().push(func));

        HirExpr::ClosureCreate {
            func_name: closure_name,
            captures,
        }
    }

    fn lower_arrow_function(&mut self, params: &[ast::ArrowParam], body: &ast::Expr) -> HirExpr {
        let closure_name = format!("__closure_{}", self.closure_counter);
        self.closure_counter += 1;

        let param_names: Vec<String> = params.iter().map(|p| p.name.node.clone()).collect();
        let free_vars = self.find_free_vars_expr(body, &param_names);

        let mut captures = Vec::new();
        for name in &free_vars {
            if let Some(ty) = self.lookup_var(name) {
                captures.push((name.clone(), ty));
            }
        }

        let mut hir_params = Vec::new();
        hir_params.push(HirParam {
            name: "__env".to_string(),
            ty: TyKind::Int64,
        });
        for p in params {
            let ty = p
                .type_ann
                .as_ref()
                .map(|t| self.resolve_type(t))
                .unwrap_or(TyKind::Int64);
            hir_params.push(HirParam {
                name: p.name.node.clone(),
                ty,
            });
        }

        // Lower body expression
        self.push_scope();
        for p in params {
            let ty = p
                .type_ann
                .as_ref()
                .map(|t| self.resolve_type(t))
                .unwrap_or(TyKind::Int64);
            self.define_var(&p.name.node, ty);
        }
        let old_captures = self.current_captures.take();
        self.current_captures = Some(captures.clone());
        let body_expr = self.lower_expr(body);
        self.current_captures = old_captures;
        self.pop_scope();

        let return_ty = body_expr.ty();
        let hir_body = vec![HirStmt::Return(Some(body_expr))];

        let sig_params: Vec<TyKind> = hir_params.iter().map(|p| p.ty).collect();
        self.functions.insert(
            closure_name.clone(),
            FuncSig {
                params: sig_params,
                return_ty,
                is_async: false,
            },
        );

        let func = HirFunction {
            name: closure_name.clone(),
            params: hir_params,
            return_ty,
            body: hir_body,
            is_closure_body: true,
            is_async: false,
            captures: captures.clone(),
        };
        PENDING_CLOSURES.with(|pc| pc.borrow_mut().push(func));

        HirExpr::ClosureCreate {
            func_name: closure_name,
            captures,
        }
    }

    // -- Free variable detection for closures --

    fn find_free_vars_block(&self, block: &ast::Block, local_names: &[String]) -> Vec<String> {
        let mut free = Vec::new();
        let mut locals: Vec<String> = local_names.to_vec();
        for stmt in &block.stmts {
            self.find_free_vars_stmt(stmt, &locals, &mut free);
            // Track new locals from var declarations
            if let ast::Stmt::VarDecl(v) = stmt {
                locals.push(v.name.node.clone());
            }
        }
        free
    }

    fn find_free_vars_stmt(&self, stmt: &ast::Stmt, locals: &[String], free: &mut Vec<String>) {
        match stmt {
            ast::Stmt::VarDecl(v) => {
                if let Some(ref init) = v.init {
                    self.find_free_vars_in_expr(init, locals, free);
                }
            }
            ast::Stmt::Assign(a) => {
                self.find_free_vars_in_expr(&a.target, locals, free);
                self.find_free_vars_in_expr(&a.value, locals, free);
            }
            ast::Stmt::Expr(e) => {
                self.find_free_vars_in_expr(&e.expr, locals, free);
            }
            ast::Stmt::If(i) => {
                self.find_free_vars_in_expr(&i.condition, locals, free);
                self.find_free_vars_block_inner(&i.body, locals, free);
                for elif in &i.elif_clauses {
                    self.find_free_vars_in_expr(&elif.condition, locals, free);
                    self.find_free_vars_block_inner(&elif.body, locals, free);
                }
                if let Some(ref eb) = i.else_body {
                    self.find_free_vars_block_inner(eb, locals, free);
                }
            }
            ast::Stmt::While(w) => {
                self.find_free_vars_in_expr(&w.condition, locals, free);
                self.find_free_vars_block_inner(&w.body, locals, free);
            }
            ast::Stmt::Return(r) => {
                if let Some(ref val) = r.value {
                    self.find_free_vars_in_expr(val, locals, free);
                }
            }
            ast::Stmt::Block(b) => {
                self.find_free_vars_block_inner(b, locals, free);
            }
            _ => {}
        }
    }

    fn find_free_vars_block_inner(
        &self,
        block: &ast::Block,
        locals: &[String],
        free: &mut Vec<String>,
    ) {
        let mut inner_locals: Vec<String> = locals.to_vec();
        for stmt in &block.stmts {
            self.find_free_vars_stmt(stmt, &inner_locals, free);
            if let ast::Stmt::VarDecl(v) = stmt {
                inner_locals.push(v.name.node.clone());
            }
        }
    }

    fn find_free_vars_in_expr(&self, expr: &ast::Expr, locals: &[String], free: &mut Vec<String>) {
        match &expr.node {
            ast::ExprKind::Ident(name) => {
                if !locals.contains(name)
                    && !self.functions.contains_key(name)
                    && !free.contains(name)
                    && !is_builtin(name)
                {
                    free.push(name.clone());
                }
            }
            ast::ExprKind::BinaryOp { left, right, .. } => {
                self.find_free_vars_in_expr(left, locals, free);
                self.find_free_vars_in_expr(right, locals, free);
            }
            ast::ExprKind::UnaryOp { operand, .. } => {
                self.find_free_vars_in_expr(operand, locals, free);
            }
            ast::ExprKind::Call { callee, args } => {
                self.find_free_vars_in_expr(callee, locals, free);
                for a in args {
                    self.find_free_vars_in_expr(&a.value, locals, free);
                }
            }
            ast::ExprKind::Grouped(inner) => {
                self.find_free_vars_in_expr(inner, locals, free);
            }
            ast::ExprKind::MemberAccess { object, .. } => {
                self.find_free_vars_in_expr(object, locals, free);
            }
            _ => {}
        }
    }

    fn find_free_vars_expr(&self, expr: &ast::Expr, local_names: &[String]) -> Vec<String> {
        let mut free = Vec::new();
        self.find_free_vars_in_expr(expr, local_names, &mut free);
        free
    }

    // -- Field resolution helpers --

    fn track_var_class(&self, var_name: &str, func_name: &str) {
        for class_name in self.classes.keys() {
            if func_name.starts_with(&format!("{}_", class_name)) {
                VAR_CLASS_MAP.with(|m| {
                    m.borrow_mut()
                        .insert(var_name.to_string(), class_name.clone());
                });
                break;
            }
        }
    }

    fn resolve_field(&mut self, obj_expr: &HirExpr, field: &str) -> Option<(usize, TyKind)> {
        if let Some(class_name) = self.object_class_name(obj_expr) {
            if let Some(info) = self.classes.get(&class_name) {
                for (name, ty, idx) in &info.fields {
                    if name == field {
                        // Check @private enforcement
                        if info.private_fields.contains(&name.clone()) {
                            let inside_class = self.current_class.as_ref() == Some(&class_name);
                            if !inside_class {
                                self.diagnostics.error(
                                    crate::common::Span { start: 0, end: 0 },
                                    &format!(
                                        "cannot access private field '{}' of class '{}'",
                                        field, class_name
                                    ),
                                );
                                return None;
                            }
                        }
                        return Some((*idx, *ty));
                    }
                }
            }
        }
        None
    }

    fn object_class_name(&self, expr: &HirExpr) -> Option<String> {
        match expr {
            HirExpr::Var { name, .. } => {
                // Look up variable's declared type to find class name
                self.var_class_name(name)
            }
            HirExpr::NewObject { class_name, .. } => Some(class_name.clone()),
            HirExpr::SelfExpr => self.current_class.clone(),
            _ => None,
        }
    }

    fn var_class_name(&self, var_name: &str) -> Option<String> {
        for scope in self.scopes.iter().rev() {
            if let Some(ty) = scope.get(var_name) {
                if *ty == TyKind::Object {
                    return VAR_CLASS_MAP.with(|m| m.borrow().get(var_name).cloned());
                }
            }
        }
        None
    }

    // -- Type inference helpers --

    fn binary_result_type(&self, op: ast::BinaryOp, left: TyKind, right: TyKind) -> TyKind {
        use ast::BinaryOp::*;
        match op {
            Add if left == TyKind::String || right == TyKind::String => TyKind::String,
            Add | Sub | Mul | Div | Mod | Pow | BitAnd | BitOr | BitXor | Shl | Shr => {
                if left == TyKind::Float64 || right == TyKind::Float64 {
                    TyKind::Float64
                } else {
                    TyKind::Int64
                }
            }
            Eq | Ne | StrictEq | Lt | Gt | Le | Ge | And | Or => TyKind::Bool,
        }
    }

    // -- Literal parsing --

    fn parse_int(&self, s: &str) -> i64 {
        let clean: String = s.chars().filter(|c| *c != '_').collect();
        if clean.starts_with("0b") || clean.starts_with("0B") {
            let digits: String = clean[2..]
                .chars()
                .take_while(|c| *c == '0' || *c == '1')
                .collect();
            i64::from_str_radix(&digits, 2).unwrap_or(0)
        } else if clean.starts_with("0x") || clean.starts_with("0X") {
            let digits: String = clean[2..]
                .chars()
                .take_while(|c| c.is_ascii_hexdigit())
                .collect();
            i64::from_str_radix(&digits, 16).unwrap_or(0)
        } else {
            let digits: String = clean.chars().take_while(|c| c.is_ascii_digit()).collect();
            digits.parse().unwrap_or(0)
        }
    }

    fn parse_float(&self, s: &str) -> f64 {
        let clean: String = s.chars().filter(|c| *c != '_').collect();
        let num_part: String = clean
            .chars()
            .take_while(|c| {
                c.is_ascii_digit() || *c == '.' || *c == 'e' || *c == 'E' || *c == '+' || *c == '-'
            })
            .collect();
        num_part.parse().unwrap_or(0.0)
    }

    fn unescape_string(&self, s: &str) -> String {
        let inner = match s.strip_prefix('"') {
            Some(after_open) => after_open.strip_suffix('"').unwrap_or(after_open),
            None => s.strip_suffix('"').unwrap_or(s),
        };
        let mut result = String::new();
        let mut chars = inner.chars();
        while let Some(c) = chars.next() {
            if c == '\\' {
                match chars.next() {
                    Some('n') => result.push('\n'),
                    Some('t') => result.push('\t'),
                    Some('r') => result.push('\r'),
                    Some('\\') => result.push('\\'),
                    Some('"') => result.push('"'),
                    Some('\'') => result.push('\''),
                    Some('0') => result.push('\0'),
                    Some(other) => {
                        result.push('\\');
                        result.push(other);
                    }
                    None => result.push('\\'),
                }
            } else {
                result.push(c);
            }
        }
        result
    }

    fn unescape_char(&self, s: &str) -> char {
        let inner = match s.strip_prefix('\'') {
            Some(after_open) => after_open.strip_suffix('\'').unwrap_or(after_open),
            None => s.strip_suffix('\'').unwrap_or(s),
        };
        let mut chars = inner.chars();
        match chars.next() {
            Some('\\') => match chars.next() {
                Some('n') => '\n',
                Some('t') => '\t',
                Some('r') => '\r',
                Some('\\') => '\\',
                Some('\'') => '\'',
                Some('0') => '\0',
                Some(c) => c,
                None => '\\',
            },
            Some(c) => c,
            None => '\0',
        }
    }

    // -- Scope management --

    fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
    }
    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn define_var(&mut self, name: &str, ty: TyKind) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name.to_string(), ty);
        }
    }

    fn lookup_var(&self, name: &str) -> Option<TyKind> {
        for scope in self.scopes.iter().rev() {
            if let Some(ty) = scope.get(name) {
                return Some(*ty);
            }
        }
        None
    }
}

// ---------------------------------------------------------------------------
// Embedded stdlib source
// ---------------------------------------------------------------------------

/// How an imported module was located — either a real file on disk, a package
/// environment module, or an embedded stdlib source string baked into the
/// compiler binary.
#[derive(Debug)]
enum ModuleSource {
    File(PathBuf),
    Embedded {
        virtual_name: String,
        source: &'static str,
    },
    Package {
        source: String,
        display_path: String,
        canonical_id: String,
        base_dir: Option<PathBuf>,
    },
}

const EMBEDDED_MATH: &str = include_str!("../../../../stdlib/math.tq");
const EMBEDDED_STRING: &str = include_str!("../../../../stdlib/string.tq");
const EMBEDDED_IO: &str = include_str!("../../../../stdlib/io.tq");
const EMBEDDED_JSON: &str = include_str!("../../../../stdlib/json.tq");
const EMBEDDED_SYS: &str = include_str!("../../../../stdlib/sys.tq");
const EMBEDDED_PATH: &str = include_str!("../../../../stdlib/path.tq");
const EMBEDDED_FS: &str = include_str!("../../../../stdlib/fs.tq");
const EMBEDDED_TIME: &str = include_str!("../../../../stdlib/time.tq");
const EMBEDDED_HASHLIB: &str = include_str!("../../../../stdlib/hashlib.tq");
const EMBEDDED_ARGPARSE: &str = include_str!("../../../../stdlib/argparse.tq");
const EMBEDDED_BROOK: &str = include_str!("../../../../stdlib/brook.tq");

fn module_path_key(module_path: &[ast::Spanned<String>]) -> String {
    module_path
        .iter()
        .map(|segment| segment.node.as_str())
        .collect::<Vec<_>>()
        .join(".")
}

fn resolve_module_file(base: &Path, module_path: &[ast::Spanned<String>]) -> Option<PathBuf> {
    let mut path = base.to_path_buf();
    for segment in module_path {
        path.push(&segment.node);
    }
    path.set_extension("tq");
    if path.exists() {
        Some(path)
    } else {
        None
    }
}

fn lookup_embedded_stdlib(name: &str) -> Option<&'static str> {
    match name {
        "math" => Some(EMBEDDED_MATH),
        "string" => Some(EMBEDDED_STRING),
        "io" => Some(EMBEDDED_IO),
        "json" => Some(EMBEDDED_JSON),
        "sys" => Some(EMBEDDED_SYS),
        "path" => Some(EMBEDDED_PATH),
        "fs" => Some(EMBEDDED_FS),
        "time" => Some(EMBEDDED_TIME),
        "hashlib" => Some(EMBEDDED_HASHLIB),
        "argparse" => Some(EMBEDDED_ARGPARSE),
        "brook" => Some(EMBEDDED_BROOK),
        _ => None,
    }
}

fn is_builtin(name: &str) -> bool {
    matches!(
        name,
        "print"
            | "str"
            | "len"
            | "range"
            | "type"
            | "int"
            | "float"
            | "append"
            | "true"
            | "false"
            | "none"
    ) || is_stdlib_intrinsic(name)
}

/// Stdlib names that lower to direct runtime calls.
fn is_stdlib_intrinsic(name: &str) -> bool {
    matches!(
        name,
        // math
        "sqrt" | "sin" | "cos" | "tan" | "asin" | "acos" | "atan" | "atan2"
        | "log" | "log10" | "log2" | "exp"
        | "floor" | "ceil" | "round" | "abs" | "min" | "max"
        // string
        | "upper" | "lower" | "trim" | "contains" | "starts_with" | "ends_with"
        | "replace" | "split"
        // io
        | "read_line" | "read_file" | "write_file" | "file_exists"
        // json
        | "loads_object" | "loads_array"
        | "dumps_dict" | "dumps_list" | "pretty_dict" | "pretty_list"
        // sys
        | "arg_count" | "arg_at" | "cwd" | "env"
        // path
        | "join" | "basename" | "dirname" | "stem" | "extension" | "normalize"
        // time
        | "now_ms" | "now_unix" | "sleep_ms"
        // hashlib
        | "sha1" | "sha256"
        // scientific vector kernels
        | "vector_from_list" | "vector_sum" | "vector_mean" | "vector_dot"
        | "vector_add" | "vector_sub" | "vector_scale" | "vector_std"
        // tensor runtime / autograd / backend
        | "tensor_from_list" | "tensor_from_list_grad" | "tensor_zeros" | "tensor_ones" | "tensor_randn"
        | "tensor_data" | "tensor_shape" | "tensor_rank" | "tensor_numel" | "tensor_item"
        | "tensor_reshape" | "tensor_view" | "tensor_transpose" | "tensor_slice" | "tensor_broadcast_to" | "tensor_contiguous"
        | "tensor_add" | "tensor_sub" | "tensor_mul" | "tensor_div" | "tensor_scale" | "tensor_matmul" | "tensor_mean"
        | "tensor_relu" | "tensor_sigmoid" | "tensor_softmax" | "tensor_gelu" | "tensor_conv2d_valid"
        | "tensor_embedding" | "tensor_layernorm" | "tensor_rmsnorm" | "tensor_dropout"
        | "tensor_requires_grad" | "tensor_set_requires_grad" | "tensor_backward" | "tensor_zero_grad" | "tensor_grad"
        | "tensor_parameter" | "tensor_module_new" | "tensor_module_add_parameter" | "tensor_module_parameters"
        | "tensor_sgd_step" | "tensor_momentum_step" | "tensor_adam_step" | "tensor_adamw_step"
        | "tensor_mse" | "tensor_bce" | "tensor_cross_entropy"
        | "tensor_set_backend" | "tensor_get_backend" | "tensor_backend_of"
        | "tensor_to_device" | "tensor_device_of"
        // brook
        | "brook_new" | "brook_text" | "brook_json_object" | "brook_json_array" | "brook_run"
        | "brook_text_method" | "brook_html_method" | "brook_json_object_method" | "brook_json_array_method"
    ) || (cfg!(feature = "python")
        && matches!(
            name,
            "py_import"
                | "py_call"
                | "py_call_func"
                | "py_getattr"
                | "py_setattr"
                | "py_to_int"
                | "py_to_float"
                | "py_to_str"
                | "py_to_bool"
                | "py_to_list"
                | "py_to_dict"
                | "py_from_int"
                | "py_from_float"
                | "py_from_str"
                | "py_from_bool"
                | "py_from_list"
                | "py_from_dict"
        ))
}

/// Lower a stdlib intrinsic call to `HirExpr::RuntimeIntrinsic`.
/// Returns `None` if `name` is not a stdlib intrinsic.
fn lower_stdlib_intrinsic(name: &str, args: &[HirExpr]) -> Option<HirExpr> {
    if name.starts_with("py_") && !cfg!(feature = "python") {
        return Option::None;
    }

    // Helper to build an intrinsic expression with explicit arg types.
    fn make(func: &str, args: Vec<HirExpr>, arg_types: Vec<TyKind>, ret_ty: TyKind) -> HirExpr {
        HirExpr::RuntimeIntrinsic {
            func: func.to_string(),
            args,
            arg_types,
            ret_ty,
        }
    }

    // Coerce an int argument to float64 via FloatCastCall, so math functions
    // can be called on both int and float inputs.
    fn as_f64(e: HirExpr) -> HirExpr {
        match e.ty() {
            TyKind::Float64 => e,
            other => HirExpr::FloatCastCall {
                arg: Box::new(e),
                arg_ty: other,
            },
        }
    }

    match name {
        // --- unary float -> float ---
        "sqrt" | "sin" | "cos" | "tan" | "asin" | "acos" | "atan" | "log" | "log10" | "log2"
        | "exp" | "floor" | "ceil" | "round" => {
            if args.len() != 1 {
                return Option::None;
            }
            let a = as_f64(args[0].clone());
            let rt = format!("talqor_math_{}", name);
            Some(make(&rt, vec![a], vec![TyKind::Float64], TyKind::Float64))
        }
        // --- binary float -> float ---
        "atan2" => {
            if args.len() != 2 {
                return Option::None;
            }
            let y = as_f64(args[0].clone());
            let x = as_f64(args[1].clone());
            Some(make(
                "talqor_math_atan2",
                vec![y, x],
                vec![TyKind::Float64, TyKind::Float64],
                TyKind::Float64,
            ))
        }
        // --- abs: polymorphic on int vs float ---
        "abs" => {
            if args.len() != 1 {
                return Option::None;
            }
            let a = args[0].clone();
            match a.ty() {
                TyKind::Float64 => Some(make(
                    "talqor_math_abs_f64",
                    vec![a],
                    vec![TyKind::Float64],
                    TyKind::Float64,
                )),
                _ => Some(make(
                    "talqor_math_abs_i64",
                    vec![a],
                    vec![TyKind::Int64],
                    TyKind::Int64,
                )),
            }
        }
        // --- min / max: polymorphic on int vs float ---
        "min" | "max" => {
            if args.len() != 2 {
                return Option::None;
            }
            let lhs = args[0].clone();
            let rhs = args[1].clone();
            let both_float = lhs.ty() == TyKind::Float64 || rhs.ty() == TyKind::Float64;
            if both_float {
                let a = as_f64(lhs);
                let b = as_f64(rhs);
                let rt = format!("talqor_math_{}_f64", name);
                Some(make(
                    &rt,
                    vec![a, b],
                    vec![TyKind::Float64, TyKind::Float64],
                    TyKind::Float64,
                ))
            } else {
                let rt = format!("talqor_math_{}_i64", name);
                Some(make(
                    &rt,
                    vec![lhs, rhs],
                    vec![TyKind::Int64, TyKind::Int64],
                    TyKind::Int64,
                ))
            }
        }
        // --- string: unary string -> string ---
        "upper" | "lower" | "trim" => {
            if args.len() != 1 {
                return Option::None;
            }
            let s = args[0].clone();
            let rt = format!("talqor_str_{}", name);
            Some(make(&rt, vec![s], vec![TyKind::String], TyKind::String))
        }
        // --- string: (s, needle) -> bool ---
        "contains" | "starts_with" | "ends_with" => {
            if args.len() != 2 {
                return Option::None;
            }
            let s = args[0].clone();
            let n = args[1].clone();
            let rt = format!("talqor_str_{}", name);
            Some(make(
                &rt,
                vec![s, n],
                vec![TyKind::String, TyKind::String],
                TyKind::Bool,
            ))
        }
        // --- string: (s, from, to) -> string ---
        "replace" => {
            if args.len() != 3 {
                return Option::None;
            }
            let s = args[0].clone();
            let from = args[1].clone();
            let to = args[2].clone();
            Some(make(
                "talqor_str_replace",
                vec![s, from, to],
                vec![TyKind::String, TyKind::String, TyKind::String],
                TyKind::String,
            ))
        }
        // --- string: (s, sep) -> list ---
        "split" => {
            if args.len() != 2 {
                return Option::None;
            }
            let s = args[0].clone();
            let sep = args[1].clone();
            Some(make(
                "talqor_str_split",
                vec![s, sep],
                vec![TyKind::String, TyKind::String],
                TyKind::List,
            ))
        }
        // --- io: () -> string ---
        "read_line" => {
            if !args.is_empty() {
                return Option::None;
            }
            Some(make("talqor_io_read_line", vec![], vec![], TyKind::String))
        }
        // --- io: (path) -> string ---
        "read_file" => {
            if args.len() != 1 {
                return Option::None;
            }
            let p = args[0].clone();
            Some(make(
                "talqor_io_read_file",
                vec![p],
                vec![TyKind::String],
                TyKind::String,
            ))
        }
        // --- io: (path, content) -> bool ---
        "write_file" => {
            if args.len() != 2 {
                return Option::None;
            }
            let p = args[0].clone();
            let c = args[1].clone();
            Some(make(
                "talqor_io_write_file",
                vec![p, c],
                vec![TyKind::String, TyKind::String],
                TyKind::Bool,
            ))
        }
        // --- io: (path) -> bool ---
        "file_exists" => {
            if args.len() != 1 {
                return Option::None;
            }
            let p = args[0].clone();
            Some(make(
                "talqor_io_file_exists",
                vec![p],
                vec![TyKind::String],
                TyKind::Bool,
            ))
        }
        // --- json ---
        "loads_object" => {
            if args.len() != 1 {
                return Option::None;
            }
            let src = args[0].clone();
            Some(make(
                "talqor_json_loads_object",
                vec![src],
                vec![TyKind::String],
                TyKind::Dict,
            ))
        }
        "loads_array" => {
            if args.len() != 1 {
                return Option::None;
            }
            let src = args[0].clone();
            Some(make(
                "talqor_json_loads_array",
                vec![src],
                vec![TyKind::String],
                TyKind::List,
            ))
        }
        "dumps_dict" | "pretty_dict" => {
            if args.len() != 1 {
                return Option::None;
            }
            let value = args[0].clone();
            let func = if name == "dumps_dict" {
                "talqor_json_dumps_dict"
            } else {
                "talqor_json_pretty_dict"
            };
            Some(make(func, vec![value], vec![TyKind::Dict], TyKind::String))
        }
        "dumps_list" | "pretty_list" => {
            if args.len() != 1 {
                return Option::None;
            }
            let value = args[0].clone();
            let func = if name == "dumps_list" {
                "talqor_json_dumps_list"
            } else {
                "talqor_json_pretty_list"
            };
            Some(make(func, vec![value], vec![TyKind::List], TyKind::String))
        }
        // --- sys ---
        "arg_count" => {
            if !args.is_empty() {
                return Option::None;
            }
            Some(make("talqor_sys_arg_count", vec![], vec![], TyKind::Int64))
        }
        "arg_at" => {
            if args.len() != 1 {
                return Option::None;
            }
            let idx = args[0].clone();
            Some(make(
                "talqor_sys_arg_at",
                vec![idx],
                vec![TyKind::Int64],
                TyKind::String,
            ))
        }
        "cwd" => {
            if !args.is_empty() {
                return Option::None;
            }
            Some(make("talqor_sys_cwd", vec![], vec![], TyKind::String))
        }
        "env" => {
            if args.len() != 1 {
                return Option::None;
            }
            let name = args[0].clone();
            Some(make(
                "talqor_sys_env",
                vec![name],
                vec![TyKind::String],
                TyKind::String,
            ))
        }
        // --- path ---
        "join" => {
            if args.len() != 2 {
                return Option::None;
            }
            let lhs = args[0].clone();
            let rhs = args[1].clone();
            Some(make(
                "talqor_path_join",
                vec![lhs, rhs],
                vec![TyKind::String, TyKind::String],
                TyKind::String,
            ))
        }
        "basename" | "dirname" | "stem" | "extension" | "normalize" => {
            if args.len() != 1 {
                return Option::None;
            }
            let path = args[0].clone();
            let func = match name {
                "basename" => "talqor_path_basename",
                "dirname" => "talqor_path_dirname",
                "stem" => "talqor_path_stem",
                "extension" => "talqor_path_extension",
                "normalize" => "talqor_path_normalize",
                _ => unreachable!(),
            };
            Some(make(func, vec![path], vec![TyKind::String], TyKind::String))
        }
        // --- time ---
        "now_ms" => {
            if !args.is_empty() {
                return Option::None;
            }
            Some(make("talqor_time_now_ms", vec![], vec![], TyKind::Int64))
        }
        "now_unix" => {
            if !args.is_empty() {
                return Option::None;
            }
            Some(make(
                "talqor_time_now_unix",
                vec![],
                vec![],
                TyKind::Float64,
            ))
        }
        "sleep_ms" => {
            if args.len() != 1 {
                return Option::None;
            }
            let value = args[0].clone();
            Some(make(
                "talqor_time_sleep_ms",
                vec![value],
                vec![TyKind::Int64],
                TyKind::Void,
            ))
        }
        // --- hashlib ---
        "sha1" | "sha256" => {
            if args.len() != 1 {
                return Option::None;
            }
            let value = args[0].clone();
            let func = if name == "sha1" {
                "talqor_hash_sha1"
            } else {
                "talqor_hash_sha256"
            };
            Some(make(
                func,
                vec![value],
                vec![TyKind::String],
                TyKind::String,
            ))
        }
        // --- scientific vector kernels ---
        "vector_from_list" => {
            if args.len() != 1 {
                return Option::None;
            }
            let value = args[0].clone();
            Some(make(
                "talqor_vec_from_list",
                vec![value],
                vec![TyKind::List],
                TyKind::Vector,
            ))
        }
        "vector_sum" | "vector_mean" | "vector_std" => {
            if args.len() != 1 {
                return Option::None;
            }
            let value = args[0].clone();
            let func = match name {
                "vector_sum" => "talqor_vec_sum",
                "vector_mean" => "talqor_vec_mean",
                "vector_std" => "talqor_vec_std",
                _ => unreachable!(),
            };
            Some(make(
                func,
                vec![value],
                vec![TyKind::Vector],
                TyKind::Float64,
            ))
        }
        "vector_dot" => {
            if args.len() != 2 {
                return Option::None;
            }
            let lhs = args[0].clone();
            let rhs = args[1].clone();
            Some(make(
                "talqor_vec_dot",
                vec![lhs, rhs],
                vec![TyKind::Vector, TyKind::Vector],
                TyKind::Float64,
            ))
        }
        "vector_add" | "vector_sub" => {
            if args.len() != 2 {
                return Option::None;
            }
            let lhs = args[0].clone();
            let rhs = args[1].clone();
            let func = if name == "vector_add" {
                "talqor_vec_add"
            } else {
                "talqor_vec_sub"
            };
            Some(make(
                func,
                vec![lhs, rhs],
                vec![TyKind::Vector, TyKind::Vector],
                TyKind::Vector,
            ))
        }
        "vector_scale" => {
            if args.len() != 2 {
                return Option::None;
            }
            let value = args[0].clone();
            let factor = as_f64(args[1].clone());
            Some(make(
                "talqor_vec_scale",
                vec![value, factor],
                vec![TyKind::Vector, TyKind::Float64],
                TyKind::Vector,
            ))
        }
        // --- tensor runtime / autograd / backend ---
        "tensor_from_list" => {
            if args.len() != 2 {
                return Option::None;
            }
            let data = args[0].clone();
            let shape = args[1].clone();
            Some(make(
                "talqor_tensor_from_list",
                vec![data, shape],
                vec![TyKind::List, TyKind::List],
                TyKind::Tensor,
            ))
        }
        "tensor_from_list_grad" => {
            if args.len() != 3 {
                return Option::None;
            }
            let data = args[0].clone();
            let shape = args[1].clone();
            let req_grad = args[2].clone();
            Some(make(
                "talqor_tensor_from_list_grad",
                vec![data, shape, req_grad],
                vec![TyKind::List, TyKind::List, TyKind::Bool],
                TyKind::Tensor,
            ))
        }
        "tensor_zeros" | "tensor_ones" => {
            if args.len() != 1 {
                return Option::None;
            }
            let shape = args[0].clone();
            let func = if name == "tensor_zeros" {
                "talqor_tensor_zeros"
            } else {
                "talqor_tensor_ones"
            };
            Some(make(func, vec![shape], vec![TyKind::List], TyKind::Tensor))
        }
        "tensor_randn" => {
            if args.len() != 3 {
                return Option::None;
            }
            let shape = args[0].clone();
            let seed = args[1].clone();
            let scale = as_f64(args[2].clone());
            Some(make(
                "talqor_tensor_randn",
                vec![shape, seed, scale],
                vec![TyKind::List, TyKind::Int64, TyKind::Float64],
                TyKind::Tensor,
            ))
        }
        "tensor_data" => {
            if args.len() != 1 {
                return Option::None;
            }
            let t = args[0].clone();
            Some(make(
                "talqor_tensor_data",
                vec![t],
                vec![TyKind::Tensor],
                TyKind::List,
            ))
        }
        "tensor_shape" => {
            if args.len() != 1 {
                return Option::None;
            }
            let t = args[0].clone();
            Some(make(
                "talqor_tensor_shape",
                vec![t],
                vec![TyKind::Tensor],
                TyKind::List,
            ))
        }
        "tensor_rank" => {
            if args.len() != 1 {
                return Option::None;
            }
            let t = args[0].clone();
            Some(make(
                "talqor_tensor_rank",
                vec![t],
                vec![TyKind::Tensor],
                TyKind::Int64,
            ))
        }
        "tensor_numel" => {
            if args.len() != 1 {
                return Option::None;
            }
            let t = args[0].clone();
            Some(make(
                "talqor_tensor_numel",
                vec![t],
                vec![TyKind::Tensor],
                TyKind::Int64,
            ))
        }
        "tensor_item" => {
            if args.len() != 1 {
                return Option::None;
            }
            let t = args[0].clone();
            Some(make(
                "talqor_tensor_item",
                vec![t],
                vec![TyKind::Tensor],
                TyKind::Float64,
            ))
        }
        "tensor_reshape" | "tensor_view" | "tensor_broadcast_to" => {
            if args.len() != 2 {
                return Option::None;
            }
            let t = args[0].clone();
            let shape = args[1].clone();
            let func = match name {
                "tensor_reshape" => "talqor_tensor_reshape",
                "tensor_view" => "talqor_tensor_view",
                "tensor_broadcast_to" => "talqor_tensor_broadcast_to",
                _ => unreachable!(),
            };
            Some(make(
                func,
                vec![t, shape],
                vec![TyKind::Tensor, TyKind::List],
                TyKind::Tensor,
            ))
        }
        "tensor_transpose" => {
            if args.len() != 3 {
                return Option::None;
            }
            let t = args[0].clone();
            let dim0 = args[1].clone();
            let dim1 = args[2].clone();
            Some(make(
                "talqor_tensor_transpose",
                vec![t, dim0, dim1],
                vec![TyKind::Tensor, TyKind::Int64, TyKind::Int64],
                TyKind::Tensor,
            ))
        }
        "tensor_slice" => {
            if args.len() != 3 {
                return Option::None;
            }
            let t = args[0].clone();
            let start = args[1].clone();
            let end = args[2].clone();
            Some(make(
                "talqor_tensor_slice",
                vec![t, start, end],
                vec![TyKind::Tensor, TyKind::Int64, TyKind::Int64],
                TyKind::Tensor,
            ))
        }
        "tensor_contiguous" => {
            if args.len() != 1 {
                return Option::None;
            }
            let t = args[0].clone();
            Some(make(
                "talqor_tensor_contiguous",
                vec![t],
                vec![TyKind::Tensor],
                TyKind::Tensor,
            ))
        }
        "tensor_add"
        | "tensor_sub"
        | "tensor_mul"
        | "tensor_div"
        | "tensor_matmul"
        | "tensor_conv2d_valid"
        | "tensor_embedding" => {
            if args.len() != 2 {
                return Option::None;
            }
            let lhs = args[0].clone();
            let rhs = args[1].clone();
            let func = match name {
                "tensor_add" => "talqor_tensor_add",
                "tensor_sub" => "talqor_tensor_sub",
                "tensor_mul" => "talqor_tensor_mul",
                "tensor_div" => "talqor_tensor_div",
                "tensor_matmul" => "talqor_tensor_matmul",
                "tensor_conv2d_valid" => "talqor_tensor_conv2d_valid",
                "tensor_embedding" => "talqor_tensor_embedding",
                _ => unreachable!(),
            };
            Some(make(
                func,
                vec![lhs, rhs],
                vec![TyKind::Tensor, TyKind::Tensor],
                TyKind::Tensor,
            ))
        }
        "tensor_scale" => {
            if args.len() != 2 {
                return Option::None;
            }
            let t = args[0].clone();
            let scale = as_f64(args[1].clone());
            Some(make(
                "talqor_tensor_scale",
                vec![t, scale],
                vec![TyKind::Tensor, TyKind::Float64],
                TyKind::Tensor,
            ))
        }
        "tensor_mean" | "tensor_relu" | "tensor_sigmoid" | "tensor_softmax" | "tensor_gelu"
        | "tensor_grad" => {
            if args.len() != 1 {
                return Option::None;
            }
            let t = args[0].clone();
            let func = match name {
                "tensor_mean" => "talqor_tensor_mean",
                "tensor_relu" => "talqor_tensor_relu",
                "tensor_sigmoid" => "talqor_tensor_sigmoid",
                "tensor_softmax" => "talqor_tensor_softmax",
                "tensor_gelu" => "talqor_tensor_gelu",
                "tensor_grad" => "talqor_tensor_grad",
                _ => unreachable!(),
            };
            Some(make(func, vec![t], vec![TyKind::Tensor], TyKind::Tensor))
        }
        "tensor_layernorm" => {
            if args.len() != 4 {
                return Option::None;
            }
            let input = args[0].clone();
            let gamma = args[1].clone();
            let beta = args[2].clone();
            let eps = as_f64(args[3].clone());
            Some(make(
                "talqor_tensor_layernorm",
                vec![input, gamma, beta, eps],
                vec![
                    TyKind::Tensor,
                    TyKind::Tensor,
                    TyKind::Tensor,
                    TyKind::Float64,
                ],
                TyKind::Tensor,
            ))
        }
        "tensor_rmsnorm" => {
            if args.len() != 3 {
                return Option::None;
            }
            let input = args[0].clone();
            let weight = args[1].clone();
            let eps = as_f64(args[2].clone());
            Some(make(
                "talqor_tensor_rmsnorm",
                vec![input, weight, eps],
                vec![TyKind::Tensor, TyKind::Tensor, TyKind::Float64],
                TyKind::Tensor,
            ))
        }
        "tensor_dropout" => {
            if args.len() != 4 {
                return Option::None;
            }
            let input = args[0].clone();
            let p = as_f64(args[1].clone());
            let seed = args[2].clone();
            let step = args[3].clone();
            Some(make(
                "talqor_tensor_dropout",
                vec![input, p, seed, step],
                vec![
                    TyKind::Tensor,
                    TyKind::Float64,
                    TyKind::Int64,
                    TyKind::Int64,
                ],
                TyKind::Tensor,
            ))
        }
        "tensor_requires_grad" => {
            if args.len() != 1 {
                return Option::None;
            }
            let t = args[0].clone();
            Some(make(
                "talqor_tensor_requires_grad",
                vec![t],
                vec![TyKind::Tensor],
                TyKind::Bool,
            ))
        }
        "tensor_set_requires_grad" => {
            if args.len() != 2 {
                return Option::None;
            }
            let t = args[0].clone();
            let flag = args[1].clone();
            Some(make(
                "talqor_tensor_set_requires_grad",
                vec![t, flag],
                vec![TyKind::Tensor, TyKind::Bool],
                TyKind::Void,
            ))
        }
        "tensor_parameter" => {
            if args.len() != 1 {
                return Option::None;
            }
            let t = args[0].clone();
            Some(make(
                "talqor_tensor_parameter",
                vec![t],
                vec![TyKind::Tensor],
                TyKind::Tensor,
            ))
        }
        "tensor_module_new" => {
            if !args.is_empty() {
                return Option::None;
            }
            Some(make(
                "talqor_tensor_module_new",
                vec![],
                vec![],
                TyKind::List,
            ))
        }
        "tensor_module_add_parameter" => {
            if args.len() != 2 {
                return Option::None;
            }
            let module = args[0].clone();
            let param = args[1].clone();
            Some(make(
                "talqor_tensor_module_add_parameter",
                vec![module, param],
                vec![TyKind::List, TyKind::Tensor],
                TyKind::Void,
            ))
        }
        "tensor_module_parameters" => {
            if args.len() != 1 {
                return Option::None;
            }
            let module = args[0].clone();
            Some(make(
                "talqor_tensor_module_parameters",
                vec![module],
                vec![TyKind::List],
                TyKind::List,
            ))
        }
        "tensor_backward" | "tensor_zero_grad" => {
            if args.len() != 1 {
                return Option::None;
            }
            let t = args[0].clone();
            let func = if name == "tensor_backward" {
                "talqor_tensor_backward"
            } else {
                "talqor_tensor_zero_grad"
            };
            Some(make(func, vec![t], vec![TyKind::Tensor], TyKind::Void))
        }
        "tensor_sgd_step" => {
            if args.len() != 2 {
                return Option::None;
            }
            let param = args[0].clone();
            let lr = as_f64(args[1].clone());
            Some(make(
                "talqor_tensor_sgd_step",
                vec![param, lr],
                vec![TyKind::Tensor, TyKind::Float64],
                TyKind::Void,
            ))
        }
        "tensor_momentum_step" => {
            if args.len() != 4 {
                return Option::None;
            }
            let param = args[0].clone();
            let velocity = args[1].clone();
            let lr = as_f64(args[2].clone());
            let momentum = as_f64(args[3].clone());
            Some(make(
                "talqor_tensor_momentum_step",
                vec![param, velocity, lr, momentum],
                vec![
                    TyKind::Tensor,
                    TyKind::Tensor,
                    TyKind::Float64,
                    TyKind::Float64,
                ],
                TyKind::Void,
            ))
        }
        "tensor_adam_step" => {
            if args.len() != 8 {
                return Option::None;
            }
            let param = args[0].clone();
            let m = args[1].clone();
            let v = args[2].clone();
            let lr = as_f64(args[3].clone());
            let beta1 = as_f64(args[4].clone());
            let beta2 = as_f64(args[5].clone());
            let eps = as_f64(args[6].clone());
            let step = args[7].clone();
            Some(make(
                "talqor_tensor_adam_step",
                vec![param, m, v, lr, beta1, beta2, eps, step],
                vec![
                    TyKind::Tensor,
                    TyKind::Tensor,
                    TyKind::Tensor,
                    TyKind::Float64,
                    TyKind::Float64,
                    TyKind::Float64,
                    TyKind::Float64,
                    TyKind::Int64,
                ],
                TyKind::Void,
            ))
        }
        "tensor_adamw_step" => {
            if args.len() != 9 {
                return Option::None;
            }
            let param = args[0].clone();
            let m = args[1].clone();
            let v = args[2].clone();
            let lr = as_f64(args[3].clone());
            let beta1 = as_f64(args[4].clone());
            let beta2 = as_f64(args[5].clone());
            let eps = as_f64(args[6].clone());
            let weight_decay = as_f64(args[7].clone());
            let step = args[8].clone();
            Some(make(
                "talqor_tensor_adamw_step",
                vec![param, m, v, lr, beta1, beta2, eps, weight_decay, step],
                vec![
                    TyKind::Tensor,
                    TyKind::Tensor,
                    TyKind::Tensor,
                    TyKind::Float64,
                    TyKind::Float64,
                    TyKind::Float64,
                    TyKind::Float64,
                    TyKind::Float64,
                    TyKind::Int64,
                ],
                TyKind::Void,
            ))
        }
        "tensor_mse" | "tensor_bce" | "tensor_cross_entropy" => {
            if args.len() != 2 {
                return Option::None;
            }
            let pred = args[0].clone();
            let target = args[1].clone();
            let func = match name {
                "tensor_mse" => "talqor_tensor_mse",
                "tensor_bce" => "talqor_tensor_bce",
                "tensor_cross_entropy" => "talqor_tensor_cross_entropy",
                _ => unreachable!(),
            };
            Some(make(
                func,
                vec![pred, target],
                vec![TyKind::Tensor, TyKind::Tensor],
                TyKind::Tensor,
            ))
        }
        "tensor_set_backend" => {
            if args.len() != 1 {
                return Option::None;
            }
            let name = args[0].clone();
            Some(make(
                "talqor_tensor_set_backend",
                vec![name],
                vec![TyKind::String],
                TyKind::Bool,
            ))
        }
        "tensor_get_backend" => {
            if !args.is_empty() {
                return Option::None;
            }
            Some(make(
                "talqor_tensor_get_backend",
                vec![],
                vec![],
                TyKind::String,
            ))
        }
        "tensor_backend_of" => {
            if args.len() != 1 {
                return Option::None;
            }
            let t = args[0].clone();
            Some(make(
                "talqor_tensor_backend_of",
                vec![t],
                vec![TyKind::Tensor],
                TyKind::String,
            ))
        }
        "tensor_to_device" => {
            if args.len() != 2 {
                return Option::None;
            }
            let t = args[0].clone();
            let device = args[1].clone();
            Some(make(
                "talqor_tensor_to_device",
                vec![t, device],
                vec![TyKind::Tensor, TyKind::String],
                TyKind::Tensor,
            ))
        }
        "tensor_device_of" => {
            if args.len() != 1 {
                return Option::None;
            }
            let t = args[0].clone();
            Some(make(
                "talqor_tensor_device_of",
                vec![t],
                vec![TyKind::Tensor],
                TyKind::String,
            ))
        }
        // --- brook web ---
        "brook_new" => {
            if args.len() != 1 {
                return Option::None;
            }
            let addr = args[0].clone();
            Some(make(
                "talqor_brook_new",
                vec![addr],
                vec![TyKind::String],
                TyKind::Int64,
            ))
        }
        "brook_text" => {
            if args.len() != 3 {
                return Option::None;
            }
            let handle = args[0].clone();
            let path = args[1].clone();
            let body = args[2].clone();
            Some(make(
                "talqor_brook_text",
                vec![handle, path, body],
                vec![TyKind::Int64, TyKind::String, TyKind::String],
                TyKind::Void,
            ))
        }
        "brook_text_method" | "brook_html_method" => {
            if args.len() != 4 {
                return Option::None;
            }
            let handle = args[0].clone();
            let method = args[1].clone();
            let path = args[2].clone();
            let body = args[3].clone();
            let func = if name == "brook_text_method" {
                "talqor_brook_text_method"
            } else {
                "talqor_brook_html_method"
            };
            Some(make(
                func,
                vec![handle, method, path, body],
                vec![
                    TyKind::Int64,
                    TyKind::String,
                    TyKind::String,
                    TyKind::String,
                ],
                TyKind::Void,
            ))
        }
        "brook_json_object" => {
            if args.len() != 3 {
                return Option::None;
            }
            let handle = args[0].clone();
            let path = args[1].clone();
            let body = args[2].clone();
            Some(make(
                "talqor_brook_json_object",
                vec![handle, path, body],
                vec![TyKind::Int64, TyKind::String, TyKind::Dict],
                TyKind::Void,
            ))
        }
        "brook_json_object_method" => {
            if args.len() != 4 {
                return Option::None;
            }
            let handle = args[0].clone();
            let method = args[1].clone();
            let path = args[2].clone();
            let body = args[3].clone();
            Some(make(
                "talqor_brook_json_object_method",
                vec![handle, method, path, body],
                vec![TyKind::Int64, TyKind::String, TyKind::String, TyKind::Dict],
                TyKind::Void,
            ))
        }
        "brook_json_array" => {
            if args.len() != 3 {
                return Option::None;
            }
            let handle = args[0].clone();
            let path = args[1].clone();
            let body = args[2].clone();
            Some(make(
                "talqor_brook_json_array",
                vec![handle, path, body],
                vec![TyKind::Int64, TyKind::String, TyKind::List],
                TyKind::Void,
            ))
        }
        "brook_json_array_method" => {
            if args.len() != 4 {
                return Option::None;
            }
            let handle = args[0].clone();
            let method = args[1].clone();
            let path = args[2].clone();
            let body = args[3].clone();
            Some(make(
                "talqor_brook_json_array_method",
                vec![handle, method, path, body],
                vec![TyKind::Int64, TyKind::String, TyKind::String, TyKind::List],
                TyKind::Void,
            ))
        }
        "brook_run" => {
            if args.len() != 1 {
                return Option::None;
            }
            let handle = args[0].clone();
            Some(make(
                "talqor_brook_run",
                vec![handle],
                vec![TyKind::Int64],
                TyKind::Void,
            ))
        }
        // --- Phase 4: async task primitives (ADR 0003 §8) ---
        "timer_sleep" => {
            if args.len() != 1 {
                return Option::None;
            }
            let ms = args[0].clone();
            Some(make(
                "talqor_timer_new",
                vec![ms],
                vec![TyKind::Int64],
                TyKind::Task,
            ))
        }
        "io_read_line_async" => {
            if !args.is_empty() {
                return Option::None;
            }
            Some(make(
                "talqor_io_read_line_async",
                vec![],
                vec![],
                TyKind::Task,
            ))
        }
        // --- python bridge (ADR 0004) ---
        "py_import" => {
            if args.len() != 1 {
                return Option::None;
            }
            let name = args[0].clone();
            Some(make(
                "talqor_py_import",
                vec![name],
                vec![TyKind::String],
                TyKind::PyObject,
            ))
        }
        "py_call" => {
            if args.len() != 3 {
                return Option::None;
            }
            let obj = args[0].clone();
            let method = args[1].clone();
            let py_args = args[2].clone();
            Some(make(
                "talqor_py_call",
                vec![obj, method, py_args],
                vec![TyKind::PyObject, TyKind::String, TyKind::List],
                TyKind::PyObject,
            ))
        }
        "py_call_func" => {
            if args.len() != 2 {
                return Option::None;
            }
            let func = args[0].clone();
            let py_args = args[1].clone();
            Some(make(
                "talqor_py_call_func",
                vec![func, py_args],
                vec![TyKind::PyObject, TyKind::List],
                TyKind::PyObject,
            ))
        }
        "py_getattr" => {
            if args.len() != 2 {
                return Option::None;
            }
            let obj = args[0].clone();
            let name = args[1].clone();
            Some(make(
                "talqor_py_getattr",
                vec![obj, name],
                vec![TyKind::PyObject, TyKind::String],
                TyKind::PyObject,
            ))
        }
        "py_setattr" => {
            if args.len() != 3 {
                return Option::None;
            }
            let obj = args[0].clone();
            let name = args[1].clone();
            let val = args[2].clone();
            Some(make(
                "talqor_py_setattr",
                vec![obj, name, val],
                vec![TyKind::PyObject, TyKind::String, TyKind::PyObject],
                TyKind::None,
            ))
        }
        "py_to_int" => {
            if args.len() != 1 {
                return Option::None;
            }
            let obj = args[0].clone();
            Some(make(
                "talqor_py_to_int",
                vec![obj],
                vec![TyKind::PyObject],
                TyKind::Int64,
            ))
        }
        "py_to_float" => {
            if args.len() != 1 {
                return Option::None;
            }
            let obj = args[0].clone();
            Some(make(
                "talqor_py_to_float",
                vec![obj],
                vec![TyKind::PyObject],
                TyKind::Float64,
            ))
        }
        "py_to_str" => {
            if args.len() != 1 {
                return Option::None;
            }
            let obj = args[0].clone();
            Some(make(
                "talqor_py_to_str",
                vec![obj],
                vec![TyKind::PyObject],
                TyKind::String,
            ))
        }
        "py_to_bool" => {
            if args.len() != 1 {
                return Option::None;
            }
            let obj = args[0].clone();
            Some(make(
                "talqor_py_to_bool",
                vec![obj],
                vec![TyKind::PyObject],
                TyKind::Bool,
            ))
        }
        "py_to_list" => {
            if args.len() != 1 {
                return Option::None;
            }
            let obj = args[0].clone();
            Some(make(
                "talqor_py_to_list",
                vec![obj],
                vec![TyKind::PyObject],
                TyKind::List,
            ))
        }
        "py_to_dict" => {
            if args.len() != 1 {
                return Option::None;
            }
            let obj = args[0].clone();
            Some(make(
                "talqor_py_to_dict",
                vec![obj],
                vec![TyKind::PyObject],
                TyKind::Dict,
            ))
        }
        "py_from_int" => {
            if args.len() != 1 {
                return Option::None;
            }
            let val = args[0].clone();
            Some(make(
                "talqor_py_from_int",
                vec![val],
                vec![TyKind::Int64],
                TyKind::PyObject,
            ))
        }
        "py_from_float" => {
            if args.len() != 1 {
                return Option::None;
            }
            let val = args[0].clone();
            Some(make(
                "talqor_py_from_float",
                vec![val],
                vec![TyKind::Float64],
                TyKind::PyObject,
            ))
        }
        "py_from_str" => {
            if args.len() != 1 {
                return Option::None;
            }
            let val = args[0].clone();
            Some(make(
                "talqor_py_from_str",
                vec![val],
                vec![TyKind::String],
                TyKind::PyObject,
            ))
        }
        "py_from_bool" => {
            if args.len() != 1 {
                return Option::None;
            }
            let val = args[0].clone();
            Some(make(
                "talqor_py_from_bool",
                vec![val],
                vec![TyKind::Bool],
                TyKind::PyObject,
            ))
        }
        "py_from_list" => {
            if args.len() != 1 {
                return Option::None;
            }
            let val = args[0].clone();
            Some(make(
                "talqor_py_from_list",
                vec![val],
                vec![TyKind::List],
                TyKind::PyObject,
            ))
        }
        "py_from_dict" => {
            if args.len() != 1 {
                return Option::None;
            }
            let val = args[0].clone();
            Some(make(
                "talqor_py_from_dict",
                vec![val],
                vec![TyKind::Dict],
                TyKind::PyObject,
            ))
        }
        // `run_task` is handled specially in lower_call so that it can
        // recover the inner result type from the async function's
        // FuncSig (ADR 0003 §8). It does not go through the single-call
        // intrinsic table.
        _ => Option::None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::common::Span;
    use std::fs;
    use std::time::{SystemTime, UNIX_EPOCH};

    fn unique_temp_dir(label: &str) -> PathBuf {
        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system time before unix epoch")
            .as_nanos();
        std::env::temp_dir().join(format!(
            "talqor-resolver-{}-{}-{}",
            std::process::id(),
            label,
            stamp
        ))
    }

    fn source_to_hir(src: &str) -> HirModule {
        let (program, diag) = crate::parser::parse(src);
        assert!(
            !diag.has_errors(),
            "parse errors: {}",
            diag.format(src, "<test>")
        );
        HirLowering::new_with_module_context(None)
            .lower(&program)
            .unwrap_or_else(|d| panic!("HIR errors: {}", d.format(src, "<test>")))
    }

    #[test]
    fn package_environment_is_consulted_before_extra_roots() {
        let root = unique_temp_dir("package-env");
        let extra_root = root.join("extra");
        let package_root = root.join("package");
        fs::create_dir_all(&extra_root).unwrap();
        fs::create_dir_all(&package_root).unwrap();

        let extra_source = "export who;\ndef func who() -> Number.int64 { return 1; }\n";
        let package_source = "export who;\ndef func who() -> Number.int64 { return 2; }\n";
        fs::write(extra_root.join("tool.tq"), extra_source).unwrap();

        let mut package_env = ResolvedPackageEnvironment::new();
        package_env.insert_module(
            "tool",
            ResolvedPackageModule::new(package_source, "<package>/tool.tq", "package:tool")
                .with_base_dir(&package_root),
        );

        let lowering = HirLowering::new_with_module_resolution_context(
            ModuleResolutionContext::new(None)
                .with_extra_search_root(&extra_root)
                .with_package_env(package_env),
        );

        let module_path = vec![ast::Spanned::new("tool".to_string(), Span::new(0, 4))];
        let module_source = lowering
            .resolve_module_source(&module_path)
            .expect("module should resolve");

        match module_source {
            ModuleSource::Package {
                source,
                display_path,
                canonical_id,
                base_dir,
            } => {
                assert_eq!(source, package_source);
                assert_eq!(display_path, "<package>/tool.tq");
                assert_eq!(canonical_id, "package:tool");
                assert_eq!(base_dir, Some(package_root.clone()));
            }
            other => panic!("expected package module, got {:?}", other),
        }

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn embedded_stdlib_still_wins_over_extra_roots() {
        let root = unique_temp_dir("stdlib-priority");
        let extra_root = root.join("extra");
        fs::create_dir_all(&extra_root).unwrap();
        fs::write(extra_root.join("math.tq"), "export custom;\n").unwrap();

        let lowering = HirLowering::new_with_module_resolution_context(
            ModuleResolutionContext::new(None).with_extra_search_root(&extra_root),
        );
        let module_path = vec![ast::Spanned::new("math".to_string(), Span::new(0, 4))];
        let module_source = lowering
            .resolve_module_source(&module_path)
            .expect("stdlib module should resolve");

        match module_source {
            ModuleSource::Embedded { virtual_name, .. } => {
                assert_eq!(virtual_name, "<stdlib>/math.tq");
            }
            other => panic!("expected embedded stdlib module, got {:?}", other),
        }

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn range_for_lowers_to_dedicated_hir_node() {
        let hir = source_to_hir(
            r#"
            let limit = 10;
            let step = 2;
            for i in range(2, limit, step) run {
                print(i);
            }
            "#,
        );

        match hir.main_body.as_slice() {
            [HirStmt::Let { .. }, HirStmt::Let { .. }, HirStmt::ForRange {
                var,
                start,
                stop,
                step,
                ..
            }] => {
                assert_eq!(var, "i");
                assert!(matches!(start, HirExpr::IntLit(2)));
                assert!(matches!(stop, HirExpr::Var { name, .. } if name == "limit"));
                assert!(matches!(step, HirExpr::Var { name, .. } if name == "step"));
            }
            other => panic!("expected dedicated ForRange, got {:?}", other),
        }
    }

    #[test]
    fn non_range_for_remains_generic_iterable_loop() {
        let hir = source_to_hir(
            r#"
            let items = [1, 2, 3];
            for item in items run {
                print(item);
            }
            "#,
        );

        match hir.main_body.as_slice() {
            [HirStmt::Let { .. }, HirStmt::For { var, iterable, .. }] => {
                assert_eq!(var, "item");
                assert!(matches!(iterable, HirExpr::Var { name, .. } if name == "items"));
            }
            other => panic!("expected generic For, got {:?}", other),
        }
    }

    #[test]
    fn unescape_handles_multibyte_and_malformed_literals_without_panicking() {
        let lowering = HirLowering::new_with_module_context(None);

        // Normal quoted ASCII and multi-byte UTF-8 literals
        assert_eq!(lowering.unescape_string("\"hello\\nworld\""), "hello\nworld");
        assert_eq!(lowering.unescape_string("\"中文\\t🚀\""), "中文\t🚀");
        assert_eq!(lowering.unescape_string("\"\""), "");
        assert_eq!(lowering.unescape_char("'a'"), 'a');
        assert_eq!(lowering.unescape_char("'\\n'"), '\n');
        assert_eq!(lowering.unescape_char("'中'"), '中');
        assert_eq!(lowering.unescape_char("''"), '\0');

        // Malformed / unterminated / unquoted multi-byte literals must never slice mid-codepoint
        assert_eq!(lowering.unescape_string("\"中"), "中");
        assert_eq!(lowering.unescape_string("\"中文"), "中文");
        assert_eq!(lowering.unescape_string("中\""), "中");
        assert_eq!(lowering.unescape_string("中"), "中");
        assert_eq!(lowering.unescape_string("\""), "");
        assert_eq!(lowering.unescape_string(""), "");

        assert_eq!(lowering.unescape_char("'中"), '中');
        assert_eq!(lowering.unescape_char("中'"), '中');
        assert_eq!(lowering.unescape_char("中"), '中');
        assert_eq!(lowering.unescape_char("'"), '\0');
        assert_eq!(lowering.unescape_char(""), '\0');

        // Full lexer -> parser -> HIR recovery on unterminated multi-byte literals
        for bad_src in ["let s = \"中文", "let c = '中"] {
            let (program, diag) = crate::parser::parse(bad_src);
            assert!(diag.has_errors(), "expected lex/parse diagnostic for {bad_src:?}");
            let _ = HirLowering::new_with_module_context(None).lower(&program);
        }
    }
}

// Thread-local storage for closure functions generated during lowering
thread_local! {
    pub static PENDING_CLOSURES: std::cell::RefCell<Vec<HirFunction>> = std::cell::RefCell::new(Vec::new());
    pub static VAR_CLASS_MAP: std::cell::RefCell<HashMap<String, String>> = std::cell::RefCell::new(HashMap::new());
}
