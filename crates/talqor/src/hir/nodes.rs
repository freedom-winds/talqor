//! HIR AST nodes and shared `HirLowering` context structures.

use super::ty::TyKind;
use crate::ast;
use crate::common::{DiagnosticBag, Span};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;

// ---------------------------------------------------------------------------
// Public HIR nodes
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq)]
pub enum HirConstValue {
    Int(i64),
    Float(f64),
    Bool(bool),
    Str(String),
    None,
}

#[derive(Debug, Clone)]
pub struct ModuleConstInfo {
    pub ty: TyKind,
    pub value: Option<HirConstValue>,
    pub slot_key: Option<i64>,
    pub closure_param_tys: Option<Vec<TyKind>>,
    pub closure_ret_ty: Option<TyKind>,
    pub is_imported: bool,
}

#[derive(Debug, Clone)]
pub struct HirEnumVariant {
    pub name: String,
    pub discriminant: i64,
    pub payload_tys: Vec<TyKind>,
}

#[derive(Debug, Clone)]
pub struct HirEnum {
    pub name: String,
    /// Unique nominal type id allocated from `next_class_id` when `has_payload` is true (0 for unit enums).
    pub type_id: i64,
    pub has_payload: bool,
    pub variants: Vec<HirEnumVariant>,
}

#[derive(Debug)]
pub struct HirModule {
    pub functions: Vec<HirFunction>,
    pub main_body: Vec<HirStmt>,
    pub classes: Vec<HirClass>,
    pub externs: Vec<HirExternFunction>,
    pub enums: HashMap<String, HashMap<String, i64>>,
    pub enum_defs: Vec<HirEnum>,
    pub consts: HashMap<String, ModuleConstInfo>,
}

/// C ABI extern function declaration (`extern "C"` per ADR 0001).
#[derive(Debug, Clone)]
pub struct HirExternFunction {
    pub name: String,
    pub params: Vec<TyKind>,
    pub return_ty: TyKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirVtableSlot {
    pub slot_idx: usize,
    pub method_name: String,
    pub target_func: String,
    pub declaring_class: String,
}

#[derive(Debug, Clone)]
pub struct HirClass {
    pub name: String,
    pub class_id: i64,
    pub is_structure: bool,
    pub super_class: Option<String>,
    pub fields: Vec<HirField>,
    pub methods: Vec<HirFunction>,
    pub static_methods: Vec<HirFunction>,
    pub init_method: Option<HirFunction>,
    pub private_methods: Vec<String>,
    pub vtable_slots: Vec<HirVtableSlot>,
}

#[derive(Debug, Clone)]
pub struct HirField {
    pub name: String,
    pub ty: TyKind,
    pub index: usize,
    pub default: Option<HirExpr>,
    pub is_private: bool,
    pub is_const: bool,
    pub is_weak: bool,
}

#[derive(Debug, Clone)]
pub struct HirFunction {
    pub name: String,
    pub params: Vec<HirParam>,
    /// For async functions this is the **inner** result type (what the body
    /// returns), not the outer `AsyncTask`.
    pub return_ty: TyKind,
    pub body: Vec<HirStmt>,
    pub is_closure_body: bool,
    pub captures: Vec<(String, TyKind)>,
    pub weak_captures: HashSet<String>,
    pub is_async: bool,
}

#[derive(Debug, Clone)]
pub struct HirParam {
    pub name: String,
    pub ty: TyKind,
}

#[derive(Debug, Clone)]
pub enum HirMatchPattern {
    Wildcard,
    EnumVariant {
        enum_name: String,
        discriminant: i64,
        /// `(Option<binding_name>, payload_ty)` for each payload slot `0..arity` (`None` = `_`).
        bindings: Vec<(Option<String>, TyKind)>,
    },
    IntLit(i64),
    FloatLit(f64),
    BoolLit(bool),
    StringLit(String),
    NoneLit,
}

#[derive(Debug, Clone)]
pub struct HirMatchStmtArm {
    pub pattern: HirMatchPattern,
    pub body: Vec<HirStmt>,
}

#[derive(Debug, Clone)]
pub struct HirMatchExprArm {
    pub pattern: HirMatchPattern,
    pub body: HirExpr,
}

#[derive(Debug, Clone)]
pub enum HirStmt {
    Let {
        name: String,
        ty: TyKind,
        init: HirExpr,
    },
    LetWeak {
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
    Match {
        scrutinee: HirExpr,
        scrutinee_ty: TyKind,
        arms: Vec<HirMatchStmtArm>,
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
    ModuleConstInit {
        slot_key: i64,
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
    /// new ClassName(args...) or ClassName(args...) or StructLit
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
    /// obj.method(args) — non-static (direct)
    MethodCall {
        object: Box<HirExpr>,
        method_name: String,
        args: Vec<HirExpr>,
        ty: TyKind,
    },
    /// obj.method(args) — virtual dispatch through static `TalqorTypeMeta` vtable slot
    VirtualMethodCall {
        object: Box<HirExpr>,
        base_class: String,
        vtable_slot: usize,
        static_target: String,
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
        elem_ty: TyKind,
    },
    /// [value; count]
    ListFill {
        value: Box<HirExpr>,
        count: Box<HirExpr>,
        elem_ty: TyKind,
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
        ret_ty: TyKind,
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
    /// Explicit static type reinterpretation / narrowing / widening (`(MyClass)(x)`, `(T?)(x)`, `(list[T])(xs)`).
    BitCast {
        expr: Box<HirExpr>,
        ty: TyKind,
    },
    /// append(list, item)
    AppendCall {
        list: Box<HirExpr>,
        item: Box<HirExpr>,
        item_ty: TyKind,
    },
    /// self expression (inside methods), carrying enclosing nominal class/struct name
    SelfExpr(Option<String>),
    /// Direct runtime function call (stdlib intrinsics / externs)
    RuntimeIntrinsic {
        func: String,
        args: Vec<HirExpr>,
        arg_types: Vec<TyKind>,
        ret_ty: TyKind,
    },
    /// `await expr` — statement-position async suspension (ADR 0003 §4)
    Await {
        task: Box<HirExpr>,
        ret_ty: TyKind,
    },
    /// `run_task(expr)` — blocking driver for non-async contexts (ADR 0003 §8)
    RunTask {
        task: Box<HirExpr>,
        ret_ty: TyKind,
    },
    /// Read a Tier-2 once-evaluated module `const` slot by deterministic 64-bit key
    ModuleConstGet {
        slot_key: i64,
        ty: TyKind,
    },
    /// Construct a closed tagged-union payload enum variant (`Enum.Variant` or `Enum.Variant(e1, ...)`).
    EnumConstruct {
        enum_name: String,
        type_id: i64,
        discriminant: i64,
        args: Vec<HirExpr>,
        arg_tys: Vec<TyKind>,
    },
    /// Expression-form `match scrutinee { ... }`.
    MatchExpr {
        scrutinee: Box<HirExpr>,
        scrutinee_ty: TyKind,
        arms: Vec<HirMatchExprArm>,
        ty: TyKind,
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
            HirExpr::Var { ty, .. } => ty.clone(),
            HirExpr::Binary { ty, .. } => ty.clone(),
            HirExpr::Unary { ty, .. } => ty.clone(),
            HirExpr::Call { ty, .. } => ty.clone(),
            HirExpr::PrintCall { .. } => TyKind::Void,
            HirExpr::StrCall { .. } => TyKind::String,
            HirExpr::NewObject { class_name, .. } => TyKind::Class(class_name.clone()),
            HirExpr::FieldGet { field_ty, .. } => field_ty.clone(),
            HirExpr::MethodCall { ty, .. } => ty.clone(),
            HirExpr::VirtualMethodCall { ty, .. } => ty.clone(),
            HirExpr::StaticCall { ty, .. } => ty.clone(),
            HirExpr::ListLit { elem_ty, .. } => TyKind::List(Box::new(elem_ty.clone())),
            HirExpr::ListFill { elem_ty, .. } => TyKind::List(Box::new(elem_ty.clone())),
            HirExpr::TupleLit { .. } => TyKind::Tuple,
            HirExpr::DictLit { .. } => TyKind::Dict,
            HirExpr::VectorLit { .. } => TyKind::Vector,
            HirExpr::IndexGet { ret_ty, .. } => ret_ty.clone(),
            HirExpr::SliceGet { obj_ty, .. } => obj_ty.clone(),
            HirExpr::ClosureCreate { .. } => TyKind::Closure,
            HirExpr::ClosureCall { ret_ty, .. } => ret_ty.clone(),
            HirExpr::CaptureGet { ty, .. } => ty.clone(),
            HirExpr::LenCall { .. } => TyKind::Int64,
            HirExpr::RangeCall { .. } => TyKind::Iterator,
            HirExpr::StrFromBoolCall { .. } => TyKind::String,
            HirExpr::TypeOfCall { .. } => TyKind::String,
            HirExpr::IntCastCall { .. } => TyKind::Int64,
            HirExpr::FloatCastCall { .. } => TyKind::Float64,
            HirExpr::BitCast { ty, .. } => ty.clone(),
            HirExpr::AppendCall { .. } => TyKind::Void,
            HirExpr::SelfExpr(Some(cls)) => TyKind::Class(cls.clone()),
            HirExpr::SelfExpr(None) => TyKind::Object,
            HirExpr::RuntimeIntrinsic { ret_ty, .. } => ret_ty.clone(),
            HirExpr::Await { ret_ty, .. } => ret_ty.clone(),
            HirExpr::RunTask { ret_ty, .. } => ret_ty.clone(),
            HirExpr::ModuleConstGet { ty, .. } => ty.clone(),
            HirExpr::EnumConstruct { enum_name, .. } => TyKind::Enum(enum_name.clone()),
            HirExpr::MatchExpr { ty, .. } => ty.clone(),
        }
    }
}

// ---------------------------------------------------------------------------
// Module resolution context (public API)
// ---------------------------------------------------------------------------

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

#[derive(Debug, Clone, Default)]
pub struct ResolvedPackageEnvironment {
    pub(super) modules: HashMap<String, ResolvedPackageModule>,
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
// Internal HIR lowering metadata & session state (no thread_local!)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub(super) struct VarInfo {
    pub ty: TyKind,
    pub is_const: bool,
    pub is_weak: bool,
    pub is_mutably_captured: bool,
    pub(super) closure_param_tys: Option<Vec<TyKind>>,
    pub(super) closure_ret_ty: Option<TyKind>,
}

#[derive(Debug, Clone)]
pub(super) struct ClassInfo {
    pub class_id: i64,
    pub is_structure: bool,
    pub super_class: Option<String>,
    pub fields: Vec<(String, TyKind, usize)>,
    pub field_defaults_ast: Vec<Option<ast::Expr>>,
    pub field_defaults_hir: Vec<Option<HirExpr>>,
    pub field_declaring_class: HashMap<String, String>,
    pub methods: HashMap<String, TyKind>,
    pub method_targets: HashMap<String, String>,
    pub method_declaring_class: HashMap<String, String>,
    pub own_method_names: Vec<String>,
    pub static_methods: HashMap<String, TyKind>,
    pub has_init: bool,
    pub private_fields: Vec<String>,
    pub private_methods: Vec<String>,
    pub const_fields: Vec<String>,
    pub weak_fields: Vec<String>,
    pub vtable_slots: Vec<HirVtableSlot>,
}

#[derive(Debug, Clone)]
pub(super) struct FuncSig {
    pub params: Vec<TyKind>,
    /// Number of required leading parameters (parameters without default values).
    pub min_arity: usize,
    pub is_variadic: bool,
    pub return_ty: TyKind,
    pub is_async: bool,
}

pub struct HirLowering {
    pub(super) functions: HashMap<String, FuncSig>,
    pub(super) classes: HashMap<String, ClassInfo>,
    /// Per value-`struct` set of non-static method names that directly or transitively mutate `self`.
    pub(super) struct_mutating_methods: HashMap<String, HashSet<String>>,
    pub(super) enums: HashMap<String, HashMap<String, i64>>,
    pub(super) enum_defs: HashMap<String, HirEnum>,
    pub(super) imported_enums: Vec<HirEnum>,
    pub(super) module_id: String,
    pub(super) module_consts: HashMap<String, ModuleConstInfo>,
    /// Qualified module constants populated by `import mod` / `import mod as alias`.
    pub(super) qualified_module_consts: HashMap<String, HashMap<String, ModuleConstInfo>>,
    /// Top-level `const`s active at the current lexical point in Pass 2 `main_body`
    /// (seeded with imported `const`s; enforces no const-to-const forward references).
    pub(super) active_top_level_consts: HashMap<String, ModuleConstInfo>,
    /// Reverse lookup `slot_key -> const_name` for actionable immutability diagnostics on Tier-2 `const`s.
    pub(super) const_slot_names: HashMap<i64, String>,
    /// Optional closure parameter/return signatures for Tier-2 `const` closure bindings.
    pub(super) module_const_closure_sigs:
        HashMap<String, (Option<Vec<TyKind>>, Option<TyKind>)>,
    /// Non-zero while lowering inside a function, method, iterator, or class field default
    /// (where all top-level `module_consts` of the module are visible regardless of source order).
    pub(super) in_function_depth: usize,
    pub(super) scopes: Vec<HashMap<String, VarInfo>>,
    /// Minimum index in `scopes` belonging to the innermost enclosing closure (0 at module/fn root).
    pub(super) closure_scope_floor: usize,
    /// Scoped variables proven non-null on the current control-flow path (`if x != none`, etc.).
    pub(super) narrowed_non_null: HashSet<String>,
    /// Exact declaration spans of local/parameter variables assigned inside any nested
    /// anonymous function (respects shadowing so inner/outer bindings are never conflated).
    pub(super) mutably_captured_spans: HashSet<Span>,
    /// Subset of `current_captures` that may be mutated across call sites inside the current
    /// closure body (directly mutated, nested-mutated, or inherited from an outer mutable binding).
    pub(super) current_closure_mutated_captures: HashSet<String>,
    pub diagnostics: DiagnosticBag,
    pub(super) next_class_id: i64,
    pub(super) temp_counter: usize,
    pub(super) current_captures: Option<Vec<(String, TyKind)>>,
    pub(super) current_weak_captures: HashSet<String>,
    pub(super) closure_counter: usize,
    /// Synthesized closure functions collected during this lowering session (replaces thread_local! PENDING_CLOSURES).
    pub(super) pending_closures: Vec<HirFunction>,
    pub(super) current_class: Option<String>,
    /// Set to `Some(class_name)` while lowering `_init` so `const` fields can be initialized in `_init`.
    pub(super) in_init_of_class: Option<String>,
    pub(super) current_return_ty: Option<TyKind>,
    pub(super) current_async: bool,
    pub(super) module_context: ModuleResolutionContext,
    /// Active import stack used solely to detect circular imports.
    pub(super) loaded_modules: HashSet<String>,
    /// Session-wide cache of already-lowered imported modules (prevents duplicate lowering on diamond imports).
    pub(super) module_cache: HashMap<String, Rc<HirModule>>,
    pub(super) exported_symbols: Vec<String>,
    pub(super) imported_functions: Vec<HirFunction>,
    pub(super) imported_classes: Vec<HirClass>,
    pub(super) imported_init: Vec<HirStmt>,
    pub(super) imported_init_modules: HashSet<String>,
    pub(super) externs: Vec<HirExternFunction>,
    pub(super) extern_names: HashSet<String>,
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
            struct_mutating_methods: HashMap::new(),
            enums: HashMap::new(),
            enum_defs: HashMap::new(),
            imported_enums: Vec::new(),
            module_id: "__root__".to_string(),
            module_consts: HashMap::new(),
            qualified_module_consts: HashMap::new(),
            active_top_level_consts: HashMap::new(),
            const_slot_names: HashMap::new(),
            module_const_closure_sigs: HashMap::new(),
            in_function_depth: 0,
            scopes: vec![HashMap::new()],
            closure_scope_floor: 0,
            narrowed_non_null: HashSet::new(),
            mutably_captured_spans: HashSet::new(),
            current_closure_mutated_captures: HashSet::new(),
            diagnostics: DiagnosticBag::new(),
            next_class_id: 1,
            temp_counter: 0,
            current_captures: None,
            current_weak_captures: HashSet::new(),
            closure_counter: 0,
            pending_closures: Vec::new(),
            current_class: None,
            in_init_of_class: None,
            current_return_ty: None,
            current_async: false,
            module_context,
            loaded_modules: HashSet::new(),
            module_cache: HashMap::new(),
            exported_symbols: Vec::new(),
            imported_functions: Vec::new(),
            imported_classes: Vec::new(),
            imported_init: Vec::new(),
            imported_init_modules: HashSet::new(),
            externs: Vec::new(),
            extern_names: HashSet::new(),
        }
    }

    pub(super) fn compute_const_slot_key(&self, const_name: &str) -> i64 {
        let fq_name = format!("{}::{}", self.module_id, const_name);
        let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
        for &byte in fq_name.as_bytes() {
            hash ^= byte as u64;
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
        let key = (hash & 0x7FFF_FFFF_FFFF_FFFF) as i64;
        if key == 0 {
            1
        } else {
            key
        }
    }
}
